/*
 * SPDX-FileCopyrightText: 2017-2017 CSSlayer <wengxt@gmail.com>
 *
 * SPDX-License-Identifier: LGPL-2.1-or-later
 *
 */

#include "pinyin.h"

// Use relative path so we don't need import export target.
// We want to keep cloudpinyin logic but don't call it.
#include "../../modules/cloudpinyin/cloudpinyin_public.h"
#include "config.h"
#include "customphrase.h"
#include "notifications_public.h"
#include "pinyincandidate.h"
#include "pinyinhelper_public.h"
#include "punctuation_public.h"
#include "spell_public.h"
#include "workerthread.h"
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <ctime>
#include <exception>
#include <fcitx-config/iniparser.h>
#include <fcitx-config/rawconfig.h>
#include <fcitx-utils/capabilityflags.h>
#include <fcitx-utils/charutils.h>
#include <fcitx-utils/event.h>
#include <fcitx-utils/eventloopinterface.h>
#include <fcitx-utils/fdstreambuf.h>
#include <fcitx-utils/i18n.h>
#include <fcitx-utils/key.h>
#include <fcitx-utils/keysym.h>
#include <fcitx-utils/log.h>
#include <fcitx-utils/macros.h>
#include <fcitx-utils/misc.h>
#include <fcitx-utils/standardpaths.h>
#include <fcitx-utils/stringutils.h>
#include <fcitx-utils/textformatflags.h>
#include <fcitx-utils/unixfd.h>
#include <fcitx-utils/utf8.h>
#include <fcitx/action.h>
#include <fcitx/inputcontextmanager.h>
#include <fcitx/surroundingtext.h>
#include <fcitx/addoninstance.h>
#include <fcitx/candidatelist.h>
#include <fcitx/event.h>
#include <fcitx/inputcontext.h>
#include <fcitx/inputcontextmanager.h>
#include <fcitx/inputcontextproperty.h>
#include <fcitx/inputmethodengine.h>
#include <fcitx/inputmethodentry.h>
#include <fcitx/inputpanel.h>
#include <fcitx/instance.h>
#include <fcitx/statusarea.h>
#include <fcitx/text.h>
#include <fcitx/userinterface.h>
#include <fcitx/userinterfacemanager.h>
#include <fcntl.h>
#include <filesystem>
#include <fstream>
#include <functional>
#include <future>
#include <ios>
#include <istream>
#include <iterator>
#include <libime/core/historybigram.h>
#include <libime/core/languagemodel.h>
#include <libime/core/lattice.h>
#include <libime/core/triedictionary.h>
#include <libime/core/userlanguagemodel.h>
#include <libime/pinyin/pinyincontext.h>
#include <libime/pinyin/pinyincorrectionprofile.h>
#include <libime/pinyin/pinyindecoder.h>
#include <libime/pinyin/pinyindictionary.h>
#include <libime/pinyin/pinyinencoder.h>
#include <libime/pinyin/pinyinime.h>
#include <libime/pinyin/pinyinprediction.h>
#include <libime/pinyin/shuangpinprofile.h>
#include <list>
#include <memory>
#include <optional>
#include <ostream>
#include <quickphrase_public.h>
#include <ranges>
#include <regex>
#include <stdexcept>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#ifdef FCITX_HAS_LUA
#include <luaaddon_public.h>
#endif

namespace fcitx {

namespace {

FCITX_DEFINE_LOG_CATEGORY(pinyin, "pinyin");

#define PINYIN_DEBUG() FCITX_LOGC(pinyin, Debug)
#define PINYIN_ERROR() FCITX_LOGC(pinyin, Error)

template <typename T>
std::unique_ptr<CandidateList>
predictCandidateList(PinyinEngine *engine, InputContext *inputContext,
                     const std::vector<T> &words) {
    if (words.empty()) {
        return nullptr;
    }
    auto candidateList = std::make_unique<CommonCandidateList>();
    for (const auto &word : words) {
        if constexpr (std::is_same_v<T, std::string>) {
            candidateList->append<PinyinPredictCandidateWord>(engine, word,
                                                              0.0F);
        } else if constexpr (std::is_same_v<
                                 T,
                                 std::pair<std::string,
                                           libime::PinyinPredictionSource>>) {

            if (word.second == libime::PinyinPredictionSource::Model) {
                candidateList->append<PinyinPredictCandidateWord>(
                    engine, word.first, 0.0F);
            } else if (word.second ==
                       libime::PinyinPredictionSource::Dictionary) {
                candidateList->append<PinyinPredictDictCandidateWord>(
                    engine, word.first, 0.0F);
            }
        } else if constexpr (
            std::is_same_v<T,
                           std::tuple<std::string, float,
                                      libime::PinyinPredictionSource>>) {
            const auto &[text, score, src] = word;
            if (src == libime::PinyinPredictionSource::Model) {
                candidateList->append<PinyinPredictCandidateWord>(engine, text,
                                                                  score);
            } else if (src == libime::PinyinPredictionSource::Dictionary) {
                candidateList->append<PinyinPredictDictCandidateWord>(
                    engine, text, score);
            }
        }
    }
    if (inputContext) {
        candidateList->setActionableImpl(
            std::make_unique<PinyinActionableCandidateList>(engine,
                                                            inputContext));
    }
    candidateList->setSelectionKey(engine->selectionKeys());
    candidateList->setPageSize(*engine->config().pageSize);
    if (!candidateList->empty()) {
        candidateList->setGlobalCursorIndex(0);
    }
    return candidateList;
}

std::tuple<bool, int> englishNess(const std::string &input, bool sp) {
    const auto pys = stringutils::split(input, " ");
    constexpr int fullWeight = -2;
    constexpr int shortWeight = 3;
    constexpr int invalidWeight = 6;
    constexpr int defaultWeight = shortWeight;
    int weight = 0;
    if (std::ranges::any_of(input, charutils::isupper)) {
        return {true,
                std::max<size_t>(1, ((invalidWeight * pys.size()) + 7) / 10)};
    }

    for (const auto &py : pys) {
        if (sp) {
            if (py.size() == 2) {
                weight += fullWeight / 2;
            } else {
                weight += invalidWeight;
            }
        } else {
            if (py == "ng") {
                weight += fullWeight;
            } else {
                auto firstChr = py[0];
                if (firstChr == '\'') {
                    return {false, 0};
                }
                if (firstChr == 'i' || firstChr == 'u' || firstChr == 'v') {
                    weight += invalidWeight;
                } else if (py.size() <= 2) {
                    weight += shortWeight;
                } else if (py.find_first_of("aeiou") != std::string::npos) {
                    weight += fullWeight;
                } else {
                    weight += defaultWeight;
                }
            }
        }
    }

    if (weight < 0) {
        return {false, 0};
    }
    return {false, (weight + 7) / 10};
}

bool isStroke(const std::string &input) {
    static const std::unordered_set<char> py{'h', 'p', 's', 'z', 'n'};
    return std::all_of(input.begin(), input.end(),
                       [](char c) { return py.count(c); });
}

PinyinTabbedCandidateList *currentPinyinTabbed(InputContext *inputContext) {
    auto candidateList = inputContext->inputPanel().candidateList();
    if (!candidateList) {
        return nullptr;
    }
    return dynamic_cast<PinyinTabbedCandidateList *>(candidateList->toTabbed());
}

std::string getEncodedPinyin(const libime::SentenceResult &result) {
    std::string encodedPinyin;
    bool validPinyin = std::all_of(
        result.sentence().begin(), result.sentence().end(),
        [](const libime::LatticeNode *node) {
            if (node->word().empty()) {
                return true;
            }
            const auto *pinyinNode =
                static_cast<const libime::PinyinLatticeNode *>(node);
            return !pinyinNode->encodedPinyin().empty() &&
                   pinyinNode->encodedPinyin().size() % 2 == 0;
        });
    if (validPinyin) {
        for (const auto *node : result.sentence()) {
            const auto *pinyinNode =
                static_cast<const libime::PinyinLatticeNode *>(node);
            encodedPinyin.insert(encodedPinyin.end(),
                                 pinyinNode->encodedPinyin().begin(),
                                 pinyinNode->encodedPinyin().end());
        }
    }
    return encodedPinyin;
}

std::optional<int> selectCharFromCandidateIndex(const Key &key,
                                                PinyinEngineConfig &config) {
    if (key.check(*config.selectLastCharFromPhrase)) {
        return -1;
    }
    if (int idx = key.keyListIndex(*config.selectCharFromPhrase); idx >= 0) {
        return idx;
    }
    return std::nullopt;
}

struct CloudPinyinMatchResult {
    std::vector<libime::HistoryBigram::WordWithCode> context;
    std::string_view word;
    std::string fullPinyin;
};

std::optional<CloudPinyinMatchResult>
matchCloudPinyin(const libime::PinyinContext &context,
                 const std::string &selected, const std::string &word) {
    // This ensure us to convert pinyin to the right one.
    auto sentence = context.preedit(libime::PinyinPreeditMode::RawText);
    std::string_view preedit = sentence;
    // preedit is "selected sentence" + Pinyin string.
    // Validate selected is still the same.
    if (!stringutils::consumePrefix(preedit, selected)) {
        return std::nullopt;
    }
    auto words = context.selectedWordsWithPinyin();
    auto originalSize = words.size();
    auto pinyins = stringutils::split(preedit, " '");
    std::string_view wordView = word;
    // Check word length matches pinyin length.
    // If this doesn't match, then our segmentation doesn't match the cloud
    // pinyin, so doesn't make sense to match further.
    if (pinyins.empty() || pinyins.size() != utf8::length(word)) {
        return std::nullopt;
    }
    if (context.useShuangpin()) {
        for (auto &sppinyin : pinyins) {
            // Likely something goes wrong.
            if (sppinyin.size() > 2) {
                return std::nullopt;
            }
            sppinyin = libime::PinyinEncoder::shuangpinToPinyin(
                sppinyin, *context.ime()->shuangpinProfile());
            if (sppinyin.empty()) {
                return std::nullopt;
            }
        }
    }
    // If our engine based sentence can match the selected sentence, we can
    // reuse the pinyin result from engine to try to match as much as possible.
    // Ideally we can also traverse the lattice, but that's too much work.
    const auto &candidates = context.candidates();
    if (candidates.empty()) {
        return CloudPinyinMatchResult{.context = std::move(words),
                                      .word = wordView,
                                      .fullPinyin =
                                          stringutils::join(pinyins, "\'")};
    }
    auto pinyinsIter = pinyins.begin();
    auto pinyinsEnd = pinyins.end();
    const auto &bestSentence = candidates[0].sentence();
    for (const auto *segment : bestSentence) {
        auto consumed = wordView;
        if (!stringutils::consumePrefix(consumed, segment->word())) {
            break;
        }
        if (!segment->word().empty()) {
            PINYIN_DEBUG() << "Cloud Pinyin can reuse segment "
                           << segment->word();
            const auto *pinyinNode =
                static_cast<const libime::PinyinLatticeNode *>(segment);
            auto pinyinSize = pinyinNode->encodedPinyin().size() / 2;
            if (pinyinSize && static_cast<size_t>(std::distance(
                                  pinyinsIter, pinyinsEnd)) >= pinyinSize) {
                pinyinsIter += pinyinSize;
                words.push_back(libime::HistoryBigram::WordWithCode{
                    segment->word(), pinyinNode->encodedPinyin()});
            } else {
                break;
            }
        }
        wordView = consumed;
    }
    // Special case for all single character, if that happens, try to learn as
    // original word.
    if (utf8::length(wordView) == 1 &&
        std::ranges::all_of(words,
                            [](const libime::HistoryBigram::WordWithCode &w) {
                                return utf8::length(w.first) == 1;
                            })) {
        words.resize(originalSize);
        wordView = word;
        pinyinsIter = pinyins.begin();
    }
    return CloudPinyinMatchResult{
        .context = std::move(words),
        .word = wordView,
        .fullPinyin = stringutils::join(pinyinsIter, pinyinsEnd, "\'")};
}

} // namespace

namespace {
using Habit = libime::PinyinHabitMemory;

float staticCandidateSelfInfo(const libime::LanguageModel *lm,
                              const libime::SentenceResult *sent,
                              std::string_view text);

std::string preceding(const std::vector<libime::HistoryBigram::WordWithCode> &words) {
    std::string result;
    for (const auto &[word, _] : words) result += word;
    return result;
}

Habit::Context withHistory(
    Habit::Context ctx,
    const std::vector<libime::HistoryBigram::WordWithCode> &words) {
    if (ctx.role != 1 && !words.empty()) {
        ctx.previous = words.back().first;
        if (words.size() >= 2) {
            ctx.penultimate = words[words.size() - 2].first;
        }
    }
    return ctx;
}

void captureDisplayed(InputContext *ic, Habit::Exposure &exposure) {
    if (!exposure.generation || !exposure.displayed.empty()) return;
    const auto &list = ic->inputPanel().candidateList();
    if (!list || ic->capabilityFlags().testAny(CapabilityFlag::PasswordOrSensitive)) return;
    if (const auto *bulk = list->toBulk()) {
        for (int i = 0; i < std::min(3, bulk->totalSize()); ++i) {
            exposure.displayed.push_back(bulk->candidateFromAll(i).text().toString());
        }
    }
}

std::string surroundingBeforeCursor(InputContext *ic, size_t maxBytes = 72) {
    if (!ic || ic->capabilityFlags().testAny(CapabilityFlag::PasswordOrSensitive) ||
        !ic->capabilityFlags().test(CapabilityFlag::SurroundingText)) {
        return {};
    }
    const auto &surr = ic->surroundingText();
    if (!surr.isValid()) {
        return {};
    }
    const std::string &text = surr.text();
    if (text.empty() || !utf8::validate(text)) {
        return {};
    }
    const size_t cursor = std::min(surr.cursor(), surr.anchor());
    size_t bytePos = 0;
    size_t ci = 0;
    auto range = utf8::MakeUTF8CharRange(text);
    for (auto it = range.begin(); it != range.end() && ci < cursor;
         ++it, ++ci) {
        bytePos += it.charLength();
    }
    if (bytePos == 0) {
        return {};
    }
    size_t start = bytePos > maxBytes ? (bytePos - maxBytes) : 0;
    while (start < bytePos &&
           (static_cast<unsigned char>(text[start]) & 0xC0) == 0x80) {
        ++start;
    }
    return text.substr(start, bytePos - start);
}

Habit::Exposure recallHabits(libime::PinyinPersonalProfile &profile,
                             const std::vector<libime::HistoryBigram::WordWithCode> &words,
                             std::string_view input,
                             std::string_view fullSurrounding = {},
                             const std::vector<std::string> &livingClauseWords = {}) {
    Habit::Exposure exposure;
    auto &memory = profile.habits();
    const auto &twin = profile.userTwin();
    exposure.context = withHistory(profile.habitContext(), words);
    exposure.generation = memory.generation();
    exposure.predict = input.empty();
    // Activate the Mio-HBT 24-dim Private Semantic Field + Persona BMA topic hook!
    Habit::TopicScore topicCb;
    if (twin.enabled() &&
        (twin.semanticVocabSize() > 0 || twin.personaCount() >= 2)) {
        topicCb = [&twin](std::string_view w) -> float {
            return twin.scoreTopicWord(w) + 0.45F * twin.scorePersonaWord(w);
        };
    }
    exposure.personal =
        memory.complete(exposure.context, preceding(words), input, topicCb);

    // Living v2 1-3 key context-aware prefix completion (reuses cached KV-Cache
    // from last commit, zero Transformer recomputation, includes OOV slang!)
    if (!input.empty() && input.size() <= 3 &&
        (!livingClauseWords.empty() || !words.empty()) &&
        memory.options().livingModel && profile.living().isReady() &&
        profile.activeInputRole() != libime::InputRole::SearchQuery) {
        std::vector<std::string> priorWords;
        if (!livingClauseWords.empty()) {
            priorWords = livingClauseWords;
        } else {
            priorWords.reserve(words.size());
            for (const auto &[w, _] : words) {
                if (!w.empty()) {
                    priorWords.push_back(w);
                }
            }
        }
        const auto livingCands = profile.living().completePrefix(
            profile.livingContext(), priorWords, input, 3);
        for (const auto &lc : livingCands) {
            if (lc.word.empty() || lc.pinyin.empty()) {
                continue;
            }
            const bool dup = std::ranges::any_of(
                exposure.personal,
                [&](const Habit::Suggestion &s) { return s.word == lc.word; });
            if (dup) {
                continue;
            }
            Habit::Suggestion cand;
            cand.word = lc.word;
            cand.pinyin = lc.pinyin;
            cand.score = 1.65F + lc.prob * 2.2F + (lc.isPersonal ? 0.35F : 0.0F);
            cand.reasons = Habit::ContextMatch | Habit::Continuing | Habit::Phrase;
            cand.confirmations = lc.isPersonal ? 2 : 1;
            cand.promote = (lc.isPersonal && lc.prob >= 0.45F);
            cand.partial = true;
            exposure.personal.push_back(std::move(cand));
        }
    }

    // Always check Typed-Slot templates (<MONEY>/<TIME>/<DATE>/<NUM>/<ENG>)
    // when surrounding text is available so exact slot matches are never
    // starved by generic habits, then merge & sort by score!
    if (twin.enabled() && !fullSurrounding.empty()) {
        const auto slots = twin.matchSlotTemplates(fullSurrounding, input, 3);
        if (!slots.empty()) {
            const size_t cap = std::max<size_t>(3, exposure.personal.size());
            for (const auto &sl : slots) {
                const bool dup = std::ranges::any_of(
                    exposure.personal,
                    [&](const Habit::Suggestion &s) { return s.word == sl.word; });
                if (dup) {
                    continue;
                }
                Habit::Suggestion cand;
                cand.word = sl.word;
                cand.pinyin = sl.pinyin;
                cand.score = 1.75F + sl.score;
                cand.reasons = Habit::ContextMatch | Habit::Phrase;
                cand.confirmations = sl.hits;
                cand.promote = (sl.hits >= 3);
                cand.partial = false;
                exposure.personal.push_back(std::move(cand));
            }
            std::stable_sort(exposure.personal.begin(), exposure.personal.end(),
                             [](const Habit::Suggestion &a,
                                const Habit::Suggestion &b) {
                                 return a.score > b.score;
                             });
            if (exposure.personal.size() > cap) {
                exposure.personal.resize(cap);
            }
        }
    }
    return exposure;
}
} // namespace

void PinyinEngine::applyHabits(
    InputContext *ic, PinyinState *state,
    const std::vector<libime::HistoryBigram::WordWithCode> &context,
    libime::PinyinPrediction::ScoredCandidates &words) {
    state->predictionExposure_ = {};
    auto &profile = ime_->personalProfile();
    if (!shouldLearn(ic) || !ime_->adaptiveCandidateLearning() ||
        !profile.habits().options().enabled || !profile.habits().options().phrases ||
        profile.activeInputRole() == libime::InputRole::SearchQuery) return;
    auto &e = state->predictionExposure_;
    const std::string rawBefore = surroundingBeforeCursor(ic);
    e = recallHabits(profile, context, {}, rawBefore, state->livingClauseWords_);
    libime::PinyinPrediction::blendHabitsScored(words, e, *config_.predictionSize);
    if (*config_.learning && profile.habits().options().livingModel &&
        !state->livingClauseWords_.empty() && profile.living().isReady()) {
        libime::PinyinPrediction::blendContinuation(
            words, profile.living().predictContinuation(profile.livingContext(),
                                                        state->livingClauseWords_),
            *config_.predictionSize);
    }
}

PinyinState::PinyinState(PinyinEngine *engine) : context_(engine->ime()) {
    context_.setMaxSentenceLength(35);
}

bool PinyinEngine::initPredict(InputContext *inputContext) {
    auto *state = inputContext->propertyFor(&factory_);
    const bool sensitive = inputContext->capabilityFlags().testAny(
        CapabilityFlag::PasswordOrSensitive);
    state->context_.setSensitiveField(sensitive);
    // clear state no matter what.
    state->predictWords_.reset();
    state->predictionExposure_ = {};
    if (sensitive) {
        state->context_.clearContextWords();
        state->livingClauseWords_.clear();
        return false;
    }
    auto &context = state->context_;
    auto priorContext = context.contextWordsWithPinyin();
    auto selected = context.selectedWordsWithPinyin();
    if (selected.empty()) {
        return false;
    }
    if (!*config_.predictionEnabled) {
        if (*config_.keepCurrentContext) {
            context.appendContextWordsWithPinyin(selected);
        }
        return false;
    }

    auto lmState = context.state();
    std::vector<libime::HistoryBigram::WordWithCode> fullPredictWords;
    fullPredictWords.reserve(priorContext.size() + selected.size());
    for (auto &w : priorContext) {
        fullPredictWords.push_back(std::move(w));
    }
    for (const auto &w : selected) {
        fullPredictWords.push_back(w);
    }
    constexpr size_t maxPredictCtx = 5;
    if (fullPredictWords.size() > maxPredictCtx) {
        fullPredictWords.erase(
            fullPredictWords.begin(),
            fullPredictWords.begin() +
                static_cast<ptrdiff_t>(fullPredictWords.size() - maxPredictCtx));
    }

    auto words = prediction_.predictWithScore(lmState, fullPredictWords,
                                              *config_.predictionSize);
    applyHabits(inputContext, state, fullPredictWords, words);
    if (*config_.keepCurrentContext) {
        context.appendContextWordsWithPinyin(selected);
    }
    if (auto candidateList =
            predictCandidateList(this, inputContext, words)) {
        auto &inputPanel = inputContext->inputPanel();
        state->context_.clear();
        state->predictWords_ = std::move(fullPredictWords);
        inputPanel.setCandidateList(std::move(candidateList));
        inputContext->updatePreedit();
        inputContext->updateUserInterface(UserInterfaceComponent::InputPanel);
        return true;
    }
    return false;
}

void PinyinEngine::updatePredict(InputContext *inputContext) {
    inputContext->inputPanel().reset();

    auto *state = inputContext->propertyFor(&factory_);
    const bool sensitive = inputContext->capabilityFlags().testAny(
        CapabilityFlag::PasswordOrSensitive);
    state->context_.setSensitiveField(sensitive);
    if (sensitive) {
        state->predictionExposure_ = {};
        state->livingClauseWords_.clear();
        resetPredict(inputContext);
        return;
    }
    assert(state->predictWords_.has_value());
    if (*config_.keepCurrentContext) {
        state->context_.setContextWordsWithPinyin(*state->predictWords_);
    }
    libime::State lmState = ime_->model()->nullState();
    libime::State outState;
    std::vector<libime::WordNode> nodes;
    nodes.reserve(state->predictWords_->size());
    for (const auto &[word, _] : *state->predictWords_) {
        nodes.emplace_back(word, ime_->model()->index(word));
        ime_->model()->score(lmState, nodes.back(), outState);
        lmState = outState;
    }
    auto words = prediction_.predictWithScore(lmState, *state->predictWords_,
                                              *config_.predictionSize);
    applyHabits(inputContext, state, *state->predictWords_, words);
    if (auto candidateList =
            predictCandidateList(this, inputContext, words)) {
        auto &inputPanel = inputContext->inputPanel();
        inputPanel.setCandidateList(std::move(candidateList));
    } else {
        // Clear if we can't do predict.
        // This help other code to detect whether we are in predict.
        state->predictWords_.reset();
    }
    inputContext->updatePreedit();
    inputContext->updateUserInterface(UserInterfaceComponent::InputPanel);
}

#ifdef FCITX_HAS_LUA
std::vector<std::string>
PinyinEngine::luaCandidateTrigger(InputContext *ic,
                                  const std::string &candidateString) {
    std::vector<std::string> result;
    RawConfig arg;
    arg.setValue(candidateString);
    auto ret = imeapi()->call<ILuaAddon::invokeLuaFunction>(
        ic, "candidateTrigger", arg);
    const auto *length = ret.valueByPath("Length");
    try {
        if (length) {
            auto n = std::stoi(*length);
            for (int i = 0; i < n; i++) {
                const auto *candidate = ret.valueByPath(std::to_string(i));
                if (candidate && !candidate->empty()) {
                    result.push_back(*candidate);
                }
            }
        }
    } catch (...) {
    }
    return result;
}
#endif

std::pair<Text, Text> PinyinEngine::preedit(InputContext *inputContext) const {
    auto *state = inputContext->propertyFor(&factory_);
    PreeditMode mode =
        inputContext->capabilityFlags().test(CapabilityFlag::Preedit)
            ? *config_.preeditMode
            : PreeditMode::No;
    // Use const ref to avoid accidentally change anything.
    const auto &context = state->context_;
    auto preeditWithCursor = context.preeditWithCursor();
    // client preedit can be empty/pinyin/preview depends on config
    Text clientPreedit;
    Text preedit;
    switch (mode) {
    case PreeditMode::ComposingPinyin:
        if (*config_.preeditCursorPositionAtBeginning) {
            clientPreedit.append(
                preeditWithCursor.first.substr(0, preeditWithCursor.second),
                {TextFormatFlag::HighLight, TextFormatFlag::Underline});
            clientPreedit.append(
                preeditWithCursor.first.substr(preeditWithCursor.second),
                TextFormatFlag::Underline);
            clientPreedit.setCursor(0);
        } else {
            clientPreedit.append(preeditWithCursor.first,
                                 TextFormatFlag::Underline);
            clientPreedit.setCursor(preeditWithCursor.second);
        }
        break;
    case PreeditMode::CommitPreview:
        clientPreedit.append(context.sentence(), TextFormatFlag::Underline);
        if (*config_.preeditCursorPositionAtBeginning) {
            clientPreedit.setCursor(0);
        } else {
            clientPreedit.setCursor(context.selectedSentence().size());
        }
        [[fallthrough]];
    case PreeditMode::No:
        preedit.append(preeditWithCursor.first);
        preedit.setCursor(preeditWithCursor.second);
        break;
    }
    return {std::move(clientPreedit), std::move(preedit)};
}

std::string
PinyinEngine::preeditCommitString(InputContext *inputContext) const {
    auto *state = inputContext->propertyFor(&factory_);
    // Use const ref to avoid accidentally change anything.
    const auto &context = state->context_;

    const auto &userInput = context.userInput();
    const auto selectedLength = context.selectedLength();

    return context.selectedSentence() +
           userInput.substr(selectedLength,
                            userInput.length() - selectedLength);
}

void PinyinEngine::updatePreedit(InputContext *inputContext) const {
    auto &inputPanel = inputContext->inputPanel();
    auto [clientPreedit, preedit] = this->preedit(inputContext);
    inputPanel.setClientPreedit(clientPreedit);
    inputPanel.setPreedit(preedit);
}

void PinyinEngine::updatePuncPreedit(InputContext *inputContext) const {
    auto candidateList = inputContext->inputPanel().candidateList();

    if (inputContext->capabilityFlags().test(CapabilityFlag::Preedit)) {
        if (candidateList->cursorIndex() >= 0) {
            Text preedit;

            const auto &candidate =
                candidateList->candidate(candidateList->cursorIndex());
            if (const auto *puncCandidate =
                    dynamic_cast<const PinyinPunctuationCandidateWord *>(
                        &candidate)) {
                preedit.append(puncCandidate->word());
            }

            preedit.setCursor(preedit.textLength());
            inputContext->inputPanel().setClientPreedit(preedit);
        }
        inputContext->updatePreedit();
    }
}

void PinyinEngine::updatePuncCandidate(
    InputContext *inputContext, const std::string &original,
    const std::vector<std::string> &candidates) const {
    inputContext->inputPanel().reset();
    auto *state = inputContext->propertyFor(&factory_);
    auto puncCandidateList = std::make_unique<CommonCandidateList>();
    puncCandidateList->setPageSize(*config_.pageSize);
    puncCandidateList->setCursorPositionAfterPaging(
        CursorPositionAfterPaging::ResetToFirst);
    for (const auto &result : candidates) {
        puncCandidateList->append<PinyinPunctuationCandidateWord>(
            this, result, original == result);
    }
    puncCandidateList->setCursorIncludeUnselected(false);
    puncCandidateList->setCursorKeepInSamePage(false);
    puncCandidateList->setGlobalCursorIndex(0);
    puncCandidateList->setSelectionKey(selectionKeys_);
    state->mode_ = PinyinMode::Punctuation;
    inputContext->inputPanel().setCandidateList(std::move(puncCandidateList));
    updatePuncPreedit(inputContext);
    inputContext->updateUserInterface(UserInterfaceComponent::InputPanel);
}

void PinyinEngine::updateUI(InputContext *inputContext) {
    auto *state = inputContext->propertyFor(&factory_);
    state->context_.setSensitiveField(inputContext->capabilityFlags().testAny(
        CapabilityFlag::PasswordOrSensitive));
    if (state->context_.selected()) captureDisplayed(inputContext, state->shortcutExposure_);
    inputContext->inputPanel().reset();
    // Use const ref to avoid accidentally change anything.
    const auto &context = state->context_;
    if (context.selected()) {
        auto sentence = context.sentence();
        auto &profile = ime_->personalProfile();
        state->selectedPrediction_ = {};
        state->lastHabitCommit_ = 0;
        state->lastLivingCommitId_ = 0;
        state->preCommitSuffix_.clear();
        if (shouldLearn(inputContext)) {
            const uint64_t nowMs = static_cast<uint64_t>(
                std::chrono::duration_cast<std::chrono::milliseconds>(
                    std::chrono::steady_clock::now().time_since_epoch())
                    .count());
            const float chooseLatMs =
                (state->lastTypeEpochMs_ > 0 && nowMs >= state->lastTypeEpochMs_)
                    ? static_cast<float>(
                          std::min<uint64_t>(nowMs - state->lastTypeEpochMs_, 15000ULL))
                    : 0.0F;
            state->lastTypeEpochMs_ = 0;
            const std::string editorBefore = surroundingBeforeCursor(inputContext);
            if (!editorBefore.empty()) {
                size_t keepStart =
                    editorBefore.size() > 16 ? (editorBefore.size() - 16) : 0;
                while (keepStart < editorBefore.size() &&
                       (static_cast<unsigned char>(editorBefore[keepStart]) & 0xC0) == 0x80) {
                    ++keepStart;
                }
                state->preCommitSuffix_ = editorBefore.substr(keepStart);
            }
            auto isTurnStartText = [](std::string_view sv) {
                while (!sv.empty() && (sv.back() == ' ' || sv.back() == '\t')) {
                    sv.remove_suffix(1);
                }
                if (sv.empty()) {
                    return true;
                }
                const unsigned char last =
                    static_cast<unsigned char>(sv.back());
                if (last == '\n' || last == '\r' || last == '.' ||
                    last == '!' || last == '?' || last == ';') {
                    return true;
                }
                return sv.ends_with("。") || sv.ends_with("！") ||
                       sv.ends_with("？") || sv.ends_with("；");
            };
            const bool isTurnStart =
                inputContext->capabilityFlags().test(
                    CapabilityFlag::SurroundingText) &&
                        inputContext->surroundingText().isValid()
                    ? isTurnStartText(editorBefore)
                    : context.contextWordsWithPinyin().empty();
            std::string rawBefore =
                editorBefore.empty()
                    ? preceding(context.contextWordsWithPinyin())
                    : editorBefore;
            const float selfInfo =
                staticCandidateSelfInfo(ime_->model(), nullptr, sentence);
            state->context_.setPendingTwinMeta(std::move(rawBefore),
                                               chooseLatMs, selfInfo);
            state->context_.learn();
            dirtyPersonalCommits_++;
            state->lastCommitRecord_ = state->context_.lastLearnRecord();
            if (ime_->adaptiveCandidateLearning() && profile.habits().options().enabled &&
                (state->lastCommitRecord_.valid || context.selectedFullPinyin().empty())) {
                const auto &rec = state->lastCommitRecord_;
                const auto history = context.contextWordsWithPinyin();
                state->lastHabitCommit_ = profile.habits().commit(
                    withHistory(profile.habitContext(), history), preceding(history),
                    sentence, rec.targetPinyin,
                    context.useShuangpin() || rec.wasCorrection ? std::string_view{} : rec.rawInput,
                    state->predictionExposure_, false, &state->shortcutExposure_,
                    isTurnStart);
                if (profile.habits().options().livingModel &&
                    profile.activeInputRole() != libime::InputRole::SearchQuery) {
                    if (isTurnStart) {
                        state->livingClauseWords_.clear();
                    }
                    std::vector<std::string> priorWords;
                    if (!isTurnStart) {
                        if (!state->livingClauseWords_.empty()) {
                            priorWords = state->livingClauseWords_;
                        } else {
                            priorWords.reserve(history.size());
                            for (const auto &[w, _] : history) {
                                if (!w.empty()) {
                                    priorWords.push_back(w);
                                }
                            }
                        }
                    }
                    const auto selSegs = context.selectedWordsWithPinyin();
                    std::vector<std::pair<std::string, std::string>> segPairs;
                    segPairs.reserve(selSegs.size());
                    for (const auto &[sw, encPy] : selSegs) {
                        if (sw.empty()) continue;
                        std::string decPy;
                        if (!encPy.empty()) {
                            try {
                                decPy = libime::PinyinEncoder::decodeFullPinyin(
                                    encPy);
                            } catch (const std::exception &) {
                            }
                        }
                        segPairs.emplace_back(sw, std::move(decPy));
                    }
                    if (segPairs.size() >= 2) {
                        state->lastLivingCommitId_ =
                            profile.living().observeCommitSegments(
                                profile.livingContext(), priorWords, segPairs,
                                false);
                    } else {
                        const std::string &singlePy =
                            (!segPairs.empty() && !segPairs[0].second.empty())
                                ? segPairs[0].second
                                : rec.targetPinyin;
                        state->lastLivingCommitId_ =
                            profile.living().observeCommit(
                                profile.livingContext(), priorWords, sentence,
                                singlePy, false);
                    }
                    if (!segPairs.empty()) {
                        for (const auto &[sw, _] : segPairs) {
                            state->livingClauseWords_.push_back(sw);
                        }
                    } else if (!sentence.empty()) {
                        state->livingClauseWords_.push_back(sentence);
                    }
                    constexpr size_t kMaxLivingClauseWords = 24;
                    if (state->livingClauseWords_.size() > kMaxLivingClauseWords) {
                        state->livingClauseWords_.erase(
                            state->livingClauseWords_.begin(),
                            state->livingClauseWords_.begin() +
                                static_cast<ptrdiff_t>(
                                    state->livingClauseWords_.size() -
                                    kMaxLivingClauseWords));
                    }
                }
            }
            if (dirtyPersonalCommits_ >= 20) {
                savePersonalIfDirty(120, 20);
            }
        } else {
            state->lastCommitRecord_ = {};
            state->livingClauseWords_.clear();
            profile.habits().breakSequence();
            profile.living().breakSequence();
        }
        state->shortcutExposure_ = {};
        state->predictionExposure_ = {};
        state->awaitingPostCommitBackspace_ =
            !sentence.empty() && state->lastCommitRecord_.valid;
        if (state->awaitingPostCommitBackspace_) {
            state->lastCommitEpochMs_ = static_cast<uint64_t>(
                std::chrono::duration_cast<std::chrono::milliseconds>(
                    std::chrono::steady_clock::now().time_since_epoch())
                    .count());
        } else {
            state->lastCommitEpochMs_ = 0;
        }
        if (shouldLearn(inputContext) && !sentence.empty()) {
            lastCommittedOpenerEcho_ = sentence;
        } else {
            lastCommittedOpenerEcho_.clear();
        }
        inputContext->commitString(sentence);
        const bool showedPredict = initPredict(inputContext);
        if (!showedPredict) {
            state->context_.clear();
            inputContext->updatePreedit();
            inputContext->updateUserInterface(UserInterfaceComponent::InputPanel);
        }
        return;
    }

    state->shortcutExposure_ = {};
    do {
        if (context.userInput().empty()) {
            break;
        }
        // Update Preedit.
        updatePreedit(inputContext);
        auto &inputPanel = inputContext->inputPanel();
        // Update candidate
        const auto &pinyinCandidates = context.candidatesToCursor();
        auto &profile = ime_->personalProfile();
        std::optional<std::pair<std::string, std::string>> stagedRecall;
        std::vector<libime::PinyinPersonalProfile::EphemeralMatch>
            ephemeralMatches;
        std::string decodedMatchInput;
        if (context.selectedLength() < context.cursor() &&
            context.cursor() == context.size() && shouldLearn(inputContext) &&
            ime_->adaptiveCandidateLearning()) {
            const auto tailInput =
                context.userInput().substr(context.selectedLength());
            if (!context.useShuangpin() && tailInput.size() >= 3) {
                stagedRecall =
                    ime_->personalProfile().stagingPhraseForInput(tailInput);
            }
            if (!context.useShuangpin()) {
                decodedMatchInput = tailInput;
            } else if (tailInput.size() >= 2 && (tailInput.size() % 2) == 0 &&
                       ime_->shuangpinProfile()) {
                std::string decoded;
                bool ok = true;
                for (size_t i = 0; i < tailInput.size(); i += 2) {
                    auto full = libime::PinyinEncoder::shuangpinToPinyin(
                        std::string_view(tailInput).substr(i, 2),
                        *ime_->shuangpinProfile());
                    if (full.empty()) {
                        ok = false;
                        break;
                    }
                    decoded += full;
                }
                if (ok) {
                    decodedMatchInput = std::move(decoded);
                }
            }
            if (decodedMatchInput.empty() && context.useShuangpin() &&
                !pinyinCandidates.empty()) {
                decodedMatchInput =
                    context.candidateFullPinyin(pinyinCandidates.front());
            }
            if (decodedMatchInput.size() >= 2) {
                ephemeralMatches =
                    ime_->personalProfile().matchEphemeralEntities(
                        decodedMatchInput, 3);
            }
        }
        if (shouldLearn(inputContext) && ime_->adaptiveCandidateLearning() &&
            profile.habits().options().enabled &&
            profile.activeInputRole() != libime::InputRole::SearchQuery &&
            context.selectedLength() == 0 && context.cursor() == context.size()) {
            const std::string_view habitInput =
                context.useShuangpin() ? std::string_view(decodedMatchInput)
                                       : std::string_view(context.userInput());
            if (!habitInput.empty()) {
                const std::string rawBefore =
                    surroundingBeforeCursor(inputContext);
                state->shortcutExposure_ = recallHabits(
                    profile, context.contextWordsWithPinyin(), habitInput,
                    rawBefore, state->livingClauseWords_);
            }
        }
        auto &habits = state->shortcutExposure_.personal;
        if (pinyinCandidates.empty() && !stagedRecall && habits.empty() &&
            ephemeralMatches.empty()) {
            break;
        }

        // Setup candidate list.
        auto candidateList = std::make_unique<CommonCandidateList>();
        candidateList->setPageSize(*config_.pageSize);
        candidateList->setCursorPositionAfterPaging(
            CursorPositionAfterPaging::ResetToFirst);

        // Precompute some values.
        const auto selectedLength = context.selectedLength();
        const auto selectedSentence = context.selectedSentence();

        const bool fullResult = (context.cursor() == context.size() ||
                                 context.cursor() == context.selectedLength());

        const auto pyLength = context.cursor() > selectedLength
                                  ? context.cursor() - selectedLength
                                  : std::string::npos;
        const auto pyBeforeCursor =
            context.userInput().substr(selectedLength, pyLength);

        std::unordered_map<std::string,
                           std::unique_ptr<PinyinAbstractCandidateWord>>
            customCandidateMap;
        /// Create custom phrase candidate {{{
        do {
            const auto *results = customPhrase_.lookup(pyBeforeCursor);
            if (!results) {
                break;
            }
            for (const auto &result : *results) {
                if (result.order() <= 0) {
                    continue;
                }
                auto phrase =
                    result.evaluate([this, inputContext](std::string_view key) {
                        return evaluateCustomPhrase(inputContext, key);
                    });
                if (customCandidateMap.contains(phrase)) {
                    continue;
                }
                std::string customPhrase =
                    result.isDynamic() ? result.value() : phrase;
                customCandidateMap.emplace(
                    phrase, std::make_unique<CustomPhraseCandidateWord>(
                                this, pyBeforeCursor.size(),
                                CandidateOrder{result.order() - 1,
                                               customCandidateMap.size()},
                                phrase, std::move(customPhrase)));
            }
        } while (false);
        /// }}}

        // User-pinned phrases have absolute priority. Never demote the native
        // first choice just because it was also recalled as a weak shortcut.
        size_t habitPosition = 0;
        const bool exactSyllable = !habits.empty() && !pinyinCandidates.empty() &&
            !context.candidateIsCorrection(0) &&
            context.candidateFullPinyin(pinyinCandidates.front()) == context.userInput();
        for (auto &s : habits) {
            if (s.pinyin.empty() || customCandidateMap.contains(s.word)) continue;
            const auto &py = context.userInput();
            const bool originalTop = !pinyinCandidates.empty() &&
                                     pinyinCandidates.front().toString() == s.word;
            if (originalTop) continue;
            std::vector<char> encoded;
            try {
                encoded = libime::PinyinEncoder::encodeFullPinyinWithFlags(
                    s.pinyin, libime::PinyinFuzzyFlag::VE_UE);
            } catch (const std::invalid_argument &) {
                continue;
            }
            if (encoded.empty()) continue;
            if (encoded.size() / 2 > py.size() || py.size() < 2 ||
                (exactSyllable && encoded.size() > 2)) {
                s.promote = false;
            }
            const bool allowHead = s.promote && customCandidateMap.empty();
            const size_t pos = allowHead ? 0 : std::max<size_t>(
                habitPosition, s.confirmations < 2 ? 2 : 1);
            customCandidateMap.emplace(s.word,
                std::make_unique<PersonalAbbreviationCandidateWord>(
                    this, py.size(), CandidateOrder{pos, customCandidateMap.size()},
                    s.word, std::string(encoded.begin(), encoded.end()),
                    PersonalAbbreviationCandidateWord::Source::Habit));
            habitPosition = pos + 1;
        }

        if (stagedRecall && !customCandidateMap.contains(stagedRecall->second) &&
            !context.candidatesToCursorSet().contains(stagedRecall->second)) {
            try {
                const auto encoded =
                    libime::PinyinEncoder::encodeFullPinyinWithFlags(
                        stagedRecall->first, libime::PinyinFuzzyFlag::VE_UE);
                if (!encoded.empty()) {
                    customCandidateMap.emplace(
                        stagedRecall->second,
                        std::make_unique<PersonalAbbreviationCandidateWord>(
                            this, pyBeforeCursor.size(),
                            CandidateOrder{1 + customCandidateMap.size(),
                                           customCandidateMap.size()},
                            stagedRecall->second,
                            std::string(encoded.begin(), encoded.end()),
                            PersonalAbbreviationCandidateWord::Source::
                                Staging));
                }
            } catch (const std::exception &) {
            }
        }

        // L2 Dynamic Long-Context Prior injection + Zero-Shot Ephemeral Pinyin
        // Trie overlay: surface long-context predicted words and document/chat
        // entities directly during pinyin composition (full pinyin & shuangpin).
        auto injectOverlayMatch = [&](const libime::PinyinPersonalProfile::EphemeralMatch &em) {
            if (em.word.empty() || em.pinyin.empty() ||
                customCandidateMap.contains(em.word) ||
                context.candidatesToCursorSet().contains(em.word)) {
                return;
            }
            try {
                const auto encoded =
                    libime::PinyinEncoder::encodeFullPinyinWithFlags(
                        em.pinyin, libime::PinyinFuzzyFlag::VE_UE);
                if (!encoded.empty()) {
                    customCandidateMap.emplace(
                        em.word,
                        std::make_unique<PersonalAbbreviationCandidateWord>(
                            this, pyBeforeCursor.size(),
                            CandidateOrder{1 + customCandidateMap.size(),
                                           customCandidateMap.size()},
                            em.word,
                            std::string(encoded.begin(), encoded.end()),
                            PersonalAbbreviationCandidateWord::Source::
                                Ephemeral));
                }
            } catch (const std::exception &) {
            }
        };
        for (const auto &em : ephemeralMatches) {
            injectOverlayMatch(em);
        }
        if (pinyinCandidates.empty() && customCandidateMap.empty()) {
            break;
        }

        /// Create cloud candidate. {{{
        if (*config_.cloudPinyinEnabled && cloudpinyin() &&
            !pinyinCandidates.empty() &&
            !inputContext->capabilityFlags().testAny(
                CapabilityFlag::PasswordOrSensitive) &&
            fullResult) {
            using namespace std::placeholders;
            auto fullPinyin = context.useShuangpin()
                                  ? context.candidateFullPinyin(0)
                                  : context.userInput().substr(selectedLength);
            auto cand = std::make_unique<CustomCloudPinyinCandidateWord>(
                this, fullPinyin, selectedSentence, inputContext,
                [this](InputContext *ic, const std::string &selected,
                       const std::string &word) {
                    cloudPinyinSelected(ic, selected, word);
                },
                CandidateOrder{*config_.cloudPinyinIndex - 1,
                               customCandidateMap.size()});
            if (!cand->filled() ||
                (!cand->word().empty() &&
                 !customCandidateMap.contains(cand->word()) &&
                 !context.candidatesToCursorSet().contains(cand->word()))) {
                customCandidateMap.emplace(cand->word(), std::move(cand));
            }
        }
        /// }}}

        /// Create spell candidate {{{
        auto [parsedPy, parsedPyCursor] = state->context_.preeditWithCursor(
            libime::PinyinPreeditMode::RawText);
        if (*config_.spellEnabled && spell() &&
            parsedPyCursor >= selectedSentence.size() &&
            selectedLength <= context.cursor()) {
            const size_t unselectedCursor =
                parsedPyCursor - selectedSentence.size();
            const std::string unselectedParsedPy = parsedPy.substr(
                selectedSentence.size(),
                unselectedCursor > 0 ? unselectedCursor : std::string::npos);
            auto [hasUpper, engNess] =
                englishNess(unselectedParsedPy, context.useShuangpin());
            std::string preferredCase;
            if (!pyBeforeCursor.empty() && shouldLearn(inputContext) &&
                ime_->adaptiveCandidateLearning()) {
                preferredCase =
                    ime_->personalProfile().preferredMixedCase(pyBeforeCursor);
            }
            if (engNess || !preferredCase.empty()) {
                std::vector<std::string> results;
                if (engNess && pyBeforeCursor.size() <= 48) {
                    const int cappedEngNess = std::min<int>(engNess, 10);
                    results = spell()->call<ISpell::hintWithProvider>(
                        "en", SpellProvider::Custom, pyBeforeCursor,
                        cappedEngNess);
                }

                // Surface learned preferred casing for mixed-script/English
                // tech words (e.g. "ios" -> "iOS", "github" -> "GitHub", "pr" -> "PR").
                if (!preferredCase.empty() &&
                    std::find(results.begin(), results.end(), preferredCase) ==
                        results.end()) {
                    results.insert(results.begin(), std::move(preferredCase));
                }

                // Our hint doesn't work well with mixed case, so, always put a
                // word as is.
                if (hasUpper && !pyBeforeCursor.empty()) {
                    if (std::find(results.begin(), results.end(),
                                  pyBeforeCursor) == results.end()) {
                        if (!charutils::isupper(pyBeforeCursor[0])) {
                            results.insert(results.begin(), pyBeforeCursor);
                        } else {
                            results.push_back(pyBeforeCursor);
                        }
                    }
                }

                int position = hasUpper ? 0 : 1;
                for (const auto &result : results) {
                    if (customCandidateMap.contains(result)) {
                        continue;
                    }
                    customCandidateMap.emplace(
                        result, std::make_unique<SpellCandidateWord>(
                                    this, result, pyBeforeCursor.size(),
                                    CandidateOrder{position++,
                                                   customCandidateMap.size()}));
                }
            }
        }
        /// }}}

        /// Create stroke candidate {{{
        if (*config_.strokeCandidateEnabled && pinyinhelper() &&
            context.selectedLength() == 0 && fullResult &&
            isStroke(context.userInput())) {
            int limit = (context.userInput().size() + 4) / 5;
            limit = std::min(limit, 3);
            auto results = pinyinhelper()->call<IPinyinHelper::lookupStroke>(
                context.userInput(), limit);

            int strokeCandsPos =
                *config_.pageSize - static_cast<int>(results.size());
            if (strokeCandsPos < 0) {
                strokeCandsPos = *config_.pageSize - 1;
            }
            for (auto &result : results) {
                utf8::getChar(result.first);
                auto py = pinyinhelper()->call<IPinyinHelper::lookup>(
                    utf8::getChar(result.first));
                auto pystr = stringutils::join(py, " ");
                customCandidateMap.try_emplace(
                    result.first,
                    std::make_unique<StrokeCandidateWord>(
                        this, result.first, pystr, context.userInput().size(),
                        CandidateOrder{strokeCandsPos++,
                                       customCandidateMap.size()}));
            }
        }
        /// }}}

        const auto candidateCompare = [](const auto &lhs, const auto &rhs) {
            return lhs->sortOrder() < rhs->sortOrder();
        };

        // Save the middle point for inplace_merge.
        std::vector<std::unique_ptr<PinyinAbstractCandidateWord>> candidates;
        std::unordered_map<std::string, std::vector<PinyinCandidateWord *>>
            candidateSet;

        candidates.reserve(customCandidateMap.size() + pinyinCandidates.size());
        // Reserve the space for custom candidate and start to lay them out.
        candidates.resize(customCandidateMap.size());

        for (size_t idx = 0; idx < pinyinCandidates.size(); ++idx) {
            const auto &candidate = pinyinCandidates[idx];
            const size_t candSelectLength = context.candidateSelectLength(idx);
            auto candidateString = candidate.toString();
            auto iter = customCandidateMap.find(candidateString);
            CandidateOrder order{candidates.size() - customCandidateMap.size(),
                                 customCandidateMap.size()};
            if (iter != customCandidateMap.end()) {
                // Keep the best matching native candidate. Replacing it again
                // would leave a dangling pointer in candidateSet.
                if (iter->second->selectLength() != candSelectLength ||
                    dynamic_cast<PinyinCandidateWord *>(iter->second.get())) {
                    continue;
                }
                order = iter->second->sortOrder();
            }
            auto pinyinCandidate = std::make_unique<PinyinCandidateWord>(
                this, inputContext, Text(std::move(candidateString)),
                candSelectLength, idx, order);
            candidateSet[pinyinCandidate->text().toString()].push_back(
                pinyinCandidate.get());
            if (iter != customCandidateMap.end()) {
                if (dynamic_cast<CustomPhraseCandidateWord *>(
                        iter->second.get())) {
                    pinyinCandidate->setCustomPhrase();
                }
                iter->second = std::move(pinyinCandidate);
            } else {
                candidates.push_back(std::move(pinyinCandidate));
            }
        }
        for (const auto &[_, candidates] : candidateSet) {
            for (auto *candidate : candidates | std::views::drop(1)) {
                candidate->setPinyinInComment();
            }
        }
        // Put the custom candidate in the first half.
        size_t middle = 0;
        for (auto &[_, candidate] : customCandidateMap) {
            candidates[middle++] = std::move(candidate);
        }
        // Sort the custom candidate half.
        std::sort(candidates.begin(),
                  std::ranges::next(candidates.begin(), middle),
                  candidateCompare);

        // Normalize the order
        // E.g. we have sort order 1, 1, 3, 6.
        // Since we would try to fit custom candidate as close as possible to
        // the position, In the final result would be like (x is pinyin
        // candidate)
        //
        // {x0, 1, 1, 3, x1, x2, 6, x3, x4, x5, ...}
        //
        // To achieve this, we'd re-number the order to be like
        //
        // {x0, 1, 1, 1, x1, x2, 3, x3, x4, x5, ...}
        //
        // the new number is number of "x" before it.
        std::optional<size_t> currentSegement = std::nullopt;
        for (size_t i = 0; i < middle; ++i) {
            const CandidateOrder current = candidates[i]->sortOrder();
            if (!currentSegement || current.first > *currentSegement + i) {
                currentSegement = current.first - i;
            }
            candidates[i]->setSortOrder({*currentSegement, i});
        }

        std::ranges::inplace_merge(
            candidates, std::ranges::next(candidates.begin(), middle),
            candidateCompare);

        // Apply the candidate to candidate generation.
        for (auto &candidatePtr : candidates) {
            // Candidate pointer shall still valid here.
            auto *candidate = candidatePtr.get();
            auto candidateString = candidate->text().toString();

            std::vector<std::string> luaExtraCandidates;
#ifdef FCITX_HAS_LUA
            // Only trigger lua for top N candidates to avoid too much overhead.
            if (candidate->order() <
                    std::max<size_t>(*config_.nbest, *config_.pageSize) &&
                imeapi()) {
                luaExtraCandidates =
                    luaCandidateTrigger(inputContext, candidateString);
            }
#endif

            // use candidateString before it is moved.
            const std::vector<std::string> *symbols = nullptr;
            if (*config_.symbolsEnabled) {
                symbols = symbols_.lookup(candidateString);
            }

            candidateList->append(std::move(candidatePtr));
            for (auto &extraCandidate : luaExtraCandidates) {
                candidateList->append<LuaCandidateWord>(
                    this, candidate->selectLength(), std::move(extraCandidate));
            }

            if (symbols) {
                std::string encodedPinyin;
                int pinyinCandidateIndex = -1;
                if (candidate->isPinyinCandidate()) {
                    auto *pinyinCandidate =
                        static_cast<PinyinCandidateWord *>(candidate);
                    pinyinCandidateIndex = pinyinCandidate->candidateIndex();
                    encodedPinyin = getEncodedPinyin(
                        pinyinCandidates[pinyinCandidateIndex]);
                }
                for (const auto &symbol : *symbols) {
                    const bool isFull =
                        candidate->selectLength() == pyBeforeCursor.size();
                    candidateList->append<SymbolCandidateWord>(
                        this, symbol, encodedPinyin, candidate->selectLength(),
                        isFull, pinyinCandidateIndex);
                }
            }
        }

        candidateList->setSelectionKey(selectionKeys_);
        if (!candidateList->empty()) {
            candidateList->setGlobalCursorIndex(0);
        }
        candidateList->setActionableImpl(
            std::make_unique<PinyinActionableCandidateList>(this,
                                                            inputContext));
        candidateList->setTabbedImpl(
            std::make_unique<PinyinTabbedCandidateList>(this, inputContext,
                                                        candidateList.get()));
        inputPanel.setCandidateList(std::move(candidateList));
    } while (0);
    inputContext->updatePreedit();
    inputContext->updateUserInterface(UserInterfaceComponent::InputPanel);
}

bool PinyinEngine::shouldLearn(const InputContext *inputContext) const {
    return *config_.learning && !inputContext->capabilityFlags().testAny(
                                    CapabilityFlag::PasswordOrSensitive);
}

std::string PinyinEngine::evaluateCustomPhrase(InputContext *inputContext,
                                               std::string_view key) {
    FCITX_UNUSED(inputContext);
    auto result = CustomPhrase::builtinEvaluator(key);
    if (!result.empty()) {
        return result;
    }

#ifdef FCITX_HAS_LUA
    if (key.starts_with("lua:")) {
        RawConfig config;
        auto ret = imeapi()->call<ILuaAddon::invokeLuaFunction>(
            inputContext, std::string(key.substr(4)), config);
        if (!ret.value().empty()) {
            return ret.value();
        }
    }
#endif
    return "";
}

PinyinEngine::PinyinEngine(Instance *instance)
    : instance_(instance),
      factory_([this](InputContext &) { return new PinyinState(this); }),
      worker_(instance->eventDispatcher()) {
    ime_ = std::make_unique<libime::PinyinIME>(
        std::make_unique<libime::PinyinDictionary>(),
        std::make_unique<libime::UserLanguageModel>(
            libime::DefaultLanguageModelResolver::instance()
                .languageModelFileForLanguage("zh_CN")));

    const auto &standardPath = StandardPaths::global();
    auto systemDictFile =
        standardPath.open(StandardPathsType::Data, "libime/sc.dict");
    if (systemDictFile.isValid()) {
        IFDStreamBuf buffer(systemDictFile.fd());
        std::istream in(&buffer);
        ime_->dict()->load(libime::PinyinDictionary::SystemDict, in,
                           libime::PinyinDictFormat::Binary);
    } else {
        ime_->dict()->load(libime::PinyinDictionary::SystemDict,
                           LIBIME_INSTALL_PKGDATADIR "/sc.dict",
                           libime::PinyinDictFormat::Binary);
    }
    prediction_.setUserLanguageModel(ime_->model());
    prediction_.setPinyinDictionary(ime_->dict());
    prediction_.setPersonalProfile(&ime_->personalProfile());

    do {
        auto file = standardPath.open(StandardPathsType::PkgData,
                                      "pinyin/user.dict",
                                      StandardPathsMode::User);

        if (!file.isValid()) {
            break;
        }

        try {
            IFDStreamBuf buffer(file.fd());
            std::istream in(&buffer);
            ime_->dict()->load(libime::PinyinDictionary::UserDict, in,
                               libime::PinyinDictFormat::Binary);
        } catch (const std::exception &e) {
            PINYIN_ERROR() << "Failed to load pinyin dict: " << e.what();
        }
    } while (0);
    do {
        auto file =
            standardPath.open(StandardPathsType::PkgData, "pinyin/user.history",
                              StandardPathsMode::User);
        if (!file.isValid()) {
            break;
        }

        try {
            IFDStreamBuf buffer(file.fd());
            std::istream in(&buffer);
            ime_->model()->load(in);
        } catch (const std::exception &e) {
            PINYIN_ERROR() << "Failed to load pinyin history: " << e.what();
        }
    } while (0);
    do {
        auto file = standardPath.open(StandardPathsType::PkgData,
                                      "pinyin/user.personal",
                                      StandardPathsMode::User);
        if (!file.isValid()) {
            break;
        }
        try {
            IFDStreamBuf buffer(file.fd());
            std::istream in(&buffer);
            ime_->loadPersonalProfile(in);
        } catch (const std::exception &e) {
            PINYIN_ERROR() << "Failed to load pinyin personal profile: "
                           << e.what();
        }
    } while (0);
    // Living v2: start async background load of 5.8 MiB MIO2 INT8 model
    // (non-blocking; gracefully falls back until ready) and restore user state.
    {
        auto livingModelPath =
            standardPath.locate(StandardPathsType::Data, "libime/mio_living.bin");
        if (livingModelPath.empty()) {
            livingModelPath = standardPath.locate(
                StandardPathsType::Data,
                LIBIME_INSTALL_PKGDATADIR "/mio_living.bin");
        }
        if (!livingModelPath.empty()) {
            ime_->personalProfile().living().loadModelAsync(livingModelPath);
        }
        auto livingUserFile = standardPath.open(StandardPathsType::PkgData,
                                                "pinyin/user.living",
                                                StandardPathsMode::User);
        if (livingUserFile.isValid()) {
            try {
                IFDStreamBuf buffer(livingUserFile.fd());
                std::istream in(&buffer);
                ime_->personalProfile().living().loadUserState(in);
            } catch (const std::exception &e) {
                PINYIN_ERROR() << "Failed to load pinyin living state: "
                               << e.what();
            }
        }
    }

    ime_->setScoreFilter(1);
    loadBuiltInDict();
    reloadConfig();
    loadExtraDict();
    loadCustomPhrase();
    instance_->inputContextManager().registerProperty("pinyinState", &factory_);
    KeySym syms[] = {
        FcitxKey_1, FcitxKey_2, FcitxKey_3, FcitxKey_4, FcitxKey_5,
        FcitxKey_6, FcitxKey_7, FcitxKey_8, FcitxKey_9, FcitxKey_0,
    };

    KeyStates states;
    for (auto sym : syms) {
        selectionKeys_.emplace_back(sym, states);
    }

    KeySym numpadsyms[] = {
        FcitxKey_KP_1, FcitxKey_KP_2, FcitxKey_KP_3, FcitxKey_KP_4,
        FcitxKey_KP_5, FcitxKey_KP_6, FcitxKey_KP_7, FcitxKey_KP_8,
        FcitxKey_KP_9, FcitxKey_KP_0,
    };

    KeyStates numpadStates;
    for (auto sym : numpadsyms) {
        numpadSelectionKeys_.emplace_back(sym, numpadStates);
    }

    predictionAction_.setShortText(*config_.predictionEnabled
                                       ? _("Prediction Enabled")
                                       : _("Prediction Disabled"));
    predictionAction_.setLongText(_("Show prediction words"));
    predictionAction_.setIcon(*config_.predictionEnabled
                                  ? "fcitx-remind-active"
                                  : "fcitx-remind-inactive");
    predictionAction_.connect<SimpleAction::Activated>(
        [this](InputContext *ic) {
            config_.predictionEnabled.setValue(!(*config_.predictionEnabled));
            predictionAction_.setShortText(*config_.predictionEnabled
                                               ? _("Prediction Enabled")
                                               : _("Prediction Disabled"));
            predictionAction_.setIcon(*config_.predictionEnabled
                                          ? "fcitx-remind-active"
                                          : "fcitx-remind-inactive");
            predictionAction_.update(ic);
        });
    instance_->userInterfaceManager().registerAction("pinyin-prediction",
                                                     &predictionAction_);
    event_ = instance_->watchEvent(
        EventType::InputContextKeyEvent, EventWatcherPhase::PreInputMethod,
        [this](Event &event) {
            auto &keyEvent = static_cast<KeyEvent &>(event);
            auto *inputContext = keyEvent.inputContext();
            const auto *entry = instance_->inputMethodEntry(inputContext);
            if (!entry || entry->addon() != "pinyin") {
                return;
            }
            handle2nd3rdSelection(keyEvent);
        });
    surroundingEvent_ = instance_->watchEvent(
        EventType::InputContextSurroundingTextUpdated,
        EventWatcherPhase::Default, [this](Event &event) {
            auto &icEvent = static_cast<InputContextEvent &>(event);
            auto *inputContext = icEvent.inputContext();
            if (!inputContext || instance_->inputMethodEngine(inputContext) != this) {
                return;
            }
            auto *state = inputContext->propertyFor(&factory_);
            if (state->context_.empty()) {
                // Invalidate post-commit backspace window if cursor moved away
                // from the freshly committed text after the commit settles.
                if (state->awaitingPostCommitBackspace_ &&
                    (state->lastCommitRecord_.valid ||
                     !state->selectedPrediction_.word.empty())) {
                    const uint64_t nowMs = static_cast<uint64_t>(
                        std::chrono::duration_cast<std::chrono::milliseconds>(
                            std::chrono::steady_clock::now().time_since_epoch())
                            .count());
                    if (nowMs > state->lastCommitEpochMs_ + 250ULL) {
                        const auto &surr = inputContext->surroundingText();
                        const std::string &committed =
                            state->lastCommitRecord_.valid
                                ? state->lastCommitRecord_.committedWord
                                : state->selectedPrediction_.word;
                        const std::string beforeCursor =
                            committed.empty()
                                ? std::string{}
                                : surroundingBeforeCursor(inputContext,
                                                          committed.size() + 16);
                        if (!surr.isValid() || surr.cursor() != surr.anchor() ||
                            committed.empty() ||
                            !beforeCursor.ends_with(committed)) {
                            state->awaitingPostCommitBackspace_ = false;
                        }
                    }
                }
                rebuildContextWordsFromSurrounding(inputContext, state);
            }
        });

    pyConfig_.shuangpinProfile.annotation().setHidden(true);
    pyConfig_.showShuangpinMode.annotation().setHidden(true);
    pyConfig_.fuzzyConfig->partialSp.annotation().setHidden(true);

    deferredPreload_ = instance_->eventLoop().addDeferEvent([this](
                                                                EventSource *) {
        bool hasCloudPinyin = cloudpinyin() != nullptr;
        for (auto *configPtr : {&config_, &pyConfig_}) {
            configPtr->cloudPinyinEnabled.annotation().setHidden(
                !hasCloudPinyin);
            configPtr->cloudPinyinIndex.annotation().setHidden(!hasCloudPinyin);
            configPtr->cloudPinyinAnimation.annotation().setHidden(
                !hasCloudPinyin);
            configPtr->keepCloudPinyinPlaceHolder.annotation().setHidden(
                !hasCloudPinyin);
            configPtr->cloudpinyin.setHidden(!hasCloudPinyin);
        }
        deferredPreload_.reset();
        return true;
    });
}

PinyinEngine::~PinyinEngine() {}

void PinyinEngine::loadSymbols(const UnixFD &file) {
    if (!file.isValid()) {
        return;
    }
    IFDStreamBuf buffer(file.fd());
    std::istream in(&buffer);
    try {
        PINYIN_DEBUG() << "Loading symbol dict.";
        symbols_.load(in);
    } catch (const std::exception &e) {
        PINYIN_ERROR() << "Failed to load symbol dict: " << e.what();
    }
}

void PinyinEngine::loadDict(const std::string &fullPath,
                            std::list<std::unique_ptr<TaskToken>> &taskTokens) {
    if (fullPath.empty()) {
        return;
    }
    ime_->dict()->addEmptyDict();
    PINYIN_DEBUG() << "Loading pinyin dict " << fullPath;
    std::packaged_task<libime::PinyinDictionary::TrieType()> task([fullPath]() {
        std::ifstream in(fullPath, std::ios::in | std::ios::binary);
        auto trie = libime::PinyinDictionary::load(
            in, libime::PinyinDictFormat::Binary);
        return trie;
    });
    taskTokens.push_back(worker_.addTask(
        std::move(task),
        [this, index = ime_->dict()->dictSize() - 1, fullPath](
            std::shared_future<libime::PinyinDictionary::TrieType> &future) {
            try {
                PINYIN_DEBUG()
                    << "Load pinyin dict " << fullPath << " finished.";
                ime_->dict()->setTrie(index, future.get());
            } catch (const std::exception &e) {
                PINYIN_ERROR() << "Failed to load pinyin dict " << fullPath
                               << ": " << e.what();
            }
        }));
}

void PinyinEngine::loadBuiltInDict() {
    const auto &standardPath = StandardPaths::global();
    {
        auto file =
            standardPath.open(StandardPathsType::PkgData, "pinyin/symbols");
        loadSymbols(file);
    }
    {
        auto file = standardPath.locate(StandardPathsType::PkgData,
                                        "pinyin/chaizi.dict");
        loadDict(file, persistentTask_);
    }
    {
        auto file =
            standardPath.locate(StandardPathsType::Data, "libime/extb.dict");
        // Try again with absolute libime path.
        if (file.empty()) {
            file = standardPath.locate(StandardPathsType::Data,
                                       LIBIME_INSTALL_PKGDATADIR "/extb.dict");
        }
        loadDict(file, persistentTask_);
    }
    if (ime_->dict()->dictSize() !=
        libime::TrieDictionary::UserDict + 1 + NumBuiltInDict) {
        throw std::runtime_error("Failed to load built-in dictionary");
    }
}

void PinyinEngine::loadExtraDict() {
    const auto &standardPath = StandardPaths::global();
    auto files =
        standardPath.locate(StandardPathsType::PkgData, "pinyin/dictionaries",
                            pathfilter::extension(".dict"));
    std::unordered_set<std::filesystem::path> disableFilesSet;
    for (const auto &item :
         standardPath.locate(StandardPathsType::PkgData, "pinyin/dictionaries",
                             pathfilter::extension(".disable")) |
             std::views::transform(
                 [](const auto &item) { return item.first.stem(); })) {
        disableFilesSet.insert(item);
    }
    FCITX_ASSERT(ime_->dict()->dictSize() >=
                 libime::TrieDictionary::UserDict + NumBuiltInDict + 1)
        << "Dict size: " << ime_->dict()->dictSize();
    tasks_.clear();
    ime_->dict()->removeFrom(libime::TrieDictionary::UserDict + NumBuiltInDict +
                             1);
    for (auto &file : files) {
        if (disableFilesSet.contains(file.first)) {
            PINYIN_DEBUG() << "Dictionary: " << file.first << " is disabled.";
            continue;
        }
        PINYIN_DEBUG() << "Loading extra dictionary: " << file.first;
        loadDict(file.second, tasks_);
    }
}

void PinyinEngine::loadCustomPhrase() {
    const auto &standardPath = StandardPaths::global();
    auto file =
        standardPath.open(StandardPathsType::PkgData, "pinyin/customphrase");
    if (!file.isValid()) {
        customPhrase_.clear();
        return;
    }

    try {
        IFDStreamBuf buffer(file.fd());
        std::istream in(&buffer);
        customPhrase_.load(in, true);
    } catch (const std::exception &e) {
        PINYIN_ERROR() << e.what();
    }
}

void PinyinEngine::populateConfig() {
    if (*config_.firstRun) {
        config_.firstRun.setValue(false);
        safeSaveAsIni(config_, "conf/pinyin.conf");
        deferEvent_ = instance_->eventLoop().addDeferEvent([this](
                                                               EventSource *) {
            if (cloudpinyin() && !*config_.cloudPinyinEnabled &&
                notifications()) {
                const auto &key =
                    cloudpinyin()->call<ICloudPinyin::toggleKey>();

                std::string msg;
                if (key.empty()) {
                    msg = _("Do you want to enable cloudpinyin now for better "
                            "prediction? You can always toggle it later in "
                            "configuration.");
                } else {
                    msg = _(
                        "Do you want to enable cloudpinyin now for better "
                        "prediction? You can always toggle it later in "
                        "configuration or by pressing {}.",
                        Key::keyListToString(key, KeyStringFormat::Localized));
                }
                std::vector<std::string> actions = {"yes", _("Yes"), "no",
                                                    _("No")};

                notifications()->call<INotifications::sendNotification>(
                    _("Pinyin"), 0, "fcitx-pinyin", _("Enable Cloudpinyin"),
                    msg, actions, -1,
                    [this](const std::string &action) {
                        if (action == "yes") {
                            for (auto *configPtr : {&config_, &pyConfig_}) {
                                configPtr->cloudPinyinEnabled.setValue(true);
                            }
                            save();
                        }
                    },
                    nullptr);
            }
            deferEvent_.reset();
            return true;
        });
    }
    ime_->setNBest(*config_.nbest);
    ime_->setWordCandidateLimit(*config_.wordCandidateLimit);
    ime_->setPartialLongWordLimit(*config_.longWordLimit);
    ime_->setPreeditMode(*config_.showActualPinyinInPreedit
                             ? libime::PinyinPreeditMode::Pinyin
                             : libime::PinyinPreeditMode::RawText);
    const bool masterLearn = *config_.learning;
    ime_->setAdaptiveCorrectionLearning(masterLearn &&
                                        *config_.adaptiveCorrectionLearning);
    ime_->setAdaptiveCandidateLearning(masterLearn &&
                                       *config_.adaptiveCandidateLearning);
    ime_->setAdaptiveBackspaceLearning(masterLearn &&
                                       *config_.adaptiveBackspaceLearning);

    // Setup fuzzy flags.
    libime::PinyinFuzzyFlags flags;
    const auto &fuzzyConfig = *config_.fuzzyConfig;
#define SET_FUZZY_FLAG(VAR, ENUM)                                              \
    if (*fuzzyConfig.VAR) {                                                    \
        flags |= libime::PinyinFuzzyFlag::ENUM;                                \
    }
    SET_FUZZY_FLAG(ue, VE_UE)
    SET_FUZZY_FLAG(commonTypo, CommonTypo)
    SET_FUZZY_FLAG(commonTypo, AdvancedTypo)
    SET_FUZZY_FLAG(lowerCaseMatchLetter, Letter)
    SET_FUZZY_FLAG(inner, Inner)
    SET_FUZZY_FLAG(innerShort, InnerShort)
    SET_FUZZY_FLAG(partialFinal, PartialFinal)
    SET_FUZZY_FLAG(partialSp, PartialSp)
    SET_FUZZY_FLAG(v, V_U)
    SET_FUZZY_FLAG(an, AN_ANG)
    SET_FUZZY_FLAG(en, EN_ENG)
    SET_FUZZY_FLAG(ian, IAN_IANG)
    SET_FUZZY_FLAG(in, IN_ING)
    SET_FUZZY_FLAG(ou, U_OU)
    SET_FUZZY_FLAG(uan, UAN_UANG)
    SET_FUZZY_FLAG(c, C_CH)
    SET_FUZZY_FLAG(f, F_H)
    SET_FUZZY_FLAG(l, L_N)
    SET_FUZZY_FLAG(r, L_R)
    SET_FUZZY_FLAG(s, S_SH)
    SET_FUZZY_FLAG(z, Z_ZH)

    {
        std::shared_ptr<libime::PinyinCorrectionProfile> correctionProfile;
        switch (*fuzzyConfig.correction) {
        case CorrectionLayout::None:
            break;
        case CorrectionLayout::Qwerty:
            correctionProfile =
                std::make_shared<libime::PinyinCorrectionProfile>(
                    libime::BuiltinPinyinCorrectionProfile::Qwerty);
            break;
        case CorrectionLayout::SmartQwerty:
            correctionProfile =
                std::make_shared<libime::PinyinCorrectionProfile>(
                    libime::BuiltinPinyinCorrectionProfile::SmartQwerty);
            break;
        }
        ime_->setCorrectionProfile(std::move(correctionProfile));
    }

    if (ime_->correctionProfile()) {
        flags |= libime::PinyinFuzzyFlag::Correction;
        // Smart profile uses tiered flags; enable them together.
        if (*fuzzyConfig.correction == CorrectionLayout::SmartQwerty) {
            flags |= libime::PinyinFuzzyFlags{
                libime::PinyinFuzzyFlag::SmartCorrection,
                libime::PinyinFuzzyFlag::SmartCorrectionFar,
                libime::PinyinFuzzyFlag::SmartCorrectionAmbiguous,
                libime::PinyinFuzzyFlag::SmartCorrectionSwap,
                libime::PinyinFuzzyFlag::SmartCorrectionInsert,
                libime::PinyinFuzzyFlag::SmartCorrectionOmit,
                libime::PinyinFuzzyFlag::SmartCorrectionOmitInitialAmbiguous};
        }
    }
    ime_->setFuzzyFlags(flags);
    ime_->model()->setHistoryWeight(
        *fuzzyConfig.correction == CorrectionLayout::SmartQwerty ? 0.36F
                                                                 : 0.2F);

    if (*config_.shuangpinProfile == ShuangpinProfileEnum::Custom) {
        auto file = StandardPaths::global().open(StandardPathsType::PkgConfig,
                                                 "pinyin/sp.dat");
        if (file.isValid()) {
            try {
                IFDStreamBuf buffer(file.fd());
                std::istream in(&buffer);
                ime_->setShuangpinProfile(
                    std::make_shared<libime::ShuangpinProfile>(
                        in, ime_->correctionProfile().get()));
            } catch (const std::exception &e) {
                PINYIN_ERROR() << e.what();
            }
        } else {
            PINYIN_ERROR() << "Failed to open shuangpin profile.";
        }
    } else {
        libime::ShuangpinBuiltinProfile profile;
#define TRANS_SP_PROFILE(PROFILE)                                              \
    case ShuangpinProfileEnum::PROFILE:                                        \
        profile = libime::ShuangpinBuiltinProfile::PROFILE;                    \
        break;
        switch (*config_.shuangpinProfile) {
            TRANS_SP_PROFILE(Ziranma)
            TRANS_SP_PROFILE(MS)
            TRANS_SP_PROFILE(Ziguang)
            TRANS_SP_PROFILE(ABC)
            TRANS_SP_PROFILE(Zhongwenzhixing)
            TRANS_SP_PROFILE(PinyinJiajia)
            TRANS_SP_PROFILE(Xiaohe)
            TRANS_SP_PROFILE(GB)
        default:
            profile = libime::ShuangpinBuiltinProfile::Ziranma;
            break;
        }
        ime_->setShuangpinProfile(std::make_shared<libime::ShuangpinProfile>(
            profile, ime_->correctionProfile().get()));
    }

    // Always set a profile to avoid crash.
    if (!ime_->shuangpinProfile()) {
        ime_->setShuangpinProfile(std::make_shared<libime::ShuangpinProfile>(
            libime::ShuangpinBuiltinProfile::Ziranma,
            ime_->correctionProfile().get()));
    }

    auto regexRequiresNonAsciiAlpha = [](std::string_view pat) -> bool {
        if (pat == ".(/|@)$" || pat == "^(www|bbs|forum|mail)\\." ||
            pat == "^(http|https|ftp|telnet|mailto):") {
            return true;
        }
        int parenDepth = 0;
        bool inClass = false;
        bool hasTopLevelAlt = false;
        bool hasMandatoryNonAlpha = false;
        for (size_t i = 0; i < pat.size(); ++i) {
            const unsigned char c = static_cast<unsigned char>(pat[i]);
            if (inClass) {
                if (c == '\\' && i + 1 < pat.size()) {
                    ++i;
                } else if (c == ']') {
                    inClass = false;
                }
                continue;
            }
            if (c == '[') {
                inClass = true;
                continue;
            }
            if (c == '(') {
                ++parenDepth;
                continue;
            }
            if (c == ')') {
                if (parenDepth > 0) {
                    --parenDepth;
                }
                continue;
            }
            if (c == '|' && parenDepth == 0) {
                hasTopLevelAlt = true;
                continue;
            }
            if (parenDepth != 0) {
                if (c == '\\' && i + 1 < pat.size()) {
                    ++i;
                }
                continue;
            }
            bool isLiteralNonAlpha = false;
            size_t tokenEnd = i;
            if (c == '\\' && i + 1 < pat.size()) {
                const unsigned char next =
                    static_cast<unsigned char>(pat[i + 1]);
                tokenEnd = i + 1;
                // Escaped punctuation/symbol like \., \/, \:, \@, \-
                if (!(next >= 'a' && next <= 'z') &&
                    !(next >= 'A' && next <= 'Z') &&
                    !(next >= '0' && next <= '9')) {
                    isLiteralNonAlpha = true;
                }
                i = tokenEnd;
            } else if (c != '.' && c != '^' && c != '$' && c != '?' &&
                       c != '*' && c != '+' && c != '{' && c != '}' &&
                       !(c >= 'a' && c <= 'z') && !(c >= 'A' && c <= 'Z')) {
                isLiteralNonAlpha = true;
            }
            if (isLiteralNonAlpha) {
                const char after =
                    (tokenEnd + 1 < pat.size()) ? pat[tokenEnd + 1] : '\0';
                if (after != '?' && after != '*' && after != '{') {
                    hasMandatoryNonAlpha = true;
                }
            }
        }
        return !hasTopLevelAlt && hasMandatoryNonAlpha;
    };

    quickphraseTriggerRegex_.clear();
    quickphraseTriggerNeedsNonAlpha_ = true;
    for (const std::string &regStr : *config_.quickphraseTriggerRegex) {
        if (regStr.empty()) {
            continue;
        }
        try {
            std::regex reg{regStr};
            quickphraseTriggerRegex_.push_back(std::move(reg));
            if (!regexRequiresNonAsciiAlpha(regStr)) {
                quickphraseTriggerNeedsNonAlpha_ = false;
            }
        } catch (const std::exception &e) {
            PINYIN_DEBUG() << "Invalid regular expression: \"" << regStr
                           << "\", " << e.what();
        }
    }
    PINYIN_DEBUG() << "Quick Phrase Trigger Regex size: "
                   << quickphraseTriggerRegex_.size();

    ime_->dict()->setFlags(libime::TrieDictionary::UserDict + 1,
                           *config_.chaiziEnabled
                               ? libime::PinyinDictFlag::FullMatch
                               : libime::PinyinDictFlag::Disabled);
    ime_->dict()->setFlags(libime::TrieDictionary::UserDict + 2,
                           *config_.extBEnabled
                               ? libime::PinyinDictFlag::NoFlag
                               : libime::PinyinDictFlag::Disabled);

    pyConfig_ = config_;
}

void PinyinEngine::reloadConfig() {
    PINYIN_DEBUG() << "Reload pinyin config.";
    readAsIni(config_, "conf/pinyin.conf");
    populateConfig();
}
namespace {
bool isCjkHanziCodePoint(uint32_t cp) {
    return (cp >= 0x4E00 && cp <= 0x9FFF) ||
           (cp >= 0x3400 && cp <= 0x4DBF) ||
           (cp >= 0xF900 && cp <= 0xFAFF) ||
           (cp >= 0x20000 && cp <= 0x2FA1F);
}
} // namespace

void PinyinEngine::setNextTapHint(const libime::PinyinTapHint &hint) {
    pendingTapHint_ = hint;
}

void PinyinEngine::setActiveAppPackage(const std::string &pkgName) {
    if (!ime_) {
        return;
    }
    auto &personal = ime_->personalProfile();
    if (personal.activeApp() != pkgName) lastCommittedOpenerEcho_.clear();
    personal.setActiveApp(pkgName);
}

void PinyinEngine::setInputRole(int role) {
    if (!ime_) {
        return;
    }
    if (role < 0 || role >= static_cast<int>(libime::InputRole::Count)) {
        role = 0;
    }
    auto &personal = ime_->personalProfile();
    if (personal.activeInputRole() != static_cast<libime::InputRole>(role))
        lastCommittedOpenerEcho_.clear();
    personal.setActiveInputRole(static_cast<libime::InputRole>(role));
    auto *ic = instance_->inputContextManager().lastFocusedInputContext();
    if (!ic) {
        ic = instance_->inputContextManager().mostRecentInputContext();
    }
    if (*config_.learning && ime_->adaptiveCandidateLearning() &&
        ic && shouldLearn(ic)) {
        personal.userTwin().onContextPulse(personal.twinContext(), {}, false);
    }
}

void PinyinEngine::setTouchPosture(int posture) {
    if (!ime_) {
        return;
    }
    if (posture < 0 ||
        posture >= static_cast<int>(libime::TouchPosture::Count)) {
        posture = 0;
    }
    ime_->personalProfile().setTouchPosture(
        static_cast<libime::TouchPosture>(posture));
}

namespace {

float staticCandidateSelfInfo(const libime::LanguageModel *lm,
                              const libime::SentenceResult *sent,
                              std::string_view text) {
    if (!lm || text.empty()) {
        return 0.0F;
    }
    libime::State dummy;
    const auto wholeIdx = lm->index(text);
    if (wholeIdx != lm->unknown()) {
        libime::WordNode node(text, wholeIdx);
        const float s = lm->LanguageModel::score(
            lm->LanguageModel::nullState(), node, dummy);
        return std::max(0.0F, -s);
    }
    if (sent && !sent->sentence().empty()) {
        float sum = 0.0F;
        float peak = 0.0F;
        int count = 0;
        for (const auto *n : sent->sentence()) {
            if (!n || n->word().empty()) {
                continue;
            }
            const auto idx = lm->index(n->word());
            libime::WordNode wn(n->word(), idx);
            const float s = lm->LanguageModel::score(
                lm->LanguageModel::nullState(), wn, dummy);
            const float info = std::max(0.0F, -s);
            sum += info;
            peak = std::max(peak, info);
            ++count;
        }
        if (count > 0) {
            return 0.65F * peak + 0.35F * (sum / static_cast<float>(count));
        }
    }
    libime::WordNode oovNode(text, wholeIdx);
    const float s = lm->LanguageModel::score(
        lm->LanguageModel::nullState(), oovNode, dummy);
    return std::max(0.0F, -s);
}

int packUnigramSelfInfo(float negLog10) {
    constexpr int kFlagHasUnigramInfo = 1 << 13;
    constexpr int kUnigramInfoShift = 16;
    constexpr int kUnigramInfoMask = 0xFF;
    const int q = std::clamp(
        static_cast<int>(std::lround(negLog10 * 20.0F)), 0, kUnigramInfoMask);
    return kFlagHasUnigramInfo | (q << kUnigramInfoShift);
}

} // namespace

void PinyinEngine::primeEphemeralEntities(const std::vector<std::string> &words,
                                          float boost, int ttlSec) {
    if (!ime_ || words.empty() || !*config_.learning ||
        !ime_->adaptiveCandidateLearning()) {
        return;
    }
    auto *ic = instance_->inputContextManager().lastFocusedInputContext();
    if (!ic) {
        ic = instance_->inputContextManager().mostRecentInputContext();
    }
    if (!ic || !shouldLearn(ic)) {
        return;
    }
    auto &personal = ime_->personalProfile();
    const auto *staticLm = ime_->model();
    const uint64_t ttl = ttlSec > 0 ? static_cast<uint64_t>(ttlSec) : 240ULL;
    auto *helper = pinyinhelper();
    for (const auto &w : words) {
        if (w.empty()) {
            continue;
        }
        std::string resolvedPy;
        bool allHanzi = false;
        if (helper && utf8::validate(w)) {
            const size_t cpLen = utf8::length(w);
            if (cpLen >= 2 && cpLen <= 6) {
                allHanzi = true;
                std::vector<std::string> syls;
                syls.reserve(cpLen);
                for (uint32_t cp : utf8::MakeUTF8CharRange(w)) {
                    if (!isCjkHanziCodePoint(cp)) {
                        allHanzi = false;
                        break;
                    }
                    auto readings = helper->call<IPinyinHelper::lookup>(cp);
                    if (readings.empty() || readings.front().empty()) {
                        allHanzi = false;
                        break;
                    }
                    std::string r = std::move(readings.front());
                    // Normalize UTF-8 "ü" (\xC3\xBC) to ASCII "v" for libime encoder.
                    for (size_t p = 0; (p = r.find("\xC3\xBC", p)) != std::string::npos;) {
                        r.replace(p, 2, "v");
                        p += 1;
                    }
                    syls.push_back(std::move(r));
                }
                if (allHanzi && syls.size() == cpLen) {
                    resolvedPy = stringutils::join(syls, "'");
                }
            }
        }
        // Skip ultra-common in-vocab Han words using static KenLM unigram
        // probability instead of a hardcoded stopword list.
        if (allHanzi && staticLm) {
            const auto wholeIdx = staticLm->index(w);
            if (wholeIdx != staticLm->unknown()) {
                const float selfInfo =
                    staticCandidateSelfInfo(staticLm, nullptr, w);
                if (selfInfo < 3.55F) {
                    continue;
                }
            }
        }
        if (!resolvedPy.empty()) {
            personal.primeEphemeralEntityWithPinyin(w, resolvedPy, boost, ttl);
        } else {
            personal.primeEphemeralEntity(w, boost, ttl);
        }
    }
}

void PinyinEngine::recordEditorReplacement(const std::string &before,
                                           const std::string &after,
                                           const std::string &pinyin) {
    if (!ime_ || !*config_.learning || !ime_->adaptiveCandidateLearning() ||
        before.empty() || after.empty() || before == after) {
        return;
    }
    auto *ic = instance_->inputContextManager().lastFocusedInputContext();
    if (!ic || instance_->inputMethodEngine(ic) != this || !shouldLearn(ic)) {
        return;
    }
    auto *state = ic->propertyFor(&factory_);
    // An already-undone backspace needs no second homophone penalty, but
    // the successful replacement still carries an explicit rewrite signal.
    auto &profile = ime_->personalProfile();
    const auto &options = profile.habits().options();
    if (options.enabled && options.livingModel &&
        profile.activeInputRole() != libime::InputRole::SearchQuery &&
        profile.living().observeRewrite(profile.livingContext(),
                                        state->lastLivingCommitId_, before, after)) {
        ++dirtyPersonalCommits_;
    }
    if (!state->lastUnlearnedWord_.empty() &&
        state->lastUnlearnedWord_ == before) {
        const uint64_t nowMs = static_cast<uint64_t>(
            std::chrono::duration_cast<std::chrono::milliseconds>(
                std::chrono::steady_clock::now().time_since_epoch())
                .count());
        const uint64_t prevMs = state->lastUnlearnedEpochMs_;
        state->lastUnlearnedWord_.clear();
        state->lastUnlearnedEpochMs_ = 0;
        if (prevMs > 0 && nowMs <= prevMs + 8000ULL) {
            // Already unlearned via handlePostCommitUnlearn / tryTapToRevert
            // and re-learned via context_.learn(); skip duplicate penalty/boost.
            return;
        }
    }
    std::string resolvedPy = pinyin;
    if (resolvedPy.empty()) {
        // Verify that `before` and `after` are true Hanzi homophones via
        // pinyinhelper before modifying C++ pinyin preferences. This stops
        // non-homophone rephrasing (e.g. 世界 -> 朋友) from poisoning prefs.
        auto *helper = pinyinhelper();
        if (helper && utf8::validate(before) && utf8::validate(after)) {
            std::vector<uint32_t> cpsA, cpsB;
            for (uint32_t cp : utf8::MakeUTF8CharRange(before)) {
                if (!isCjkHanziCodePoint(cp)) {
                    cpsA.clear();
                    break;
                }
                cpsA.push_back(cp);
            }
            for (uint32_t cp : utf8::MakeUTF8CharRange(after)) {
                if (!isCjkHanziCodePoint(cp)) {
                    cpsB.clear();
                    break;
                }
                cpsB.push_back(cp);
            }
            if (!cpsA.empty() && cpsA.size() == cpsB.size() &&
                cpsA.size() <= 8) {
                std::vector<std::string> sharedSyls;
                sharedSyls.reserve(cpsA.size());
                auto normPy = [](std::string r) {
                    for (size_t p = 0;
                         (p = r.find("\xC3\xBC", p)) != std::string::npos;) {
                        r.replace(p, 2, "v");
                        p += 1;
                    }
                    return r;
                };
                bool allMatch = true;
                for (size_t i = 0; i < cpsA.size(); ++i) {
                    auto ra = helper->call<IPinyinHelper::lookup>(cpsA[i]);
                    auto rb = helper->call<IPinyinHelper::lookup>(cpsB[i]);
                    std::string match;
                    for (const auto &a : ra) {
                        const auto na = normPy(a);
                        if (na.empty()) continue;
                        for (const auto &b : rb) {
                            if (na == normPy(b)) {
                                match = na;
                                break;
                            }
                        }
                        if (!match.empty()) break;
                    }
                    if (match.empty()) {
                        allMatch = false;
                        break;
                    }
                    sharedSyls.push_back(std::move(match));
                }
                if (allMatch && sharedSyls.size() == cpsA.size()) {
                    resolvedPy = stringutils::join(sharedSyls, "'");
                }
            }
        }
    }
    std::string prevWord;
    if (state->lastCommitRecord_.valid &&
        state->lastCommitRecord_.committedWord == after &&
        !state->lastCommitRecord_.prevContextWord.empty() &&
        state->lastCommitRecord_.prevContextWord != before &&
        state->lastCommitRecord_.prevContextWord != after) {
        prevWord = state->lastCommitRecord_.prevContextWord;
    } else {
        const auto ctxWords = state->context_.contextWords();
        for (auto it = ctxWords.rbegin(); it != ctxWords.rend(); ++it) {
            if (!it->empty() && *it != before && *it != after) {
                prevWord = *it;
                break;
            }
        }
    }
    ime_->personalProfile().recordEditorReplacement(before, after, resolvedPy,
                                                    prevWord);
    dirtyPersonalCommits_++;
}

std::vector<std::string> PinyinEngine::getZeroPrefixOpeners(int maxResults) {
    if (!ime_ || !*config_.learning || !ime_->adaptiveCandidateLearning() ||
        maxResults <= 0) {
        return {};
    }
    auto *ic = instance_->inputContextManager().lastFocusedInputContext();
    if (!ic) {
        ic = instance_->inputContextManager().mostRecentInputContext();
    }
    if (!ic || !shouldLearn(ic)) {
        return {};
    }
    auto &personal = ime_->personalProfile();
    if (!personal.habits().options().enabled) {
        return {};
    }
    const auto cap = static_cast<size_t>(std::min(maxResults, 10));
    auto suggestions = personal.habits().openers(
        personal.habitContext(), std::min<size_t>(cap * 2 + 2, 16));
    // Suppress immediate echo of the just-committed utterance so SmartOpeners
    // always proposes a fresh next-turn opener rather than repeating what was
    // just sent.
    if (!lastCommittedOpenerEcho_.empty()) {
        std::erase_if(suggestions, [&](const Habit::Suggestion &s) {
            return s.word == lastCommittedOpenerEcho_;
        });
    }
    // Re-rank zero-prefix openers with Mio-HBT 8-band circadian rhythm +
    // active Persona + active 24-dim semantic topic field!
    const auto twinCtx = personal.twinContext();
    const auto &twin = personal.userTwin();
    if (twin.enabled() && suggestions.size() > 1) {
        for (auto &s : suggestions) {
            s.score += twin.scoreOpenerTimeBand(s.word, twinCtx.timeBand) +
                       twin.scoreTopicWord(s.word) * 0.35F;
        }
        std::sort(suggestions.begin(), suggestions.end(),
                  [](const auto &a, const auto &b) {
                      return a.score != b.score ? a.score > b.score
                                                : a.word < b.word;
                  });
    }
    std::vector<std::string> out;
    out.reserve(cap);
    for (auto &s : suggestions) {
        if (!s.word.empty() && out.size() < cap) {
            out.push_back(std::move(s.word));
        }
    }
    // Supplement with circadian & persona-aligned durable HPYP openers when
    // explicit Habit openers are sparse.
    if (twin.enabled() && out.size() < cap) {
        const auto fallback =
            twin.durableOpenerCandidates(twinCtx.timeBand, cap + 2);
        for (const auto &w : fallback) {
            if (out.size() >= cap) {
                break;
            }
            if (w.empty() || w == lastCommittedOpenerEcho_ ||
                std::ranges::find(out, w) != out.end()) {
                continue;
            }
            out.push_back(w);
        }
    }
    return out;
}

void PinyinEngine::acceptZeroPrefixOpener(const std::string &word) {
    if (!ime_ || !*config_.learning || !ime_->adaptiveCandidateLearning() ||
        word.empty()) {
        return;
    }
    auto *ic = instance_->inputContextManager().lastFocusedInputContext();
    if (!ic) {
        ic = instance_->inputContextManager().mostRecentInputContext();
    }
    if (!ic || !shouldLearn(ic)) {
        return;
    }
    auto &personal = ime_->personalProfile();
    if (!personal.habits().options().enabled) {
        return;
    }
    personal.beginCommitTick();
    const auto habitCtx = personal.habitContext();
    const uint64_t habitId = personal.habits().acceptOpener(habitCtx, word);
    personal.recordCommitStats(personal.resolvedActiveApp(), word, 0);
    lastCommittedOpenerEcho_ = word;
    {
        libime::PinyinUserTwin::CommitObservation oObs;
        oObs.ctx = personal.twinContext();
        oObs.word = word;
        oObs.displayedRank = 0;
        oObs.isPrediction = true;
        oObs.isLandscape =
            (personal.touchPosture() == libime::TouchPosture::Landscape);
        oObs.selfInfo = staticCandidateSelfInfo(ime_->model(), nullptr, word);
        personal.userTwin().observeCommit(oObs);
    }
    if (ic && instance_->inputMethodEngine(ic) == this) {
        auto *state = ic->propertyFor(&factory_);
        state->lastCommitRecord_ = {};
        state->lastHabitCommit_ = habitId;
        state->lastLivingCommitId_ = 0;
        state->livingClauseWords_.clear();
        state->livingClauseWords_.push_back(word);
        state->preCommitSuffix_.clear();
        state->selectedPrediction_ = {word, habitCtx};
        state->awaitingPostCommitBackspace_ = true;
        state->lastCommitEpochMs_ = static_cast<uint64_t>(
            std::chrono::duration_cast<std::chrono::milliseconds>(
                std::chrono::steady_clock::now().time_since_epoch())
                .count());
        if (*config_.predictionEnabled &&
            !ic->capabilityFlags().testAny(
                CapabilityFlag::PasswordOrSensitive)) {
            state->predictWords_ =
                std::vector<libime::HistoryBigram::WordWithCode>{{word, ""}};
            updatePredict(ic);
        }
    }
    dirtyPersonalCommits_++;
    if (dirtyPersonalCommits_ >= 20) {
        savePersonalIfDirty(120, 20);
    }
}

bool PinyinEngine::savePersonalIfDirty(int minIntervalSec, int minCommits) {
    if (!ime_ || dirtyPersonalCommits_ <= 0) {
        return false;
    }
    const uint64_t nowSec = static_cast<uint64_t>(
        std::chrono::duration_cast<std::chrono::seconds>(
            std::chrono::steady_clock::now().time_since_epoch())
            .count());
    const uint64_t interval =
        minIntervalSec > 0 ? static_cast<uint64_t>(minIntervalSec) : 60ULL;
    const int commitThreshold = minCommits > 0 ? minCommits : 15;
    if (dirtyPersonalCommits_ < commitThreshold &&
        lastPersonalSaveSec_ > 0 && nowSec < lastPersonalSaveSec_ + interval) {
        return false;
    }
    return saveLearningData();
}

void PinyinEngine::onPredictSelected(InputContext *ic,
                                     const std::string &word,
                                     bool isDictSuffix) {
    if (!ic || !ime_ || word.empty()) {
        return;
    }
    auto *state = ic->propertyFor(&factory_);
    state->lastCommitRecord_ = {};
    state->lastHabitCommit_ = 0;
    state->lastLivingCommitId_ = 0;
    state->preCommitSuffix_.clear();
    state->selectedPrediction_ = {};
    state->awaitingPostCommitBackspace_ = false;
    captureDisplayed(ic, state->predictionExposure_);
    int displayedRank = -1;
    std::string predTopWord;
    std::string predRunnerUpWord;
    int scannedLim = 0;
    if (const auto &list = ic->inputPanel().candidateList()) {
        if (const auto *bulk = list->toBulk()) {
            const int total = bulk->totalSize();
            const int lim = total < 0 ? 48 : std::min(total, 48);
            scannedLim = lim;
            for (int i = 0; i < lim; ++i) {
                try {
                    const std::string candText =
                        bulk->candidateFromAll(i).text().toString();
                    if (i == 0) {
                        predTopWord = candText;
                    } else if (i == 1) {
                        predRunnerUpWord = candText;
                    }
                    if (displayedRank < 0 && candText == word) {
                        displayedRank = i;
                        if (i >= 1) {
                            break;
                        }
                    }
                } catch (const std::invalid_argument &) {
                    scannedLim = i;
                    break;
                }
            }
        }
    }
    if (displayedRank < 0) {
        displayedRank = scannedLim;
    }
    if (shouldLearn(ic) && ime_->adaptiveCandidateLearning()) {
        auto &personal = ime_->personalProfile();
        personal.beginCommitTick();
        dirtyPersonalCommits_++;
        std::string_view prev1;
        if (state->predictWords_ && !state->predictWords_->empty()) {
            prev1 = state->predictWords_->back().first;
        }
        std::string fullWord = word;
        if (isDictSuffix && !prev1.empty()) {
            fullWord = std::string(prev1) + word;
        }
        personal.observeMixedWord(fullWord);
        personal.recordCommitStats(personal.resolvedActiveApp(), fullWord,
                                   displayedRank);
        {
            const std::string predBefore = surroundingBeforeCursor(ic);
            libime::PinyinUserTwin::CommitObservation pObs;
            pObs.ctx = personal.twinContext();
            pObs.beforeText = predBefore;
            pObs.word = fullWord;
            pObs.displayedRank = displayedRank;
            if (displayedRank > 0 && !predTopWord.empty() &&
                predTopWord != word && predTopWord != fullWord) {
                pObs.skippedTopWord = predTopWord;
            } else if (displayedRank == 0 && !predRunnerUpWord.empty() &&
                       predRunnerUpWord != word &&
                       predRunnerUpWord != fullWord) {
                pObs.runnerUpWord = predRunnerUpWord;
            }
            const std::string_view compWord =
                displayedRank > 0 ? pObs.skippedTopWord : pObs.runnerUpWord;
            if (!compWord.empty()) {
                pObs.chosenEphScore = personal.scoreEphemeralEntity(fullWord);
                pObs.competitorEphScore =
                    personal.scoreEphemeralEntity(compWord);
                if (personal.habits().options().enabled &&
                    state->predictWords_ && !state->predictWords_->empty()) {
                    const auto &pw = *state->predictWords_;
                    const auto hctx =
                        isDictSuffix ? personal.habitContext()
                                     : withHistory(personal.habitContext(), pw);
                    const std::string prec = preceding(pw);
                    const std::array<std::string_view, 2> wv{word, compWord};
                    std::array<float, 2> sb{};
                    personal.habits().scoreCandidatesBatch(hctx, prec, wv, {},
                                                           sb);
                    pObs.chosenSeqScore = sb[0];
                    pObs.competitorSeqScore = sb[1];
                }
            }
            pObs.isPrediction = true;
            pObs.isLandscape = (personal.touchPosture() ==
                                libime::TouchPosture::Landscape);
            pObs.selfInfo =
                staticCandidateSelfInfo(ime_->model(), nullptr, fullWord);
            personal.userTwin().observeCommit(pObs);
        }
        if (state->predictWords_ && !state->predictWords_->empty()) {
            const auto &pw = *state->predictWords_;
            // A dictionary suffix extends the preceding token, so it
            // cannot be evidence of a transition to a new word.
            auto ctx = isDictSuffix ? personal.habitContext()
                                    : withHistory(personal.habitContext(), pw);
            state->lastHabitCommit_ = personal.habits().commit(
                ctx, preceding(pw), word, {}, {}, state->predictionExposure_, true);
            if (!isDictSuffix && personal.habits().options().enabled &&
                personal.habits().options().livingModel &&
                personal.activeInputRole() != libime::InputRole::SearchQuery) {
                std::vector<std::string> priorWords;
                if (!state->livingClauseWords_.empty()) {
                    priorWords = state->livingClauseWords_;
                } else {
                    priorWords.reserve(pw.size());
                    for (const auto &[w, _] : pw) {
                        if (!w.empty()) {
                            priorWords.push_back(w);
                        }
                    }
                }
                state->lastLivingCommitId_ = personal.living().observeCommit(
                    personal.livingContext(), priorWords, word, {}, true);
                state->livingClauseWords_.push_back(word);
                constexpr size_t kMaxLivingClauseWords = 24;
                if (state->livingClauseWords_.size() > kMaxLivingClauseWords) {
                    state->livingClauseWords_.erase(
                        state->livingClauseWords_.begin(),
                        state->livingClauseWords_.begin() +
                            static_cast<ptrdiff_t>(
                                state->livingClauseWords_.size() -
                                kMaxLivingClauseWords));
                }
            } else if (isDictSuffix && !state->livingClauseWords_.empty()) {
                state->livingClauseWords_.back().append(word);
            }
            // Undo must match the complete token passed to observeCommit.
            state->selectedPrediction_ = {std::move(fullWord), std::move(ctx)};
            state->awaitingPostCommitBackspace_ = true;
            state->lastCommitEpochMs_ =
                std::chrono::duration_cast<std::chrono::milliseconds>(
                    std::chrono::steady_clock::now().time_since_epoch())
                    .count();
        }
        if (dirtyPersonalCommits_ >= 20) {
            savePersonalIfDirty(120, 20);
        }
    }
}

std::tuple<bool, bool, std::vector<std::string>>
PinyinEngine::consumeLearningSyncEvents() {
    auto out = std::make_tuple(pendingRevertedCommit_, pendingClearAllLearning_,
                               std::move(pendingForgottenWords_));
    pendingRevertedCommit_ = false;
    pendingClearAllLearning_ = false;
    pendingForgottenWords_.clear();
    return out;
}

std::string PinyinEngine::getLearningDashboardJson() {
    if (!ime_) {
        return "{}";
    }
    std::string json = ime_->personalProfile().exportDashboardJson();
    if (json.size() >= 2 && json.back() == '}') {
        json.pop_back();
        json += ",\"switches\":{\"learning\":";
        json += (*config_.learning ? "true" : "false");
        json += ",\"correction\":";
        json += (*config_.adaptiveCorrectionLearning ? "true" : "false");
        json += ",\"candidate\":";
        json += (*config_.adaptiveCandidateLearning ? "true" : "false");
        json += ",\"backspace\":";
        json += (*config_.adaptiveBackspaceLearning ? "true" : "false");
        json += "}}";
    }
    return json;
}

bool PinyinEngine::manageLearningAction(const std::string &action,
                                        const std::string &arg1,
                                        const std::string &arg2,
                                        float /*floatVal*/) {
    if (!ime_) {
        return false;
    }
    auto &personal = ime_->personalProfile();
    bool mutated = false;
    if (action == "set_living_peer" || action == "reset_living_peer" ||
        action == "clear_living_peer") {
        const bool reset = action == "reset_living_peer";
        auto *ic = instance_->inputContextManager().lastFocusedInputContext();
        if (!reset && (!ic || instance_->inputMethodEngine(ic) != this ||
            !shouldLearn(ic) || !*config_.learning || !ime_->adaptiveCandidateLearning() ||
            !personal.habits().options().enabled || !personal.habits().options().livingModel ||
            personal.activeInputRole() == libime::InputRole::SearchQuery ||
            personal.activeApp().empty() || arg1.size() != 1 || arg1[0] < '0' || arg1[0] > '6')) {
            return false;
        }
        const int peer = reset ? 0 : arg1[0] - '0';
        const int previous = personal.livingContext().peer;
        const bool clear = action == "clear_living_peer";
        if (clear && (!peer || previous != peer)) return false;
        if (!clear && previous == peer) return true;
        if (ic && instance_->inputMethodEngine(ic) == this) {
            auto *state = ic->propertyFor(&factory_);
            if (!reset && !state->context_.empty()) return false;
            resetPredict(ic);
            state->lastLivingCommitId_ = 0;
            state->livingClauseWords_.clear();
            state->context_.clearContextWords();
            state->predictionExposure_ = {};
            state->selectedPrediction_ = {};
        }
        lastCommittedOpenerEcho_.clear();
        if (clear) {
            personal.living().clearPeer(personal.activeApp(), peer);
            ++dirtyPersonalCommits_;
            return saveLearningData();
        }
        personal.setLivingPeer(peer);
        return true;
    }
    if (action == "forget_word" && !arg1.empty()) {
        ime_->forgetPersonalWord(arg1);
        ime_->model()->history().forget(arg1);
        if (!arg2.empty()) {
            ime_->dict()->removeWord(libime::PinyinDictionary::UserDict, arg2,
                                     arg1);
        } else {
            ime_->dict()->removeWordByText(libime::PinyinDictionary::UserDict,
                                           arg1);
        }
        mutated = true;
    } else if (action == "forget_context_pref" && !arg1.empty() && !arg2.empty()) {
        size_t sep = arg1.find('\x1e');
        if (sep == std::string::npos) {
            sep = arg1.find('\t');
        }
        if (sep != std::string::npos && sep > 0 && sep + 1 < arg1.size()) {
            mutated = personal.forgetContextualPref(
                std::string_view(arg1).substr(0, sep),
                std::string_view(arg1).substr(sep + 1), arg2);
        }
    } else if (action == "reset_motor_drift") {
        personal.userTwin().resetSessionDrift();
        return true;
    } else if (action == "promote_staging" && !arg1.empty() && !arg2.empty()) {
        personal.promoteStagingPhrase(arg1, arg2);
        ime_->dict()->addWord(libime::PinyinDictionary::UserDict, arg1, arg2,
                              0);
        mutated = true;
    } else if (action == "remove_staging" && !arg1.empty() && !arg2.empty()) {
        personal.removeStagingPhrase(arg1, arg2);
        mutated = true;
    } else if (action == "set_habit_option") {
        mutated = personal.habits().setOption(arg1, arg2 == "1");
        if (!personal.habits().options().enabled || !personal.habits().options().livingModel) {
            personal.living().endSession();
        }
    } else if (action == "clear_habits") {
        personal.habits().clear();
        personal.living().clearUserState();
        mutated = true;
    } else if (action == "forget_habit" && !arg1.empty()) {
        personal.habits().forget(arg1);
        personal.living().forgetWord(arg1);
        mutated = true;
    } else if (action == "forget_opener" && !arg1.empty()) {
        const bool hRemoved =
            personal.habits().forgetOpener(personal.habitContext(), arg1);
        const bool tDismissed = personal.userTwin().dismissOpener(arg1);
        mutated = hRemoved || tDismissed;
    } else if (action == "clear_conversation" || action == "clear_ephemeral") {
        personal.living().endSession();
        if (action == "clear_ephemeral") personal.clearEphemeralEntities();
        return true;
    } else if (action == "pulse_context") {
        if (!*config_.learning || !ime_->adaptiveCandidateLearning()) {
            return false;
        }
        auto *ic = instance_->inputContextManager().lastFocusedInputContext();
        if (!ic) {
            ic = instance_->inputContextManager().mostRecentInputContext();
        }
        if (!ic || !shouldLearn(ic)) {
            return false;
        }
        if (arg2 == "1") {
            personal.habits().breakSequence();
            personal.living().finishClause(personal.livingContext());
            if (instance_->inputMethodEngine(ic) == this) {
                ic->propertyFor(&factory_)->livingClauseWords_.clear();
            }
        }
        personal.userTwin().onContextPulse(personal.twinContext(), arg1,
                                           arg2 == "1");
        return true;
    } else if (action == "consolidate_twin") {
        personal.userTwin().consolidateIdle();
        return true;
    } else if (action == "set_learning_switch" && !arg1.empty()) {
        const bool enabled = (arg2 != "0" && arg2 != "false");
        bool validSwitch = true;
        if (arg1 == "learning") {
            config_.learning.setValue(enabled);
        } else if (arg1 == "correction") {
            config_.adaptiveCorrectionLearning.setValue(enabled);
        } else if (arg1 == "candidate") {
            config_.adaptiveCandidateLearning.setValue(enabled);
        } else if (arg1 == "backspace") {
            config_.adaptiveBackspaceLearning.setValue(enabled);
        } else {
            validSwitch = false;
        }
        if (!validSwitch) {
            return false;
        }
        populateConfig();
        return safeSaveAsIni(config_, "conf/pinyin.conf");
    } else if (action == "set_twin_enabled") {
        personal.userTwin().setEnabled(arg1 != "0" && arg1 != "false");
        mutated = true;
    } else if (action == "set_twin_channel" && !arg1.empty()) {
        mutated = personal.userTwin().setChannelEnabled(
            arg1, arg2 != "0" && arg2 != "false");
    } else if (action == "forget_persona" && !arg1.empty()) {
        try {
            mutated = personal.userTwin().forgetPersona(std::stoi(arg1));
        } catch (...) {
        }
    } else if (action == "rename_persona" && !arg1.empty()) {
        try {
            mutated = personal.userTwin().renamePersona(std::stoi(arg1), arg2);
        } catch (...) {
        }
    } else if (action == "pin_persona" && !arg1.empty()) {
        try {
            mutated = personal.userTwin().pinPersona(
                std::stoi(arg1), arg2 != "0" && arg2 != "false");
        } catch (...) {
        }
    } else if (action == "forget_phonology" && !arg1.empty()) {
        try {
            mutated = personal.userTwin().forgetPhonologyRule(
                static_cast<uint16_t>(std::stoi(arg1)));
        } catch (...) {
        }
    } else if (action == "unblock_phonology" && !arg1.empty()) {
        try {
            mutated = personal.userTwin().unblockPhonologyRule(
                static_cast<uint16_t>(std::stoi(arg1)));
        } catch (...) {
        }
    } else if (action == "dismiss_phrase_proposal" && !arg1.empty()) {
        personal.userTwin().dismissPhraseProposal(arg1);
        mutated = true;
    } else if (action == "reset_twin") {
        personal.userTwin().clear();
        mutated = true;
    } else if (action == "set_app_peer" && !arg1.empty()) {
        mutated = personal.setAppPeer(arg1, arg2 == "1");
    } else if (action == "set_app_isolated" && !arg1.empty()) {
        personal.setAppIsolated(arg1, arg2 != "0" && arg2 != "false");
        mutated = true;
    } else if (action == "merge_app" && !arg1.empty()) {
        mutated = personal.mergeAppProfile(arg1, arg2);
    } else if (action == "clear_app" && !arg1.empty()) {
        if (arg1 == personal.activeApp()) personal.living().endSession();
        mutated = personal.clearAppProfile(arg1);
    } else if (action == "reset_spatial") {
        personal.resetSpatialModel();
        mutated = true;
    } else if (action == "clear_all_learning") {
        ime_->dict()->clear(libime::PinyinDictionary::UserDict);
        ime_->model()->history().clear();
        ime_->clearPersonalProfile();
        mutated = true;
    }
    if (mutated && (action == "clear_all_learning" || action == "clear_app" ||
                    action == "clear_habits" || action == "set_app_isolated" ||
                    action == "merge_app" || action == "forget_word" ||
                    action == "forget_opener" || action == "forget_habit"))
        lastCommittedOpenerEcho_.clear();
    return mutated && saveLearningData();
}

std::tuple<bool, std::string, std::vector<float>, std::vector<float>,
           std::vector<int>, std::vector<int>, std::vector<int>, std::string,
           int, float, bool>
PinyinEngine::queryRerankMeta(InputContext *ic, int limit) {
    std::tuple<bool, std::string, std::vector<float>, std::vector<float>,
               std::vector<int>, std::vector<int>, std::vector<int>,
               std::string, int, float, bool>
        out{};
    if (!ic || !ime_ || instance_->inputMethodEngine(ic) != this) {
        return out;
    }
    const auto &list = ic->inputPanel().candidateList();
    if (!list) {
        return out;
    }
    const auto *bulk = list->toBulk();
    if (!bulk) {
        return out;
    }
    const int total = bulk->totalSize();
    const int n = total < 0 ? limit : std::min(total, limit);
    if (n < 1) {
        return out;
    }

    auto *state = ic->propertyFor(&factory_);
    if (state->mode_ != PinyinMode::Normal) {
        return out;
    }
    const auto &ctx = state->context_;
    const auto &personal = ime_->personalProfile();
    const bool sensitive = ic->capabilityFlags().testAny(
        CapabilityFlag::PasswordOrSensitive);
    const auto scoringBatch = personal.beginScoringBatch({}, sensitive);
    const auto &cands = ctx.candidatesToCursor();

    constexpr int kFlagIsPinyin = 1 << 0;
    constexpr int kFlagIsExact = 1 << 1;
    constexpr int kFlagIsCorrection = 1 << 2;
    constexpr int kFlagIsPinned = 1 << 3;
    constexpr int kFlagIsUserDict = 1 << 4;
    constexpr int kFlagIsPredict = 1 << 5;
    constexpr int kFlagIsEphemeral = 1 << 9;
    constexpr int kFlagIsPredictDict = 1 << 10;
    constexpr int kFlagHasRealPredictScore = 1 << 11;
    constexpr int kFlagIsSpell = 1 << 12;

    auto &[ok, selectedPrefix, baseScores, personalScores, spanLengths, flags,
           candidateIndices, activeApp, inputRole, exactProtectMargin,
           isPredict] = out;

    selectedPrefix = ctx.selectedSentence();
    activeApp = personal.resolvedActiveApp();
    inputRole = static_cast<int>(
        personal.inferredAppInputRole(activeApp, personal.activeInputRole()));
    exactProtectMargin = ctx.effectiveExactProtectMargin();
    isPredict = ctx.empty() && state->predictWords_.has_value();
    const size_t selectedLen = ctx.selectedLength();
    const size_t pyLen = ctx.cursor() > selectedLen
                             ? ctx.cursor() - selectedLen
                             : std::string::npos;
    const std::string pyBeforeCursor =
        (!isPredict && !ctx.empty() && selectedLen <= ctx.size())
            ? ctx.userInput().substr(selectedLen, pyLen)
            : std::string{};
    const bool hasUpperInput =
        std::ranges::any_of(pyBeforeCursor, charutils::isupper);
    const std::string preferredMixedCaseWord =
        (!pyBeforeCursor.empty() && shouldLearn(ic) &&
         ime_->adaptiveCandidateLearning())
            ? personal.preferredMixedCase(pyBeforeCursor)
            : std::string{};
    if (isPredict && state->predictWords_ && !state->predictWords_->empty() &&
        selectedPrefix.empty()) {
        const auto &pw = *state->predictWords_;
        const size_t startIdx = pw.size() > 3 ? (pw.size() - 3) : 0;
        for (size_t k = startIdx; k < pw.size(); ++k) {
            if (!pw[k].first.empty()) {
                selectedPrefix += pw[k].first;
            }
        }
    }

    baseScores.reserve(n);
    personalScores.reserve(n);
    spanLengths.reserve(n);
    flags.reserve(n);
    candidateIndices.reserve(n);

    int spellOrder = 0;
    for (int i = 0; i < n; ++i) {
        const CandidateWord *cw = nullptr;
        try {
            cw = &bulk->candidateFromAll(i);
        } catch (const std::invalid_argument &) {
            break;
        }
        float baseScore = -0.45F * std::log1p(static_cast<float>(i));
        float persScore = 0.0F;
        int spanLen = 0;
        int f = 0;
        int candIdx = -1;

        if (const auto *pc = dynamic_cast<const PinyinCandidateWord *>(cw)) {
            const int idx = pc->candidateIndex();
            if (pc->isCustomPhrase()) f |= kFlagIsPinned;
            candIdx = idx;
            f |= kFlagIsPinyin;
            if (idx >= 0 && static_cast<size_t>(idx) < cands.size()) {
                const size_t uidx = static_cast<size_t>(idx);
                baseScore = cands[uidx].score();
                persScore = ctx.candidatePersonalScore(uidx);
                spanLen = static_cast<int>(ctx.candidateSelectLength(uidx));
                const bool isCorr = ctx.candidateIsCorrection(uidx);
                f |= isCorr ? kFlagIsCorrection : kFlagIsExact;
                if (ctx.candidateIsUserDict(uidx)) {
                    f |= kFlagIsUserDict;
                }
                const auto text = cands[uidx].toString();
                if (personal.isEphemeralEntity(text)) {
                    f |= kFlagIsEphemeral;
                }
                f |= packUnigramSelfInfo(staticCandidateSelfInfo(
                    ime_->model(), &cands[uidx], text));
            }
        } else if (const auto *cp =
                       dynamic_cast<const CustomPhraseCandidateWord *>(cw)) {
            f |= kFlagIsPinned;
            spanLen = static_cast<int>(cp->selectLength());
        } else if (const auto *sc =
                       dynamic_cast<const SpellCandidateWord *>(cw)) {
            f |= kFlagIsSpell;
            spanLen = static_cast<int>(sc->selectLength());
            if (hasUpperInput || cands.empty()) {
                f |= kFlagIsPinned;
            } else {
                const auto scText = cw->text().toString();
                float anchorScore = cands[0].score();
                for (size_t uidx = 0; uidx < cands.size(); ++uidx) {
                    if (ctx.candidateSelectLength(uidx) == sc->selectLength()) {
                        anchorScore = cands[uidx].score();
                        break;
                    }
                }
                const bool isLearnedMixed =
                    !preferredMixedCaseWord.empty() &&
                    scText == preferredMixedCaseWord;
                float margin = isLearnedMixed ? 0.65F : 0.85F;
                // Modulate English/Han boundary margin by active Persona's
                // learned mixed-script rate (technical personas get smoother
                // English recall; pure-Chinese chat personas stay stricter).
                const float personaMixed =
                    ime_->adaptiveCandidateLearning()
                        ? personal.userTwin().activePersonaMixedRate()
                        : -1.0F;
                if (personaMixed >= 0.0F) {
                    const float styleShift =
                        std::clamp((0.15F - personaMixed) * 0.55F, -0.22F, 0.12F);
                    margin = std::clamp(margin + styleShift, 0.38F, 0.96F);
                }
                baseScore = anchorScore - margin -
                            0.35F * static_cast<float>(spellOrder);
            }
            ++spellOrder;
        } else if (const auto *personalPhrase =
                       dynamic_cast<const PersonalAbbreviationCandidateWord *>(
                           cw)) {
            spanLen = static_cast<int>(personalPhrase->selectLength());
            f |= kFlagIsPinyin | kFlagIsExact | kFlagIsUserDict;
            if (personalPhrase->isEphemeral()) {
                f |= kFlagIsEphemeral;
            }
            const auto phraseText = cw->text().toString();
            f |= packUnigramSelfInfo(
                staticCandidateSelfInfo(ime_->model(), nullptr, phraseText));
            baseScore = !cands.empty() ? (cands[0].score() - 0.15F) : 0.0F;
            persScore = personalPhrase->isEphemeral() ? 1.10F : 0.65F;
        } else if (const auto *predWord =
                       dynamic_cast<const PinyinPredictCandidateWord *>(cw)) {
            f |= kFlagIsPredict | kFlagHasRealPredictScore;
            isPredict = true;
            baseScore = predWord->score();
            const auto wordText = cw->text().toString();
            f |= packUnigramSelfInfo(
                staticCandidateSelfInfo(ime_->model(), nullptr, wordText));
        } else if (const auto *predDict =
                       dynamic_cast<const PinyinPredictDictCandidateWord *>(
                           cw)) {
            f |= kFlagIsPredict | kFlagIsPredictDict | kFlagHasRealPredictScore;
            isPredict = true;
            baseScore = predDict->score();
            const auto wordText = cw->text().toString();
            f |= packUnigramSelfInfo(
                staticCandidateSelfInfo(ime_->model(), nullptr, wordText));
        } else {
            f |= kFlagIsPinned;
        }

        const auto &exposure =
            isPredict ? state->predictionExposure_ : state->shortcutExposure_;
        if (!exposure.personal.empty() && !(f & kFlagIsPinned) &&
            exposure.generation == personal.habits().generation()) {
            const auto text = cw->text().toString();
            auto hit = std::ranges::find(exposure.personal, text,
                                         &Habit::Suggestion::word);
            if (hit != exposure.personal.end()) {
                const float certainty = hit->promote ? 1.25f : .32f;
                persScore = std::max(persScore, certainty);
                if (!isPredict && hit->promote && !cands.empty() &&
                    !(f & kFlagIsCorrection)) {
                    baseScore =
                        std::max(baseScore, cands.front().score() + 0.28f);
                }
            }
        }
        baseScores.push_back(baseScore);
        personalScores.push_back(persScore);
        spanLengths.push_back(spanLen);
        flags.push_back(f);
        candidateIndices.push_back(candIdx);
    }

    // Preserve C++ exact-protection / Top-5 slot-quota ordering in exported
    // baseScores: PinyinContext::update rotates demoted corrections downward
    // without modifying raw SentenceResult::score(), so clamp any non-pinned
    // same-span candidate's exported baseScore to stay <= preceding non-pinned
    // candidates of the same span (tiny epsilon 0.005) so downstream copy-boost
    // never accidentally undoes C++ exact protection.
    for (int i = 1; i < static_cast<int>(baseScores.size()); ++i) {
        if ((flags[i] & kFlagIsPinned) != 0 || spanLengths[i] <= 0) {
            continue;
        }
        for (int prev = i - 1; prev >= 0; --prev) {
            if ((flags[prev] & kFlagIsPinned) != 0) {
                continue;
            }
            if (spanLengths[prev] == spanLengths[i]) {
                if (baseScores[i] > baseScores[prev] - 0.005F) {
                    baseScores[i] = baseScores[prev] - 0.005F;
                }
                break;
            }
        }
    }

    ok = !flags.empty();
    return out;
}

void PinyinEngine::applyDisplayRerankSnapshot(
    InputContext *ic, const std::vector<int> &displayToCandIdx,
    const std::string &displayedTopWord, int displayedTopCandIdx,
    bool rerankChangedTop) {
    if (!ic || !ime_ || instance_->inputMethodEngine(ic) != this) {
        return;
    }
    auto *state = ic->propertyFor(&factory_);
    if (state->context_.empty()) {
        return;
    }
    const auto &cands = state->context_.candidatesToCursor();
    std::string resolvedTopWord = displayedTopWord;
    std::string resolvedTopPinyin;
    if (displayedTopCandIdx >= 0 &&
        static_cast<size_t>(displayedTopCandIdx) < cands.size()) {
        const auto &topSent =
            cands[static_cast<size_t>(displayedTopCandIdx)];
        resolvedTopWord = topSent.toString();
        resolvedTopPinyin = state->context_.candidateFullPinyin(topSent);
    }
    if (const auto &list = ic->inputPanel().candidateList()) {
        if (const auto *bulk = list->toBulk()) {
            const int total = bulk->totalSize();
            if (displayedTopCandIdx < 0 && total > 0) {
                try {
                    const auto &topCw = bulk->candidateFromAll(0);
                    const std::string rawTop = topCw.text().toString();
                    if (!rawTop.empty()) {
                        resolvedTopWord = rawTop;
                    }
                    if (const auto *pp = dynamic_cast<
                            const PersonalAbbreviationCandidateWord *>(&topCw);
                        pp && !pp->encodedPinyin().empty()) {
                        resolvedTopPinyin =
                            libime::PinyinEncoder::decodeFullPinyin(
                                pp->encodedPinyin());
                    }
                } catch (const std::exception &) {
                }
            }
            if (state->shortcutExposure_.generation &&
                !ic->capabilityFlags().testAny(
                    CapabilityFlag::PasswordOrSensitive)) {
                state->shortcutExposure_.displayed.clear();
                const int lim = std::min(3, std::max(0, total));
                for (int i = 0; i < lim; ++i) {
                    try {
                        state->shortcutExposure_.displayed.push_back(
                            bulk->candidateFromAll(i).text().toString());
                    } catch (const std::exception &) {
                        break;
                    }
                }
            }
        }
    }
    libime::PinyinContext::DisplayRerankSnapshot snap;
    snap.valid = true;
    snap.rerankChangedTop = rerankChangedTop;
    snap.displayToCandidateIdx = displayToCandIdx;
    snap.displayedTopWord = resolvedTopWord;
    snap.displayedTopPinyin = resolvedTopPinyin;
    snap.displayedTopCandidateIdx = displayedTopCandIdx;
    state->context_.setDisplayRerankSnapshot(std::move(snap));

    if (rerankChangedTop && !resolvedTopWord.empty() &&
        *config_.preeditMode == PreeditMode::CommitPreview &&
        ic->capabilityFlags().test(CapabilityFlag::Preedit)) {
        Text clientPreedit;
        const std::string preview =
            state->context_.selectedSentence() + resolvedTopWord;
        clientPreedit.append(preview, TextFormatFlag::Underline);
        if (*config_.preeditCursorPositionAtBeginning) {
            clientPreedit.setCursor(0);
        } else {
            clientPreedit.setCursor(state->context_.selectedSentence().size());
        }
        ic->inputPanel().setClientPreedit(clientPreedit);
        ic->updatePreedit();
    }
}

void PinyinEngine::notifyCommittedDeleted(int deletedCount) {
    if (deletedCount <= 0) {
        return;
    }
    auto *ic = instance_->inputContextManager().lastFocusedInputContext();
    if (!ic) {
        ic = instance_->inputContextManager().mostRecentInputContext();
    }
    if (!ic || instance_->inputMethodEngine(ic) != this) {
        return;
    }
    auto *state = ic->propertyFor(&factory_);
    if (state->context_.empty()) {
        handlePostCommitUnlearn(ic, state);
    }
}

void PinyinEngine::undoHabit(PinyinState *state) {
    auto &p = ime_->personalProfile();
    const auto ctx = p.habitContext();
    p.habits().undo(state->lastHabitCommit_, ctx);
    if (state->lastLivingCommitId_ != 0) {
        p.living().undoCommit(p.livingContext(), state->lastLivingCommitId_);
    }
    if (!state->selectedPrediction_.word.empty()) {
        p.userTwin().observeUndo(state->selectedPrediction_.word, false);
    }
    state->lastHabitCommit_ = 0;
    state->lastLivingCommitId_ = 0;
    state->livingClauseWords_.clear();
    state->preCommitSuffix_.clear();
    state->selectedPrediction_ = {};
    state->predictionExposure_ = {};
    state->shortcutExposure_ = {};
}

bool PinyinEngine::handlePostCommitUnlearn(InputContext *inputContext,
                                           PinyinState *state) {
    if (!shouldLearn(inputContext) || !state->awaitingPostCommitBackspace_ ||
        (!state->lastCommitRecord_.valid && state->selectedPrediction_.word.empty())) {
        return false;
    }
    state->awaitingPostCommitBackspace_ = false;
    const auto &profile = ime_->personalProfile();
    const auto &last = state->lastCommitRecord_;
    if (last.valid) {
        if (last.appId != profile.resolvedActiveApp() ||
            last.inputRole != profile.activeInputRole()) {
            state->lastCommitRecord_ = {};
            state->lastCommitEpochMs_ = 0;
            return false;
        }
    } else if (!state->selectedPrediction_.word.empty()) {
        const auto curCtx = profile.habitContext();
        if (state->selectedPrediction_.scope.app != curCtx.app ||
            state->selectedPrediction_.scope.role != curCtx.role) {
            state->selectedPrediction_ = {};
            state->lastCommitEpochMs_ = 0;
            return false;
        }
    }
    const uint64_t nowMs = static_cast<uint64_t>(
        std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now().time_since_epoch())
            .count());
    constexpr uint64_t kPostCommitUndoTtlMs = 8000ULL;
    if (state->lastCommitEpochMs_ > 0 &&
        nowMs > state->lastCommitEpochMs_ + kPostCommitUndoTtlMs) {
        state->lastCommitRecord_ = {};
        state->selectedPrediction_ = {};
        state->lastCommitEpochMs_ = 0;
        return false;
    }
    auto rec = std::move(state->lastCommitRecord_);
    state->lastUnlearnedWord_ =
        rec.valid ? rec.committedWord : state->selectedPrediction_.word;
    state->lastUnlearnedEpochMs_ = nowMs;
    undoHabit(state);
    state->lastCommitRecord_ = {};
    state->lastCommitEpochMs_ = 0;
    if (rec.valid) {
        state->context_.unlearnCommit(rec);
        if (!rec.scopedRecall) state->context_.seedBacktrackFailedRaw(rec.rawInput);
    }
    dirtyPersonalCommits_++;
    state->context_.clearContextWords();
    resetPredict(inputContext);
    return true;
}

bool PinyinEngine::tryTapToRevert(InputContext *inputContext,
                                  PinyinState *state) {
    if (!shouldLearn(inputContext) || !tapToRevertEnabled_ || !state->awaitingPostCommitBackspace_ ||
        !state->lastCommitRecord_.valid || !state->context_.empty()) {
        return false;
    }
    if (!inputContext->capabilityFlags().test(CapabilityFlag::SurroundingText)) {
        return false;
    }
    const uint64_t nowMs = static_cast<uint64_t>(
        std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now().time_since_epoch())
            .count());
    constexpr uint64_t kTapToRevertTtlMs = 3500ULL;
    if (state->lastCommitEpochMs_ > 0 &&
        nowMs > state->lastCommitEpochMs_ + kTapToRevertTtlMs) {
        return false;
    }
    const auto &rec = state->lastCommitRecord_;
    const auto &profile = ime_->personalProfile();
    if (rec.rawInput.empty() || rec.committedWord.empty() ||
        rec.appId != profile.resolvedActiveApp() ||
        rec.inputRole != profile.activeInputRole()) {
        return false;
    }
    const size_t cpLen = utf8::lengthValidated(rec.committedWord);
    if (cpLen == utf8::INVALID_LENGTH || cpLen == 0 || cpLen > 12) {
        return false;
    }
    // Trigger Tap-to-Revert for auto-corrected commits or 2+ char phrase commits.
    if (!rec.wasCorrection && cpLen < 2) {
        return false;
    }
    // Safety verification: never trigger Tap-to-Revert when a selection is
    // active, and if surrounding text has settled (> 600ms), ensure the text
    // right before cursor genuinely ends with the committed word.
    const auto &surr = inputContext->surroundingText();
    if (surr.isValid() && surr.cursor() != surr.anchor()) {
        return false;
    }
    const std::string beforeCursor =
        surroundingBeforeCursor(inputContext, rec.committedWord.size() + 16);
    if (nowMs > state->lastCommitEpochMs_ + 600ULL) {
        if (!surr.isValid() || !beforeCursor.ends_with(rec.committedWord)) {
            return false;
        }
    } else if (surr.isValid()) {
        if (beforeCursor.empty()) {
            if (!state->preCommitSuffix_.empty()) {
                return false;
            }
        } else if (!beforeCursor.ends_with(rec.committedWord)) {
            const bool matchesStalePreCommit =
                !state->preCommitSuffix_.empty() &&
                (beforeCursor.ends_with(state->preCommitSuffix_) ||
                 state->preCommitSuffix_.ends_with(beforeCursor));
            if (!matchesStalePreCommit) {
                return false;
            }
        }
    }

    auto savedRec = std::move(state->lastCommitRecord_);
    state->lastUnlearnedWord_ = savedRec.committedWord;
    state->lastUnlearnedEpochMs_ = nowMs;
    state->awaitingPostCommitBackspace_ = false;
    state->lastCommitRecord_ = {};
    state->lastCommitEpochMs_ = 0;

    resetPredict(inputContext);
    undoHabit(state);
    state->context_.clearContextWords();
    if (!savedRec.prevContextWord.empty()) {
        state->context_.setContextWords(savedRec.prev2ContextWord.empty()
            ? std::vector<std::string>{savedRec.prevContextWord}
            : std::vector<std::string>{savedRec.prev2ContextWord, savedRec.prevContextWord});
    }
    state->context_.unlearnCommit(savedRec);
    if (!savedRec.scopedRecall) state->context_.seedBacktrackFailedRaw(savedRec.rawInput);
    dirtyPersonalCommits_++;
    pendingRevertedCommit_ = true;

    // Delete committed word from editor and restore original raw pinyin (+ tap hints).
    inputContext->deleteSurroundingText(-static_cast<int>(cpLen),
                                        static_cast<unsigned int>(cpLen));
    const bool hasHints = savedRec.tapHints.size() == savedRec.rawInput.size();
    for (size_t i = 0; i < savedRec.rawInput.size(); ++i) {
        std::string_view ch(&savedRec.rawInput[i], 1);
        if (hasHints) {
            state->context_.typeWithTapHint(ch, savedRec.tapHints[i]);
        } else {
            state->context_.type(ch);
        }
    }
    updateUI(inputContext);
    return true;
}

void PinyinEngine::rebuildContextWordsFromSurrounding(
    InputContext *inputContext, PinyinState *state) const {
    if (!inputContext || !state || !state->context_.empty()) {
        return;
    }
    if (inputContext->capabilityFlags().testAny(CapabilityFlag::PasswordOrSensitive)) {
        state->context_.clearContextWords();
        state->predictionExposure_ = {};
        state->shortcutExposure_ = {};
        ime_->personalProfile().habits().breakSequence();
        ime_->personalProfile().living().breakSequence();
        return;
    }
    if (!inputContext->capabilityFlags().test(CapabilityFlag::SurroundingText)) {
        return;
    }
    const auto &surr = inputContext->surroundingText();
    if (!surr.isValid()) {
        state->context_.clearContextWords();
        return;
    }
    const std::string &text = surr.text();
    if (!utf8::validate(text)) {
        return;
    }
    const size_t cursor = std::min(surr.cursor(), surr.anchor());
    // Compute byte offset of cursor so we can check if existing contextWords_
    // already align with the editor text (avoiding clobbering exact boundaries).
    size_t cursorBytePos = 0;
    {
        size_t ci = 0;
        auto range = utf8::MakeUTF8CharRange(text);
        for (auto it = range.begin(); it != range.end() && ci < cursor;
             ++it, ++ci) {
            cursorBytePos += it.charLength();
        }
    }
    const auto existingWords = state->context_.contextWords();
    if (!existingWords.empty()) {
        std::string joined;
        for (const auto &w : existingWords) {
            joined += w;
        }
        if (!joined.empty() && cursorBytePos >= joined.size() &&
            std::string_view(text.data() + (cursorBytePos - joined.size()),
                             joined.size()) == joined) {
            return;
        }
        // Cursor moved away from the previous utterance: break sequence chains
        // so unrelated text before the new cursor position is never stitched
        // into variable-order Habits or Living v2 KV-Cache history.
        ime_->personalProfile().habits().breakSequence();
        ime_->personalProfile().living().breakSequence();
        state->livingClauseWords_.clear();
    }

    auto isSentenceBreak = [](uint32_t cp) {
        return cp == '\n' || cp == '\r' || cp == '.' || cp == '!' ||
               cp == '?' || cp == ';' || cp == 0x3002 /* 。 */ ||
               cp == 0xFF01 /* ！ */ || cp == 0xFF1F /* ？ */ ||
               cp == 0xFF1B /* ； */;
    };
    struct CharSpan {
        size_t start;
        size_t len;
    };
    std::vector<CharSpan> hanziRun;
    hanziRun.reserve(8);
    size_t charIdx = 0;
    size_t bytePos = 0;
    size_t nonHanSinceLastHan = 0;
    auto charRange = utf8::MakeUTF8CharRange(text);
    for (auto it = charRange.begin();
         it != charRange.end() && charIdx < cursor; ++it, ++charIdx) {
        const uint32_t cp = *it;
        const size_t chLen = it.charLength();
        if (isCjkHanziCodePoint(cp)) {
            hanziRun.push_back({bytePos, chLen});
            if (hanziRun.size() > 8) {
                hanziRun.erase(hanziRun.begin());
            }
            nonHanSinceLastHan = 0;
        } else if (isSentenceBreak(cp)) {
            hanziRun.clear();
            nonHanSinceLastHan = 0;
        } else {
            nonHanSinceLastHan++;
            if (nonHanSinceLastHan > 16) {
                hanziRun.clear();
            }
        }
        bytePos += chLen;
    }
    if (hanziRun.empty()) {
        state->context_.clearContextWords();
        return;
    }
    auto *model = ime_->model();
    const auto &personal = ime_->personalProfile();
    const size_t maxCtx = std::max<size_t>(
        1, libime::LanguageModel::maxOrder() > 1
               ? libime::LanguageModel::maxOrder() - 1
               : 2);
    std::vector<std::string> words;
    size_t end = hanziRun.size();
    const libime::State dummyState = model->nullState();
    while (end > 0 && words.size() < maxCtx) {
        size_t matchedLen = 1;
        for (size_t tryLen = std::min<size_t>(4, end); tryLen >= 2; --tryLen) {
            // Only merge contiguous Hanzi spans into one word.
            bool contiguous = true;
            for (size_t k = end - tryLen + 1; k < end; ++k) {
                if (hanziRun[k - 1].start + hanziRun[k - 1].len !=
                    hanziRun[k].start) {
                    contiguous = false;
                    break;
                }
            }
            if (!contiguous) {
                continue;
            }
            const size_t sByte = hanziRun[end - tryLen].start;
            const size_t eByte =
                hanziRun[end - 1].start + hanziRun[end - 1].len;
            std::string_view sub(text.data() + sByte, eByte - sByte);
            libime::LatticeNode probeNode(sub, model->index(sub), {}, dummyState,
                                          0.0F);
            if (!model->isNodeUnknown(probeNode) ||
                !model->history().isUnknown(sub) ||
                personal.isKnownPersonalWord(sub)) {
                matchedLen = tryLen;
                break;
            }
        }
        const size_t sByte = hanziRun[end - matchedLen].start;
        const size_t eByte = hanziRun[end - 1].start + hanziRun[end - 1].len;
        words.emplace_back(text.data() + sByte, eByte - sByte);
        end -= matchedLen;
    }
    std::reverse(words.begin(), words.end());
    state->context_.setContextWords(words);
    if (shouldLearn(inputContext) && ime_->adaptiveCandidateLearning()) {
        auto &mutablePersonal = ime_->personalProfile();
        std::vector<std::string_view> wordViews;
        wordViews.reserve(words.size());
        for (const auto &w : words) {
            wordViews.push_back(w);
        }
        mutablePersonal.userTwin().onContextPulse(
            mutablePersonal.twinContext(),
            surroundingBeforeCursor(inputContext, 96), false, wordViews);
    }
}

void PinyinEngine::activate(const fcitx::InputMethodEntry &entry,
                            fcitx::InputContextEvent &event) {
    auto *inputContext = event.inputContext();
    // Request addons that gonna be used but not listed in optional
    // dependencies.
    fullwidth();
    chttrans();
    if (*config_.spellEnabled) {
        spell();
    }
    if (pinyinhelper()) {
        // Preload stroke data, since we gonna use it anyway.
        pinyinhelper()->call<IPinyinHelper::loadStroke>();
    }
    for (const auto *actionName : {"chttrans", "punctuation", "fullwidth"}) {
        if (auto *action =
                instance_->userInterfaceManager().lookupAction(actionName)) {
            inputContext->statusArea().addAction(StatusGroup::InputMethod,
                                                 action);
        }
    }
    inputContext->statusArea().addAction(StatusGroup::InputMethod,
                                         &predictionAction_);
    auto *state = inputContext->propertyFor(&factory_);
    pendingTapHint_.reset();
    state->context_.setSensitiveField(inputContext->capabilityFlags().testAny(
        CapabilityFlag::PasswordOrSensitive));
    ime_->personalProfile().living().endSession();
    state->context_.setUseShuangpin(entry.uniqueName() == "shuangpin");
    state->context_.clearContextWords();
    state->livingClauseWords_.clear();
    rebuildContextWordsFromSurrounding(inputContext, state);
}

void PinyinEngine::deactivate(const fcitx::InputMethodEntry &entry,
                              fcitx::InputContextEvent &event) {
    auto *inputContext = event.inputContext();
    do {
        if (event.type() != EventType::InputContextSwitchInputMethod) {
            break;
        }
        auto *state = inputContext->propertyFor(&factory_);
        if (state->mode_ == PinyinMode::Punctuation) {
            auto candidateList = inputContext->inputPanel().candidateList();
            if (!candidateList) {
                break;
            }
            auto index = candidateList->cursorIndex();
            if (index >= 0) {
                candidateList->candidate(index).select(inputContext);
            }
            break;
        }

        if (state->context_.empty()) {
            break;
        }

        switch (*config_.switchInputMethodBehavior) {
        case SwitchInputMethodBehavior::CommitPreedit:
            inputContext->commitString(preeditCommitString(inputContext));
            break;
        case SwitchInputMethodBehavior::CommitDefault: {
            inputContext->commitString(state->context_.sentence());
            break;
        }
        case SwitchInputMethodBehavior::Clear:
            break;
        }
    } while (0);
    reset(entry, event);
}

bool PinyinEngine::handlePuncCandidate(KeyEvent &event) {
    auto *inputContext = event.inputContext();
    auto *state = inputContext->propertyFor(&factory_);
    if (state->mode_ != PinyinMode::Punctuation) {
        return false;
    }
    auto candidateList = inputContext->inputPanel().candidateList();
    if (!candidateList) {
        doReset(inputContext);
        return false;
    }
    if (event.key().check(FcitxKey_BackSpace)) {
        event.filterAndAccept();
        doReset(inputContext);
        return true;
    }
    if (!event.isVirtual()) {
        int idx = event.key().keyListIndex(selectionKeys_);
        if (idx == -1 && *config_.useKeypadAsSelectionKey) {
            idx = event.key().keyListIndex(numpadSelectionKeys_);
        }
        if (idx >= 0) {
            event.filterAndAccept();
            if (idx < candidateList->size()) {
                candidateList->candidate(idx).select(inputContext);
            }
            return true;
        }

        if (auto *movable = candidateList->toCursorMovable()) {
            if (event.key().checkKeyList(*config_.nextCandidate)) {
                movable->nextCandidate();
                updatePuncPreedit(inputContext);
                inputContext->updateUserInterface(
                    UserInterfaceComponent::InputPanel);
                event.filterAndAccept();
                return true;
            }
            if (event.key().checkKeyList(*config_.prevCandidate)) {
                movable->prevCandidate();
                updatePuncPreedit(inputContext);
                inputContext->updateUserInterface(
                    UserInterfaceComponent::InputPanel);
                event.filterAndAccept();
                return true;
            }
        }
    }

    auto index = candidateList->cursorIndex();
    if (index >= 0) {
        candidateList->candidate(index).select(inputContext);
    }

    doReset(inputContext);
    return false;
}

bool PinyinEngine::handleCloudpinyinTrigger(KeyEvent &event) {
    if (cloudpinyin() && event.key().checkKeyList(
                             cloudpinyin()->call<ICloudPinyin::toggleKey>())) {
        config_.cloudPinyinEnabled.setValue(!*config_.cloudPinyinEnabled);
        safeSaveAsIni(config_, "conf/pinyin.conf");

        if (notifications()) {
            notifications()->call<INotifications::showTip>(
                "fcitx-cloudpinyin-toggle", _("Pinyin"), "",
                _("Cloud Pinyin Status"),
                *config_.cloudPinyinEnabled ? _("Cloud Pinyin is enabled.")
                                            : _("Cloud Pinyin is disabled."),
                1000);
        }
        if (*config_.cloudPinyinEnabled) {
            cloudpinyin()->call<ICloudPinyin::resetError>();
        }
        event.filterAndAccept();
        return true;
    }
    return false;
}

bool PinyinEngine::handle2nd3rdSelection(KeyEvent &event) {
    auto *inputContext = event.inputContext();
    auto candidateList = inputContext->inputPanel().candidateList();
    if (!candidateList) {
        return false;
    }

    struct {
        const KeyList &list;
        int selection;
    } keyHandlers[] = {
        // Index starts with 0
        {.list = *config_.secondCandidate, .selection = 1},
        {.list = *config_.thirdCandidate, .selection = 2},
    };

    auto *state = inputContext->propertyFor(&factory_);
    int keyReleased = state->keyReleased_;
    int keyReleasedIndex = state->keyReleasedIndex_;
    // Keep these two values, and reset them in the state
    state->keyReleased_ = -1;
    state->keyReleasedIndex_ = -2;
    const bool isModifier = event.key().isModifier();
    if (event.isRelease()) {
        int idx = 0;
        for (auto &keyHandler : keyHandlers) {
            if (keyReleased == idx &&
                keyReleasedIndex == event.key().keyListIndex(keyHandler.list)) {
                if (isModifier) {
                    if (instance_->globalConfig().checkModifierOnlyKeyTimeout(
                            state->lastKeyPressedTime_) &&
                        keyHandler.selection < candidateList->size()) {
                        candidateList->candidate(keyHandler.selection)
                            .select(inputContext);
                    }
                    state->lastKeyPressedTime_ = 0;
                    event.filterAndAccept();
                    return true;
                }
                event.filter();
                return true;
            }
            idx++;
        }
    }

    if (!event.filtered() && !event.isRelease()) {
        int idx = 0;
        for (auto &keyHandler : keyHandlers) {
            auto keyIdx = event.key().keyListIndex(keyHandler.list);
            if (keyIdx >= 0) {
                state->keyReleased_ = idx;
                state->keyReleasedIndex_ = keyIdx;
                if (isModifier) {
                    state->lastKeyPressedTime_ = now(CLOCK_MONOTONIC);
                    // don't forward to input method, but make it pass
                    // through to client.
                    event.filter();
                    return true;
                }
                if (keyHandler.selection < candidateList->size()) {
                    candidateList->candidate(keyHandler.selection)
                        .select(inputContext);
                }
                event.filterAndAccept();
                return true;
            }
            idx++;
        }
    }
    return false;
}

bool PinyinEngine::handleCandidateList(
    KeyEvent &event, const std::shared_future<uint32_t> &keyChr) {
    auto *inputContext = event.inputContext();
    auto candidateList = inputContext->inputPanel().candidateList();
    if (!candidateList) {
        return false;
    }
    auto *state = inputContext->propertyFor(&factory_);
    if (event.key().checkKeyList(*config_.currentCandidate) &&
        !state->predictWords_) {
        if (!candidateList->empty()) {
            event.filterAndAccept();
            int idx = std::max(candidateList->cursorIndex(), 0);
            candidateList->candidate(idx).select(inputContext);
            return true;
        }
    }

    if (event.isVirtual()) {
        return false;
    }

    int idx = event.key().keyListIndex(selectionKeys_);
    if (idx == -1 && *config_.useKeypadAsSelectionKey) {
        idx = event.key().keyListIndex(numpadSelectionKeys_);
    }
    if (idx >= 0) {
        event.filterAndAccept();
        if (idx < candidateList->size()) {
            candidateList->candidate(idx).select(inputContext);
        }
        return true;
    }

    if (event.key().checkKeyList(*config_.prevPage)) {
        auto *pageable = candidateList->toPageable();
        if (!pageable->hasPrev()) {
            if (pageable->usedNextBefore()) {
                event.filterAndAccept();
                return true;
            }
            // Only let key go through if it can reach handlePunc.
            auto c = keyChr.get();
            if (event.key().hasModifier() || !c) {
                event.filterAndAccept();
                return true;
            }
        } else {
            event.filterAndAccept();
            pageable->prev();
            inputContext->updateUserInterface(
                UserInterfaceComponent::InputPanel);
            return true;
        }
    }

    if (handleNextPage(event)) {
        return true;
    }

    if (auto *movable = candidateList->toCursorMovable()) {
        if (event.key().checkKeyList(*config_.nextCandidate)) {
            movable->nextCandidate();
            inputContext->updateUserInterface(
                UserInterfaceComponent::InputPanel);
            event.filterAndAccept();
            return true;
        }
        if (event.key().checkKeyList(*config_.prevCandidate)) {
            movable->prevCandidate();
            inputContext->updateUserInterface(
                UserInterfaceComponent::InputPanel);
            event.filterAndAccept();
            return true;
        }
    }
    return false;
}

bool PinyinEngine::handleNextPage(KeyEvent &event) const {
    auto *inputContext = event.inputContext();
    auto candidateList = inputContext->inputPanel().candidateList();
    if (event.key().checkKeyList(*config_.nextPage)) {
        event.filterAndAccept();
        candidateList->toPageable()->next();
        inputContext->updateUserInterface(UserInterfaceComponent::InputPanel);
        return true;
    }
    return false;
}

void PinyinEngine::updateFilter(InputContext *inputContext) {
    auto *state = inputContext->propertyFor(&factory_);
    state->context_.clearDisplayRerankSnapshot();
    auto &inputPanel = inputContext->inputPanel();
    auto *pinyinTabbed = currentPinyinTabbed(inputContext);

    updatePreedit(inputContext);
    Text aux;
    if (pinyinTabbed && pinyinTabbed->inStrokeFilterMode() && pinyinhelper()) {
        aux.append(_("[Stroke Filtering]"));
        aux.append(pinyinhelper()->call<IPinyinHelper::prettyStrokeString>(
            pinyinTabbed->strokeBuffer()));
    }
    inputPanel.setAuxUp(aux);
    inputPanel.setAuxDown(Text());

    auto *candidateList =
        dynamic_cast<CommonCandidateList *>(inputPanel.candidateList().get());
    if (candidateList) {
        if (!pinyinTabbed || !pinyinTabbed->hasFilter()) {
            candidateList->clearFilter();
        } else {
            candidateList->setFilter(
                [pinyinTabbed](const CandidateWord &candidate) -> bool {
                    return pinyinTabbed->filter(candidate);
                });
        }

        if (candidateList->totalPages() > 0) {
            candidateList->setPage(0);
        }
    }
    inputContext->updatePreedit();
    inputContext->updateUserInterface(UserInterfaceComponent::InputPanel);
}

void PinyinEngine::updateForgetCandidate(InputContext *inputContext) {
    auto *state = inputContext->propertyFor(&factory_);
    auto &inputPanel = inputContext->inputPanel();
    inputPanel.reset();

    updatePreedit(inputContext);
    Text aux(_("[Select the word to remove from history]"));
    inputPanel.setAuxUp(aux);

    auto candidateList = std::make_unique<CommonCandidateList>();
    candidateList->setPageSize(*config_.pageSize);
    candidateList->setCursorPositionAfterPaging(
        CursorPositionAfterPaging::ResetToFirst);

    auto *origCandidateList = state->forgetCandidateList_->toBulk();
    for (int i = 0; i < origCandidateList->totalSize(); i++) {
        const auto &candidate = origCandidateList->candidateFromAll(i);
        if (const auto *pyCandidate =
                dynamic_cast<const PinyinCandidateWord *>(&candidate)) {
            if (static_cast<size_t>(pyCandidate->candidateIndex()) >=
                    state->context_.candidatesToCursor().size() ||
                state->context_
                    .candidateFullPinyin(state->context_.candidatesToCursor()
                                             [pyCandidate->candidateIndex()])
                    .empty()) {
                continue;
            }

            candidateList->append<ForgetCandidateWord>(
                this, pyCandidate->text(), pyCandidate->candidateIndex());
        }
    }
    candidateList->setSelectionKey(selectionKeys_);
    if (!candidateList->empty()) {
        candidateList->setGlobalCursorIndex(0);
    }
    inputContext->inputPanel().setCandidateList(std::move(candidateList));
    inputContext->updatePreedit();
    inputContext->updateUserInterface(UserInterfaceComponent::InputPanel);
}

void PinyinEngine::resetForgetCandidate(InputContext *inputContext) const {
    auto *state = inputContext->propertyFor(&factory_);
    state->forgetCandidateList_.reset();
    if (state->mode_ == PinyinMode::ForgetCandidate) {
        state->mode_ = PinyinMode::Normal;
    }
}

void PinyinEngine::forgetCandidate(InputContext *inputContext, size_t index) {
    auto *state = inputContext->propertyFor(&factory_);

    const std::string currentInput = state->context_.userInput();
    auto savedContextWords = state->context_.contextWordsWithPinyin();

    if (index < state->context_.candidatesToCursor().size()) {
        const auto &sentence = state->context_.candidatesToCursor()[index];
        // If this is a word, remove it from user dict.
        if (sentence.size() == 1) {
            auto py = state->context_.candidateFullPinyin(sentence);
            state->context_.ime()->dict()->removeWord(
                libime::PinyinDictionary::UserDict, py, sentence.toString());
        }
        state->context_.ime()->forgetPersonalWord(sentence.toString());
        pendingForgottenWords_.push_back(sentence.toString());
        for (const auto &word : sentence.sentence()) {
            state->context_.ime()->model()->history().forget(word->word());
            state->context_.ime()->forgetPersonalWord(word->word());
            pendingForgottenWords_.push_back(word->word());
        }
        dirtyPersonalCommits_++;
    }
    resetForgetCandidate(inputContext);
    doReset(inputContext);
    if (!savedContextWords.empty()) {
        state->context_.setContextWordsWithPinyin(savedContextWords);
    }

    state->context_.type(currentInput);
    updateUI(inputContext);
}

void PinyinEngine::forgetWordByText(InputContext *inputContext,
                                    const std::string &word) {
    if (!inputContext || !ime_ || word.empty()) {
        return;
    }
    auto *state = inputContext->propertyFor(&factory_);
    ime_->dict()->removeWordByText(libime::PinyinDictionary::UserDict, word);
    ime_->forgetPersonalWord(word);
    ime_->model()->history().forget(word);
    pendingForgottenWords_.push_back(word);
    dirtyPersonalCommits_++;
    if (state->context_.empty() && state->predictWords_.has_value()) {
        updatePredict(inputContext);
    } else if (!state->context_.empty()) {
        const std::string currentInput = state->context_.userInput();
        auto savedContextWords = state->context_.contextWordsWithPinyin();
        doReset(inputContext);
        if (!savedContextWords.empty()) {
            state->context_.setContextWordsWithPinyin(savedContextWords);
        }
        state->context_.type(currentInput);
        updateUI(inputContext);
    }
}

void PinyinEngine::saveCustomPhrase() {
    instance_->eventDispatcher().scheduleWithContext(watch(), [this]() {
        StandardPaths::global().safeSave(
            StandardPathsType::PkgData, "pinyin/customphrase", [this](int fd) {
                OFDStreamBuf buffer(fd);
                std::ostream out(&buffer);
                try {
                    customPhrase_.save(out);
                    return static_cast<bool>(out.flush());
                } catch (const std::exception &e) {
                    PINYIN_ERROR()
                        << "Failed to save custom phrase: " << e.what();
                    return false;
                }
            });
    });
}

void PinyinEngine::pinCustomPhrase(InputContext *inputContext,
                                   const std::string &customPhrase) {
    auto *state = inputContext->propertyFor(&factory_);
    auto &context = state->context_;
    // Precompute some values.
    const auto selectedLength = context.selectedLength();
    const auto pyLength = context.cursor() > selectedLength
                              ? context.cursor() - selectedLength
                              : std::string::npos;
    const auto py = context.userInput().substr(selectedLength, pyLength);
    customPhrase_.pinPhrase(py, customPhrase);

    updateUI(inputContext);
    saveCustomPhrase();
}

void PinyinEngine::deleteCustomPhrase(InputContext *inputContext,
                                      const std::string &customPhrase) {
    auto *state = inputContext->propertyFor(&factory_);
    auto &context = state->context_;
    // Precompute some values.
    const auto selectedLength = context.selectedLength();
    const auto pyLength = context.cursor() > selectedLength
                              ? context.cursor() - selectedLength
                              : std::string::npos;
    const auto py = context.userInput().substr(selectedLength, pyLength);
    customPhrase_.removePhrase(py, customPhrase);

    updateUI(inputContext);
    saveCustomPhrase();
}

bool PinyinEngine::handleStrokeFilter(
    KeyEvent &event, const std::shared_future<uint32_t> &keyChr) {
    auto *inputContext = event.inputContext();
    auto candidateList = inputContext->inputPanel().candidateList();
    auto *state = inputContext->propertyFor(&factory_);
    auto *pinyinTabbed = currentPinyinTabbed(inputContext);

    // Any candidate list without PinyinTabbedCandidateList will not be able to
    // enter stroke filter mode.
    if (!pinyinTabbed) {
        return false;
    }

    // Stroke relies on PinyinHelper.
    if (!pinyinhelper()) {
        return false;
    }

    // Only available in normal mode.
    if (state->mode_ != PinyinMode::Normal) {
        return false;
    }

    if (!pinyinTabbed->inStrokeFilterMode()) {
        assert(candidateList);
        if (!candidateList->empty() && candidateList->toBulk() &&
            event.key().checkKeyList(*config_.selectByStroke)) {
            pinyinTabbed->setStrokeFilterMode();
            updateFilter(inputContext);
            handleNextPage(event);

            event.filterAndAccept();
            return true;
        }
        return false;
    }

    // If we are still not in stroke filter mode, return.
    if (!pinyinTabbed->inStrokeFilterMode()) {
        return false;
    }

    event.filterAndAccept();
    // A special case that allow prev page to quit stroke filtering.
    if ((pinyinTabbed->strokeBuffer().empty() &&
         event.key().checkKeyList(*config_.prevPage))) {
        auto candidateList = inputContext->inputPanel().candidateList();
        if (candidateList && candidateList->toPageable() &&
            candidateList->toPageable()->currentPage() <= 1) {
            pinyinTabbed->resetStrokeFilterMode();
            return true;
        }
    }

    if (handleCandidateList(event, keyChr)) {
        return true;
    }
    // Skip all key combination.
    if (event.key().states().testAny(KeyState::SimpleMask)) {
        return true;
    }

    if (event.key().check(FcitxKey_Escape)) {
        pinyinTabbed->resetStrokeFilterMode();
        return true;
    }
    if (event.key().check(FcitxKey_BackSpace)) {
        // Do backspace is stroke is not empty.
        if (!pinyinTabbed->popStroke()) {
            // Exit stroke mode when stroke buffer is empty.
            updateUI(inputContext);
        }
        return true;
    }
    // if it gonna commit something
    auto c = keyChr.get();
    if (!c) {
        return true;
    }

    if (event.key().check(FcitxKey_h) || event.key().check(FcitxKey_p) ||
        event.key().check(FcitxKey_s) || event.key().check(FcitxKey_n) ||
        event.key().check(FcitxKey_z)) {
        static const std::unordered_map<FcitxKeySym, char> strokeMap{
            {FcitxKey_h, '1'},
            {FcitxKey_s, '2'},
            {FcitxKey_p, '3'},
            {FcitxKey_n, '4'},
            {FcitxKey_z, '5'}};
        if (auto iter = strokeMap.find(event.key().sym());
            iter != strokeMap.end()) {
            pinyinTabbed->pushStroke(iter->second);
        }
    }

    return true;
}

bool PinyinEngine::handleForgetCandidate(KeyEvent &event) {
    auto *inputContext = event.inputContext();
    auto candidateList = inputContext->inputPanel().candidateList();
    auto *state = inputContext->propertyFor(&factory_);
    if (state->mode_ == PinyinMode::Normal) {
        if (!state->predictWords_ && candidateList && !candidateList->empty() &&
            candidateList->toBulk() &&
            event.key().checkKeyList(*config_.forgetWord)) {
            resetForgetCandidate(inputContext);
            state->forgetCandidateList_ = std::move(candidateList);
            state->mode_ = PinyinMode::ForgetCandidate;
            updateForgetCandidate(inputContext);
            event.filterAndAccept();
            return true;
        }
        return false;
    }

    if (state->mode_ != PinyinMode::ForgetCandidate) {
        return false;
    }

    event.filterAndAccept();
    // Skip all key combination.
    if (event.key().states().testAny(KeyState::SimpleMask)) {
        return true;
    }

    if (event.key().check(FcitxKey_Escape)) {
        resetForgetCandidate(inputContext);
        updateUI(inputContext);
        return true;
    }
    return true;
}

bool PinyinEngine::handlePunc(KeyEvent &event,
                              const std::shared_future<uint32_t> &keyChr) {
    auto *inputContext = event.inputContext();
    auto candidateList = inputContext->inputPanel().candidateList();
    auto *state = inputContext->propertyFor(&factory_);
    if (event.filtered()) {
        return false;
    }
    // if it gonna commit something
    auto c = keyChr.get();
    if (event.key().hasModifier() || !c) {
        // Handle quick phrase with modifier
        if (event.key().check(*config_.quickphraseKey) && quickphrase()) {
            quickphrase()->call<IQuickPhrase::trigger>(inputContext, "", "", "",
                                                       "", Key());
            event.filterAndAccept();
            return true;
        }
        return false;
    }
    if (candidateList && !candidateList->empty()) {
        int idx = std::max(candidateList->cursorIndex(), 0);
        candidateList->candidate(idx).select(inputContext);
    }

    // We can't emit punctuation right now, since it's not yet fully selected.
    // There is an option to split the current input, however, it may not be
    // sane to do so based on the partial input and cursor location. E.g.
    // current input is n|i hao, and you press ",". Candidate will be filtered
    // until "ni", instead of "n". which means you are not inserting "," between
    // n & i. Thus, let's just make it select the default candidate.
    // Also, it can not work with punctuation candidate, or type punc in pair.
    if (!state->context_.empty()) {
        event.filterAndAccept();
        return true;
    }
    // It's a key not handled by engine, just clear the word context.
    // Need to do after candidate selection, so the context is properly reset.
    resetPredict(inputContext);
    state->context_.clearContextWords();
    state->predictionExposure_ = {};
    state->shortcutExposure_ = {};
    state->awaitingPostCommitBackspace_ = false;
    state->lastCommitRecord_ = {};
    state->lastCommitEpochMs_ = 0;
    state->selectedPrediction_ = {};
    state->lastHabitCommit_ = 0;
    state->lastLivingCommitId_ = 0;
    state->livingClauseWords_.clear();
    state->preCommitSuffix_.clear();
    ime_->personalProfile().habits().breakSequence();
    auto &profile = ime_->personalProfile();
    if ((c == '.' || c == '!' || c == '?' || c == ',') && shouldLearn(inputContext) &&
        *config_.learning && ime_->adaptiveCandidateLearning() && profile.habits().options().livingModel) {
        profile.living().finishClause(profile.livingContext());
    } else {
        profile.living().breakSequence();
    }

    std::string punc;
    std::string puncAfter;
    // skip key pad
    if (c && !event.key().isKeyPad()) {
        auto candidates =
            punctuation()->call<IPunctuation::getPunctuationCandidates>("zh_CN",
                                                                        c);
        auto pushResult = punctuation()->call<IPunctuation::pushPunctuationV2>(
            "zh_CN", inputContext, c);
        if (candidates.size() == 1) {
            std::tie(punc, puncAfter) = pushResult;
        } else if (candidates.size() > 1) {
            updatePuncCandidate(inputContext, utf8::UCS4ToUTF8(c), candidates);
            event.filterAndAccept();
            return true;
        }
    }
    if (!event.isVirtual() && event.key().check(*config_.quickphraseKey) &&
        quickphrase()) {
        auto keyString = utf8::UCS4ToUTF8(c);
        // s is punc or key
        auto output = !punc.empty() ? (punc + puncAfter) : keyString;
        // alt is key or empty
        auto altOutput = !punc.empty() ? keyString : "";
        // if no punc: key -> key (s = key, alt = empty)
        // if there's punc: key -> punc, return -> key (s = punc, alt =
        // key)
        std::string text;
        if (!output.empty()) {
            if (!altOutput.empty()) {
                text = _("Press {} for {} and Return for {}", keyString, output,
                         altOutput);
            } else {
                text = _("Press {} for {}", keyString, output);
            }
        }
        quickphrase()->call<IQuickPhrase::trigger>(
            inputContext, text, "", output, altOutput, *config_.quickphraseKey);
        event.filterAndAccept();
        return true;
    }
    if (!punc.empty()) {
        event.filterAndAccept();
        auto paired = punc + puncAfter;
        if (inputContext->capabilityFlags().test(
                CapabilityFlag::CommitStringWithCursor)) {
            if (size_t length = utf8::lengthValidated(punc);
                length != 0 && length != utf8::INVALID_LENGTH) {
                inputContext->commitStringWithCursor(paired, length);
            } else {
                inputContext->commitString(paired);
            }
        } else {
            inputContext->commitString(paired);
            if (size_t length = utf8::lengthValidated(puncAfter);
                length != 0 && length != utf8::INVALID_LENGTH) {
                for (size_t i = 0; i < length; i++) {
                    inputContext->forwardKey(Key(FcitxKey_Left));
                }
            }
        }
    }
    state->lastIsPunc_ = true;
    return false;
}

bool PinyinEngine::handleCompose(KeyEvent &event) {
    auto *inputContext = event.inputContext();
    auto *state = inputContext->propertyFor(&factory_);
    if (event.key().states().testAny(
            KeyStates{KeyState::Ctrl, KeyState::Super}) ||
        state->mode_ != PinyinMode::Normal) {
        return false;
    }
    auto candidateList = inputContext->inputPanel().candidateList();
    if (event.filtered()) {
        return false;
    }
    auto compose =
        instance_->processComposeString(inputContext, event.key().sym());
    if (!compose) {
        // invalid compose or in the middle of compose.
        event.filterAndAccept();
        return true;
    }
    // Handle the key just like punc select.
    if (!compose->empty()) {
        // Reset predict in case we are in predict.
        resetPredict(inputContext);
        // punc like auto selection.
        auto candidateList = inputContext->inputPanel().candidateList();
        if (candidateList && !candidateList->empty()) {
            candidateList->candidate(0).select(inputContext);
        }
        resetPredict(inputContext);
        state->context_.clearContextWords();
        state->predictionExposure_ = {};
        state->shortcutExposure_ = {};
        state->awaitingPostCommitBackspace_ = false;
        state->lastCommitRecord_ = {};
        state->lastCommitEpochMs_ = 0;
        state->selectedPrediction_ = {};
        state->lastHabitCommit_ = 0;
        state->lastLivingCommitId_ = 0;
        state->livingClauseWords_.clear();
        state->preCommitSuffix_.clear();
        ime_->personalProfile().habits().breakSequence();
        ime_->personalProfile().living().breakSequence();
        inputContext->commitString(*compose);
        event.filterAndAccept();
        return true;
    }
    return false;
}

void PinyinEngine::resetPredict(InputContext *inputContext) {
    auto *state = inputContext->propertyFor(&factory_);
    if (!state->predictWords_) {
        return;
    }
    state->predictWords_.reset();
    inputContext->inputPanel().reset();
    inputContext->updatePreedit();
    inputContext->updateUserInterface(UserInterfaceComponent::InputPanel);
}

void PinyinEngine::keyEvent(const InputMethodEntry &entry, KeyEvent &event) {
    FCITX_UNUSED(entry);
    PINYIN_DEBUG() << "Pinyin receive key: " << event.key() << " "
                   << event.isRelease();
    auto *inputContext = event.inputContext();
    auto *state = inputContext->propertyFor(&factory_);
    state->context_.setSensitiveField(inputContext->capabilityFlags().testAny(
        CapabilityFlag::PasswordOrSensitive));

    std::shared_future<uint32_t> keyChr =
        std::async(std::launch::deferred, [sym = event.key().sym()] {
            return Key::keySymToUnicode(sym);
        }).share();
    std::shared_future<std::string> keyStr =
        std::async(std::launch::deferred, [&keyChr] {
            return utf8::UCS4ToUTF8(keyChr.get());
        }).share();

    // 2nd/3rd selection is allowed to be modifier only, handle them before we
    // skip the release.
    if (handle2nd3rdSelection(event)) {
        return;
    }

    // by pass all key release
    if (event.isRelease()) {
        return;
    }

    std::optional<libime::PinyinTapHint> tapHint = std::move(pendingTapHint_);
    pendingTapHint_.reset();

    // Expire post-commit backspace window once any non-Backspace key is pressed.
    if (!event.key().isModifier() && !event.key().check(FcitxKey_BackSpace)) {
        state->awaitingPostCommitBackspace_ = false;
    }

    // Small hack to debug tabbed candidate on desktop.
#if 0
    KeyList list;
    list.push_back(Key(FcitxKey_1, KeyState::Alt));
    list.push_back(Key(FcitxKey_2, KeyState::Alt));
    list.push_back(Key(FcitxKey_3, KeyState::Alt));
    list.push_back(Key(FcitxKey_4, KeyState::Alt));
    list.push_back(Key(FcitxKey_5, KeyState::Alt));
    list.push_back(Key(FcitxKey_6, KeyState::Alt));
    if (auto candidateList = inputContext->inputPanel().candidateList()) {
        if (auto *tabbed = candidateList->toTabbed()) {
            auto actions = tabbed->tabActions();
            if (auto idx = event.key().keyListIndex(list); idx >= 0 && idx < actions.size()) {
                tabbed->triggerTabAction(actions[idx].id());
                event.filterAndAccept();
                return;
            }
        }
    }
#endif

    if (handlePuncCandidate(event)) {
        return;
    }

    // and by pass all modifier
    if (event.key().isModifier()) {
        return;
    }

    if (handleCloudpinyinTrigger(event)) {
        return;
    }

    auto candidateList = inputContext->inputPanel().candidateList();
    bool lastIsPunc = state->lastIsPunc_;
    state->lastIsPunc_ = false;

    if (handleStrokeFilter(event, keyChr)) {
        return;
    }

    if (handleCompose(event)) {
        return;
    }

    // handle number key selection and prev/next page/candidate.
    if (handleCandidateList(event, keyChr)) {
        return;
    }

    if (handleForgetCandidate(event)) {
        return;
    }

    // Tap-to-Revert: immediate Backspace right after a multi-char or corrected
    // commit restores original raw pinyin for one-tap re-selection (even while
    // post-commit predictions are visible!).
    if (state->context_.empty() && event.key().check(FcitxKey_BackSpace) &&
        tryTapToRevert(inputContext, state)) {
        event.filterAndAccept();
        return;
    }

    // In prediction, as long as it's not candidate selection, clear, then
    // fallback
    // to remaining operation.
    if (state->predictWords_) {
        // Keep the actual prediction ranks during ordinary composition. A
        // later manual match is a prediction hit, not a rejected suggestion.
        if (event.key().isSimple() && keyChr.get() >= 'a' && keyChr.get() <= 'z') {
            captureDisplayed(inputContext, state->predictionExposure_);
        } else {
            state->predictionExposure_ = {};
        }
        resetPredict(inputContext);
        if (event.key().check(FcitxKey_Escape) ||
            (event.key().check(FcitxKey_BackSpace) &&
             (*config_.backspaceBehaviorOnPrediction ==
                  BackspaceBehaviorOnPrediction::OnlyClearCandidates ||
              (*config_.backspaceBehaviorOnPrediction ==
                   BackspaceBehaviorOnPrediction::
                       BackspaceWhenNotUsingOnScreenKeyboard &&
               event.isVirtual()))) ||
            event.key().check(FcitxKey_Delete)) {
            event.filterAndAccept();
            return;
        }
    }

    auto checkSp = [this, &keyChr](const KeyEvent &event, PinyinState *state) {
        auto shuangpinProfile = ime_->shuangpinProfile();
        if (!state->context_.useShuangpin() || !shuangpinProfile ||
            !event.key().isSimple()) {
            return false;
        }
        // event.key().isSimple() make sure the return value is within range of
        // char.
        char chr = keyChr.get();
        return (!state->context_.empty() &&
                shuangpinProfile->validInput().contains(chr)) ||
               (state->context_.empty() &&
                shuangpinProfile->validInitial().contains(chr));
    };

    if (!event.key().hasModifier() && quickphrase() &&
        !quickphraseTriggerRegex_.empty() && !keyStr.get().empty() &&
        state->context_.selectedLength() == 0 &&
        state->context_.size() <= 48 &&
        state->context_.cursor() == state->context_.size()) {
        bool shouldCheckQuickphraseRegex = true;
        if (quickphraseTriggerNeedsNonAlpha_) {
            auto isAsciiAlpha = [](unsigned char c) {
                return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z');
            };
            const auto &keyS = keyStr.get();
            const auto &curInput = state->context_.userInput();
            if (std::ranges::all_of(keyS, isAsciiAlpha) &&
                std::ranges::all_of(curInput, isAsciiAlpha)) {
                shouldCheckQuickphraseRegex = false;
            }
        }
        if (shouldCheckQuickphraseRegex) {
            std::string text =
                stringutils::concat(state->context_.userInput(), keyStr.get());
            for (const auto &reg : quickphraseTriggerRegex_) {
                if (std::regex_search(text, reg,
                                      std::regex_constants::match_default)) {
                    // Keep the current state before reset.
                    const std::string origin = state->context_.userInput();
                    doReset(inputContext);
                    quickphrase()->call<IQuickPhrase::trigger>(
                        inputContext, "", "", "", "", Key());
                    quickphrase()
                        ->call<IQuickPhrase::setBufferWithRestoreCallback>(
                            inputContext, text, origin,
                            [this](InputContext *ic,
                                   const std::string &origin) {
                                if (this->instance()->inputMethodEngine(ic) ==
                                    this) {
                                    auto *state = ic->propertyFor(&factory_);
                                    doReset(ic);
                                    state->context_.type(origin);
                                    updateUI(ic);
                                }
                            });
                    event.filterAndAccept();
                    return;
                }
            }
        }
    }

    if (event.key().isLAZ() || event.key().isUAZ() ||
        (event.key().check(FcitxKey_apostrophe) && !state->context_.empty()) ||
        checkSp(event, state)) {
        // first v, use it to trigger quickphrase
        if (*config_.useVAsQuickphrase && quickphrase() &&
            state->context_.empty()) {
            const bool isSp = state->context_.useShuangpin();
            if ((event.key().check(FcitxKey_v) && !isSp) ||
                (event.key().check(FcitxKey_V) && isSp)) {
                const std::string leadingString =
                    Key::keySymToUTF8(event.key().sym());

                quickphrase()->call<IQuickPhrase::trigger>(
                    inputContext, "", leadingString, "", "",
                    Key(FcitxKey_None));
                event.filterAndAccept();
                return;
            }
        }
        event.filterAndAccept();
        const bool typed =
            tapHint
                ? state->context_.typeWithTapHint(keyStr.get(), *tapHint)
                : state->context_.type(keyStr.get());
        if (!typed) {
            return;
        }
        state->lastTypeEpochMs_ = static_cast<uint64_t>(
            std::chrono::duration_cast<std::chrono::milliseconds>(
                std::chrono::steady_clock::now().time_since_epoch())
                .count());
    } else if (!state->context_.empty()) {
        // key to handle when it is not empty.
        if (event.key().check(FcitxKey_BackSpace)) {
            if (*config_.useBackSpaceToUnselect &&
                state->context_.selectedLength()) {
                state->context_.cancel();
            } else {
                state->context_.backspace();
            }
            event.filterAndAccept();
        } else if (event.key().check(FcitxKey_Delete) ||
                   event.key().check(FcitxKey_KP_Delete)) {
            state->context_.del();
            event.filterAndAccept();
        } else if (event.key().check(FcitxKey_BackSpace, KeyState::Ctrl)) {
            if (state->context_.cursor() == state->context_.selectedLength()) {
                state->context_.cancel();
            }
            auto cursor = state->context_.pinyinBeforeCursor();
            if (cursor >= 0) {
                state->context_.erase(cursor, state->context_.cursor());
            }
            event.filterAndAccept();
        } else if (event.key().check(FcitxKey_Delete, KeyState::Ctrl) ||
                   event.key().check(FcitxKey_KP_Delete, KeyState::Ctrl)) {
            auto cursor = state->context_.pinyinAfterCursor();
            if (cursor >= 0 &&
                static_cast<size_t>(cursor) <= state->context_.size()) {
                state->context_.erase(state->context_.cursor(), cursor);
            }
            event.filterAndAccept();
        } else if (event.key().check(FcitxKey_Home) ||
                   event.key().check(FcitxKey_KP_Home)) {
            state->context_.setCursor(state->context_.selectedLength());
            event.filterAndAccept();
        } else if (event.key().check(FcitxKey_End) ||
                   event.key().check(FcitxKey_KP_End)) {
            state->context_.setCursor(state->context_.size());
            event.filterAndAccept();
        } else if (event.key().check(FcitxKey_Left) ||
                   event.key().check(FcitxKey_KP_Left)) {
            if (state->context_.cursor() == state->context_.selectedLength()) {
                state->context_.cancel();
            }
            auto cursor = state->context_.cursor();
            if (cursor > 0) {
                state->context_.setCursor(cursor - 1);
            }
            event.filterAndAccept();
        } else if (event.key().check(FcitxKey_Right) ||
                   event.key().check(FcitxKey_KP_Right)) {
            auto cursor = state->context_.cursor();
            if (cursor < state->context_.size()) {
                state->context_.setCursor(cursor + 1);
            }
            event.filterAndAccept();
        } else if (event.key().check(FcitxKey_Left, KeyState::Ctrl) ||
                   event.key().check(FcitxKey_KP_Left, KeyState::Ctrl)) {
            if (state->context_.cursor() == state->context_.selectedLength()) {
                state->context_.cancel();
            }
            auto cursor = state->context_.pinyinBeforeCursor();
            if (cursor >= 0) {
                state->context_.setCursor(cursor);
            }
            event.filterAndAccept();
        } else if (event.key().check(FcitxKey_Right, KeyState::Ctrl) ||
                   event.key().check(FcitxKey_KP_Right, KeyState::Ctrl)) {
            auto cursor = state->context_.pinyinAfterCursor();
            if (cursor >= 0 &&
                static_cast<size_t>(cursor) <= state->context_.size()) {
                state->context_.setCursor(cursor);
            }
            event.filterAndAccept();
        } else if (event.key().check(FcitxKey_Escape)) {
            state->context_.clear();
            event.filterAndAccept();
        } else if (event.key().checkKeyList(*config_.commitRawInput)) {
            auto rawCommit = preeditCommitString(inputContext);
            if (!rawCommit.empty() && shouldLearn(inputContext) &&
                ime_->adaptiveCandidateLearning()) {
                ime_->personalProfile().observeMixedWord(rawCommit);
                dirtyPersonalCommits_++;
            }
            inputContext->commitString(rawCommit);
            state->context_.clear();
            state->context_.clearContextWords();
            state->predictionExposure_ = {};
            state->shortcutExposure_ = {};
            state->awaitingPostCommitBackspace_ = false;
            state->lastCommitRecord_ = {};
            state->lastCommitEpochMs_ = 0;
            state->selectedPrediction_ = {};
            state->lastHabitCommit_ = 0;
            state->lastLivingCommitId_ = 0;
            state->livingClauseWords_.clear();
            state->preCommitSuffix_.clear();
            ime_->personalProfile().habits().breakSequence();
            ime_->personalProfile().living().breakSequence();
            event.filterAndAccept();
        } else if (auto maybeIdx =
                       selectCharFromCandidateIndex(event.key(), config_)) {
            do {
                if (!candidateList || candidateList->empty() ||
                    candidateList->cursorIndex() < 0) {
                    break;
                }
                auto idx = maybeIdx.value();
                const auto &candidate =
                    candidateList->candidate(candidateList->cursorIndex());
                auto str = candidate.text().toStringForCommit();
                // Validate string and length.
                auto len = utf8::lengthValidated(str);
                if (len == utf8::INVALID_LENGTH || len == 0) {
                    break;
                }
                if (idx < 0) {
                    idx = len - 1;
                }
                if (static_cast<size_t>(idx) >= len) {
                    break;
                }
                // Get idx-th char.
                const std::string_view chr =
                    std::next(utf8::MakeUTF8CharRange(str).begin(), idx).view();
                auto segmentLength =
                    state->context_.size() - state->context_.selectedLength();
                const auto *pyCandidate =
                    dynamic_cast<const PinyinCandidateWord *>(&candidate);
                if (pyCandidate) {
                    const auto &contextCandidates =
                        state->context_.candidatesToCursor();
                    if (static_cast<size_t>(pyCandidate->candidateIndex()) <
                        contextCandidates.size()) {
                        const auto candidateSegmentLength =
                            state->context_.candidateSelectLength(
                                pyCandidate->candidateIndex());
                        segmentLength =
                            std::min(segmentLength, candidateSegmentLength);
                    }
                }
                state->context_.selectCustom(segmentLength, chr);
                event.filterAndAccept();
            } while (false);
        }
    } else if (event.key().check(FcitxKey_BackSpace)) {
        handlePostCommitUnlearn(inputContext, state);
        if (lastIsPunc) {
            const std::string &puncStr =
                punctuation()->call<IPunctuation::cancelLast>("zh_CN",
                                                              inputContext);
            if (!puncStr.empty()) {
                // forward the original key is the best choice.
                state->cancelLastEvent_ = instance()->eventLoop().addTimeEvent(
                    CLOCK_MONOTONIC, now(CLOCK_MONOTONIC) + 3000, 1,
                    [this, ref = inputContext->watch(),
                     puncStr = puncStr](EventSourceTime *, uint64_t) {
                        if (auto *inputContext = ref.get()) {
                            inputContext->commitString(puncStr);
                            auto *state = inputContext->propertyFor(&factory_);
                            state->cancelLastEvent_.reset();
                        }
                        return true;
                    });
                event.filter();
                return;
            }
        }
    }
    if (handlePunc(event, keyChr)) {
        return;
    }

    if (event.filtered() && event.accepted()) {
        updateUI(inputContext);
    }
}

void PinyinEngine::setSubConfig(const std::string &path,
                                const RawConfig &config) {
    FCITX_UNUSED(config);
    if (path == "dictmanager") {
        loadExtraDict();
    } else if (path == "clearuserdict") {
        ime_->dict()->clear(libime::PinyinDictionary::UserDict);
        saveLearningData();
    } else if (path == "clearalldict") {
        ime_->dict()->clear(libime::PinyinDictionary::UserDict);
        ime_->model()->history().clear();
        ime_->clearPersonalProfile();
        lastCommittedOpenerEcho_.clear();
        pendingClearAllLearning_ = true;
        saveLearningData();
    } else if (path == "customphrase") {
        loadCustomPhrase();
    }
}

void PinyinEngine::reset(const InputMethodEntry & /*entry*/,
                         InputContextEvent &event) {
    // Punctuation resets composition too, but only an editor reset ends the topic.
    ime_->personalProfile().living().endSession();
    lastCommittedOpenerEcho_.clear();
    auto *inputContext = event.inputContext();
    doReset(inputContext);
}

void PinyinEngine::doReset(InputContext *inputContext) const {
    pendingTapHint_.reset();
    auto *state = inputContext->propertyFor(&factory_);
    resetForgetCandidate(inputContext);
    state->mode_ = PinyinMode::Normal;
    state->context_.clear();
    state->context_.clearContextWords();
    state->context_.clearBacktrackState();
    state->predictWords_.reset();
    state->predictionExposure_ = {};
    state->shortcutExposure_ = {};
    state->selectedPrediction_ = {};
    state->lastHabitCommit_ = 0;
    state->lastLivingCommitId_ = 0;
    state->livingClauseWords_.clear();
    state->preCommitSuffix_.clear();
    state->cancelLastEvent_.reset();
    state->lastIsPunc_ = false;
    state->lastTypeEpochMs_ = 0;
    ime_->personalProfile().habits().breakSequence();
    ime_->personalProfile().living().breakSequence();
    inputContext->inputPanel().reset();
    inputContext->updatePreedit();
    inputContext->updateUserInterface(UserInterfaceComponent::InputPanel);
    // state->lastIsPunc_ = false;

    state->keyReleased_ = -1;
    state->keyReleasedIndex_ = -2;
    state->awaitingPostCommitBackspace_ = false;
    state->lastCommitEpochMs_ = 0;
    state->lastCommitRecord_ = {};
    state->lastUnlearnedWord_.clear();
    state->lastUnlearnedEpochMs_ = 0;
    instance_->resetCompose(inputContext);
}

void PinyinEngine::save() {
    safeSaveAsIni(config_, "conf/pinyin.conf");
    saveLearningData();
}

bool PinyinEngine::saveLearningData() {
    const auto &standardPath = StandardPaths::global();
    const bool savedDict = standardPath.safeSave(
        StandardPathsType::PkgData, "pinyin/user.dict", [this](int fd) {
            OFDStreamBuf buffer(fd);
            std::ostream out(&buffer);
            try {
                ime_->dict()->save(libime::PinyinDictionary::UserDict, out,
                                   libime::PinyinDictFormat::Binary);
                return static_cast<bool>(out.flush());
            } catch (const std::exception &e) {
                PINYIN_ERROR() << "Failed to save pinyin dict: " << e.what();
                return false;
            }
        });
    const bool savedHistory = standardPath.safeSave(
        StandardPathsType::PkgData, "pinyin/user.history", [this](int fd) {
            OFDStreamBuf buffer(fd);
            std::ostream out(&buffer);
            try {
                ime_->model()->save(out);
                return static_cast<bool>(out.flush());
            } catch (const std::exception &e) {
                PINYIN_ERROR() << "Failed to save pinyin history: " << e.what();
                return false;
            }
        });
    ime_->personalProfile().userTwin().consolidateIdle();
    const bool savedPersonal = standardPath.safeSave(
        StandardPathsType::PkgData, "pinyin/user.personal", [this](int fd) {
            OFDStreamBuf buffer(fd);
            std::ostream out(&buffer);
            try {
                ime_->savePersonalProfile(out);
                return static_cast<bool>(out.flush());
            } catch (const std::exception &e) {
                PINYIN_ERROR() << "Failed to save pinyin personal profile: "
                               << e.what();
                return false;
            }
        });
    const bool savedLiving = standardPath.safeSave(
        StandardPathsType::PkgData, "pinyin/user.living", [this](int fd) {
            OFDStreamBuf buffer(fd);
            std::ostream out(&buffer);
            try {
                return ime_->personalProfile().living().saveUserState(out);
            } catch (const std::exception &e) {
                PINYIN_ERROR() << "Failed to save pinyin living state: "
                               << e.what();
                return false;
            }
        });
    if (!savedDict || !savedHistory || !savedPersonal || !savedLiving) {
        // Retry all three files even for a dashboard action with no commits.
        dirtyPersonalCommits_ = 1;
        lastPersonalSaveSec_ = 0;
        return false;
    }
    dirtyPersonalCommits_ = 0;
    lastPersonalSaveSec_ = static_cast<uint64_t>(
        std::chrono::duration_cast<std::chrono::seconds>(
            std::chrono::steady_clock::now().time_since_epoch())
            .count());
    return true;
}

std::string PinyinEngine::subMode(const InputMethodEntry &entry,
                                  InputContext &inputContext) {
    FCITX_UNUSED(inputContext);
    if (entry.uniqueName() == "shuangpin" && *config_.showShuangpinMode &&
        *config_.shuangpinProfile != ShuangpinProfileEnum::Custom) {
        return ShuangpinProfileEnumI18NAnnotation::toString(
            *config_.shuangpinProfile);
    }
    return {};
}

const Configuration *PinyinEngine::getConfig() const { return &config_; }

const Configuration *
PinyinEngine::getConfigForInputMethod(const InputMethodEntry &entry) const {
    // Hide shuangpin options.
    if (entry.uniqueName() == "pinyin") {
        return &pyConfig_;
    }
    return &config_;
}

void PinyinEngine::invokeActionImpl(const InputMethodEntry &entry,
                                    InvokeActionEvent &event) {
    auto *inputContext = event.inputContext();
    auto *state = inputContext->propertyFor(&factory_);
    auto &context = state->context_;
    auto &inputPanel = inputContext->inputPanel();
    if (event.cursor() < 0 ||
        event.action() != InvokeActionEvent::Action::LeftClick ||
        !inputContext->capabilityFlags().test(CapabilityFlag::Preedit)) {
        InputMethodEngineV3::invokeActionImpl(entry, event);
        return;
    }
    auto [clientPreedit, _] = this->preedit(inputContext);

    auto preedit = clientPreedit.toString();
    size_t cursor = event.cursor();
    if (inputPanel.clientPreedit().toString() != clientPreedit.toString() ||
        inputPanel.clientPreedit().cursor() != clientPreedit.cursor() ||
        cursor > utf8::length(preedit)) {
        InputMethodEngineV3::invokeActionImpl(entry, event);
        return;
    }

    event.filter();

    auto preeditWithCursor = context.preeditWithCursor();
    auto selectedSentence = context.selectedSentence();
    // The logic here need to match ::preedit()
    switch (*config_.preeditMode) {
    case PreeditMode::No:
        break;
    case PreeditMode::ComposingPinyin:
        if (utf8::length(selectedSentence) > cursor) {
            // If cursor is with in selected sentence range, cancel until cursor
            // is covered.
            do {
                context.cancel();
            } while (utf8::length(context.selectedSentence()) > cursor);
            context.setCursor(context.selectedLength());
        } else {
            // If cursor is with in the pinyin range, move to the left most and
            // then move it around. This is a easy way to cover Shuangpin and
            // Preedit Mode difference. setCursor should be cheap operation if
            // it does not cancel any selection.
            context.setCursor(context.selectedLength());
            while (context.cursor() < context.size()) {
                auto [preeditText, preeditCursor] = context.preeditWithCursor();
                if (utf8::length(preeditText.begin(),
                                 preeditText.begin() + preeditCursor) <
                    cursor) {
                    state->context_.setCursor(context.cursor() + 1);
                } else {
                    break;
                }
            }
            auto [preeditText, preeditCursor] = context.preeditWithCursor();
            if (utf8::length(preeditText.begin(),
                             preeditText.begin() + preeditCursor) > cursor) {
                state->context_.setCursor(context.cursor() - 1);
            }
        }
        break;
    case PreeditMode::CommitPreview:
        if (utf8::length(selectedSentence) > cursor) {
            do {
                context.cancel();
            } while (utf8::length(context.selectedSentence()) > cursor);
        }
        break;
    }
    updateUI(inputContext);
}

void PinyinEngine::cloudPinyinSelected(InputContext *inputContext,
                                       const std::string &selected,
                                       const std::string &word) {
    auto *state = inputContext->propertyFor(&factory_);
    auto result = matchCloudPinyin(state->context_, selected, word);
    if (result.has_value()) {
        // if pinyin is not valid, it may throw
        try {
            // If somehow all segments are consumed by matchCloudPinyin.
            // Though it's quite unlikely, but we should still handle it.
            if (!result->word.empty() && !result->fullPinyin.empty()) {
                auto encodedPinyin =
                    libime::PinyinEncoder::encodeFullPinyinWithFlags(
                        result->fullPinyin, libime::PinyinFuzzyFlag::VE_UE);
                PINYIN_DEBUG() << "Cloud pinyin saves word: " << result->word
                               << " " << result->fullPinyin;
                result->context.push_back(libime::HistoryBigram::WordWithCode{
                    std::string(result->word),
                    std::string(encodedPinyin.data(), encodedPinyin.size())});
            }
            if (shouldLearn(inputContext)) {
                if (!result->word.empty() && !result->fullPinyin.empty()) {
                    ime_->dict()->addWord(libime::PinyinDictionary::UserDict,
                                          result->fullPinyin, result->word);
                }
                ime_->model()->history().addWithCode(result->context);
                dirtyPersonalCommits_++;
            }
        } catch (const std::exception &e) {
            PINYIN_DEBUG() << "Failed to save cloudpinyin: " << e.what();
            result.reset();
        }
    }
    state->awaitingPostCommitBackspace_ = false;
    state->lastCommitRecord_ = {};
    state->lastCommitEpochMs_ = 0;
    state->selectedPrediction_ = {};
    state->lastHabitCommit_ = 0;
    state->lastLivingCommitId_ = 0;
    state->livingClauseWords_.clear();
    state->preCommitSuffix_.clear();
    state->context_.clear();
    inputContext->commitString(selected + word);
    inputContext->inputPanel().reset();
    if (result.has_value()) {
        if (*config_.keepCurrentContext) {
            state->context_.appendContextWordsWithPinyin(result->context);
        }
        if (*config_.predictionEnabled) {
            state->predictWords_ = std::move(result->context);
            updatePredict(inputContext);
        }
    } else {
        state->context_.clearContextWords();
        resetPredict(inputContext);
    }
    inputContext->updatePreedit();
    inputContext->updateUserInterface(UserInterfaceComponent::InputPanel);
}

} // namespace fcitx
