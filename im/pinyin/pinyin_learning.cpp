/*
 * SPDX-License-Identifier: LGPL-2.1-or-later
 */

#include "pinyin.h"
#include "pinyin_learning_internal.h"
#include "pinyincandidate.h"

#include "../../modules/cloudpinyin/cloudpinyin_public.h"
#include "config.h"
#include "customphrase.h"
#include "notifications_public.h"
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

namespace fcitx {

namespace learning_internal {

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

using Habit = libime::PinyinHabitMemory;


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

std::string surroundingBeforeCursor(InputContext *ic, size_t maxBytes) {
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
                             std::string_view fullSurrounding,
                             const std::vector<std::string> &livingClauseWords) {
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

} // namespace learning_internal

using namespace learning_internal;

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
    const bool livingActive = *config_.learning && profile.habits().options().livingModel &&
                              profile.living().isReady();
    libime::PinyinPrediction::blendHabitsScored(words, e, *config_.predictionSize,
                                               livingActive);
    if (livingActive && !state->livingClauseWords_.empty()) {
        libime::PinyinPrediction::blendContinuation(
            words, profile.living().predictContinuation(profile.livingContext(),
                                                        state->livingClauseWords_),
            *config_.predictionSize);
    }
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

void PinyinEngine::recordOpenerEcho(std::string_view text) {
    if (text.empty()) {
        return;
    }
    std::erase_if(recentOpenerEchoes_,
                  [text](const std::string &w) { return w == text; });
    recentOpenerEchoes_.emplace_back(text);
    constexpr size_t kMaxOpenerEchoHistory = 4;
    while (recentOpenerEchoes_.size() > kMaxOpenerEchoHistory) {
        recentOpenerEchoes_.pop_front();
    }
}

bool PinyinEngine::isOpenerEcho(std::string_view word) const {
    if (word.empty() || libime::PinyinPrediction::isInvalidTarget(word)) {
        return true;
    }
    for (const auto &recent : recentOpenerEchoes_) {
        if (recent == word) {
            return true;
        }
        if (recent.size() > word.size() && recent.ends_with(word)) {
            return true;
        }
    }
    return false;
}

void PinyinEngine::resetPredictionSession(InputContext *ic) {
    recentOpenerEchoes_.clear();
    if (!ic || instance_->inputMethodEngine(ic) != this) return;
    auto *state = ic->propertyFor(&factory_);
    resetPredict(ic);
    state->lastLivingCommitId_ = 0;
    state->livingClauseWords_.clear();
    state->context_.clearContextWords();
    state->predictionExposure_ = {};
    state->shortcutExposure_ = {};
    state->selectedPrediction_ = {};
}

void PinyinEngine::setActiveAppPackage(const std::string &pkgName) {
    if (!ime_) {
        return;
    }
    auto &personal = ime_->personalProfile();
    if (personal.activeApp() != pkgName) {
        resetPredictionSession(instance_->inputContextManager().lastFocusedInputContext());
    }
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
        recentOpenerEchoes_.clear();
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
    // Suppress immediate echo and suffix-overlap of recently committed
    // utterances so SmartOpeners proposes fresh next-turn openers.
    if (!recentOpenerEchoes_.empty()) {
        std::erase_if(suggestions, [&](const Habit::Suggestion &s) {
            return isOpenerEcho(s.word);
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
            if (w.empty() || isOpenerEcho(w) ||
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
    recordOpenerEcho(word);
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
                auto &priorWords = state->livingClauseWords_;
                seedLivingClause(priorWords, pw);
                state->lastLivingCommitId_ = personal.living().observeCommit(
                    personal.livingContext(), priorWords, word, {}, true);
                priorWords.push_back(word);
                trimLivingClause(priorWords);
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
        }
        resetPredictionSession(ic);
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
    } else if (action == "set_prediction_isolated" && !arg1.empty()) {
        mutated = personal.setPredictionIsolated(arg1, arg2 == "1");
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
    if (mutated && (action == "set_prediction_isolated" || action == "set_app_isolated") &&
        arg1 == personal.resolvedActiveApp()) {
        resetPredictionSession(instance_->inputContextManager().lastFocusedInputContext());
    }
    if (mutated && (action == "clear_all_learning" || action == "clear_app" ||
                    action == "clear_habits" ||
                    action == "merge_app" || action == "forget_word" ||
                    action == "forget_opener" || action == "forget_habit"))
        recentOpenerEchoes_.clear();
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

} // namespace fcitx
