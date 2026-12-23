/*
 * SPDX-License-Identifier: LGPL-2.1-or-later
 */
#ifndef _PINYIN_PINYIN_LEARNING_INTERNAL_H_
#define _PINYIN_PINYIN_LEARNING_INTERNAL_H_

#include <cstddef>
#include <string>
#include <string_view>
#include <vector>
#include <libime/core/historybigram.h>
#include <libime/pinyin/pinyinhabits.h>

namespace libime {
class LanguageModel;
class PinyinPersonalProfile;
class SentenceResult;
} // namespace libime

namespace fcitx {
class InputContext;

namespace learning_internal {

using Habit = libime::PinyinHabitMemory;

// Seed the clause once after resuming an editor. A temporary copy would
// discard the restored prefix as soon as the next word is committed.
inline void seedLivingClause(
    std::vector<std::string> &clause,
    const std::vector<libime::HistoryBigram::WordWithCode> &history) {
    if (!clause.empty()) return;
    for (const auto &[word, code] : history) {
        if (!word.empty()) clause.push_back(word);
    }
}

inline void trimLivingClause(std::vector<std::string> &clause) {
    constexpr size_t limit = 24;
    if (clause.size() > limit) {
        clause.erase(clause.begin(), clause.end() - limit);
    }
}

float staticCandidateSelfInfo(const libime::LanguageModel *lm,
                              const libime::SentenceResult *sent,
                              std::string_view text);
std::string preceding(const std::vector<libime::HistoryBigram::WordWithCode> &words);
Habit::Context withHistory(
    Habit::Context ctx,
    const std::vector<libime::HistoryBigram::WordWithCode> &words);
void captureDisplayed(InputContext *ic, Habit::Exposure &exposure);
std::string surroundingBeforeCursor(InputContext *ic, size_t maxBytes = 72);
Habit::Exposure recallHabits(
    libime::PinyinPersonalProfile &profile,
    const std::vector<libime::HistoryBigram::WordWithCode> &words,
    std::string_view input,
    std::string_view fullSurrounding = {},
    const std::vector<std::string> &livingClauseWords = {});

} // namespace learning_internal
} // namespace fcitx

#endif // _PINYIN_PINYIN_LEARNING_INTERNAL_H_
