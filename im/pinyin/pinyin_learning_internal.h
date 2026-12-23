/*
 * SPDX-License-Identifier: LGPL-2.1-or-later
 */
#ifndef _PINYIN_PINYIN_LEARNING_INTERNAL_H_
#define _PINYIN_PINYIN_LEARNING_INTERNAL_H_

#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <string>
#include <string_view>
#include <system_error>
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

struct HanziByteSpan {
    size_t start = 0;
    size_t len = 0;
};

inline bool isContiguousHanziCodePoint(uint32_t cp) {
    return (cp >= 0x4E00 && cp <= 0x9FFF) || (cp >= 0x3400 && cp <= 0x4DBF) ||
           (cp >= 0x20000 && cp <= 0x2A6DF) || (cp >= 0x2A700 && cp <= 0x2B73F) ||
           (cp >= 0x2B740 && cp <= 0x2B81F) || (cp >= 0x2B820 && cp <= 0x2CEAF);
}

// Extract strictly contiguous Hanzi codepoints immediately preceding
// `cursorBytePos` (up to `maxChars`). Any ASCII letter, digit, space, or
// punctuation breaks the run so mixed-script text like "写一个 Python 脚本"
// yields only "脚本" (never synthesizing a bogus "一个 -> 脚本" bigram), and
// "写一个 Python " yields empty context.
inline std::vector<HanziByteSpan>
extractTrailingContiguousHanzi(std::string_view text, size_t cursorBytePos,
                               size_t maxChars = 8) {
    std::vector<HanziByteSpan> run;
    if (text.empty() || cursorBytePos == 0 || maxChars == 0) {
        return run;
    }
    const size_t limit = std::min(cursorBytePos, text.size());
    run.reserve(maxChars);
    size_t pos = 0;
    while (pos < limit) {
        const auto b0 = static_cast<unsigned char>(text[pos]);
        uint32_t cp = 0;
        size_t len = 1;
        if ((b0 & 0x80U) == 0) {
            cp = b0;
            len = 1;
        } else if ((b0 & 0xE0U) == 0xC0U && pos + 2 <= limit) {
            cp = ((b0 & 0x1FU) << 6) |
                 (static_cast<unsigned char>(text[pos + 1]) & 0x3FU);
            len = 2;
        } else if ((b0 & 0xF0U) == 0xE0U && pos + 3 <= limit) {
            cp = ((b0 & 0x0FU) << 12) |
                 ((static_cast<unsigned char>(text[pos + 1]) & 0x3FU) << 6) |
                 (static_cast<unsigned char>(text[pos + 2]) & 0x3FU);
            len = 3;
        } else if ((b0 & 0xF8U) == 0xF0U && pos + 4 <= limit) {
            cp = ((b0 & 0x07U) << 18) |
                 ((static_cast<unsigned char>(text[pos + 1]) & 0x3FU) << 12) |
                 ((static_cast<unsigned char>(text[pos + 2]) & 0x3FU) << 6) |
                 (static_cast<unsigned char>(text[pos + 3]) & 0x3FU);
            len = 4;
        } else {
            run.clear();
            break;
        }
        if (isContiguousHanziCodePoint(cp)) {
            run.push_back({pos, len});
            if (run.size() > maxChars) {
                run.erase(run.begin());
            }
        } else {
            run.clear();
        }
        pos += len;
    }
    return run;
}

template <class LoadFn>
inline bool loadFileWithBackupAndQuarantine(
    const std::filesystem::path &primaryPath, bool &loadFailedOut,
    LoadFn &&loader) {
    loadFailedOut = false;
    if (primaryPath.empty()) {
        return true;
    }
    std::error_code ec;
    auto bakPath = primaryPath;
    bakPath += ".bak";
    auto corruptPath = primaryPath;
    corruptPath += ".corrupt";

    auto tryLoad = [&](const std::filesystem::path &p) -> bool {
        std::ifstream in(p, std::ios::binary);
        if (!in.is_open()) {
            return false;
        }
        try {
            return static_cast<bool>(loader(in));
        } catch (...) {
            return false;
        }
    };

    const bool hasPrimary = std::filesystem::is_regular_file(primaryPath, ec);
    const bool hasBak = std::filesystem::is_regular_file(bakPath, ec);
    if (!hasPrimary) {
        if (hasBak) {
            if (tryLoad(bakPath)) {
                return true;
            }
            loadFailedOut = true;
            return false;
        }
        return true;
    }
    if (tryLoad(primaryPath)) {
        return true;
    }
    // Primary exists but failed to load: quarantine damaged copy and attempt
    // automatic recovery from .bak without destroying the corrupt file.
    std::filesystem::copy_file(
        primaryPath, corruptPath,
        std::filesystem::copy_options::overwrite_existing, ec);
    if (hasBak && tryLoad(bakPath)) {
        return true;
    }
    loadFailedOut = true;
    return false;
}

inline void rotateBackupBeforeSave(const std::filesystem::path &primaryPath) {
    if (primaryPath.empty()) {
        return;
    }
    std::error_code ec;
    if (!std::filesystem::is_regular_file(primaryPath, ec)) {
        return;
    }
    const auto sz = std::filesystem::file_size(primaryPath, ec);
    if (ec || sz == 0) {
        return;
    }
    auto bakPath = primaryPath;
    bakPath += ".bak";
    auto tmpBakPath = primaryPath;
    tmpBakPath += ".bak.tmp";
    if (std::filesystem::copy_file(
            primaryPath, tmpBakPath,
            std::filesystem::copy_options::overwrite_existing, ec)) {
        std::filesystem::rename(tmpBakPath, bakPath, ec);
        if (ec) {
            std::filesystem::remove(tmpBakPath, ec);
        }
    }
}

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
