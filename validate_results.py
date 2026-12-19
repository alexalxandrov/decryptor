#!/usr/bin/env python3
"""Independent diagnostics for LP17 candidate files.

This tool does not decrypt LP17 and does not certify a candidate. Its
permutation test preserves each candidate's letter frequencies and tests
whether its letter order contains more English-like n-grams than shuffled
controls. It is not a full-search null model: it does not repeat the entire
key search on each randomized ciphertext.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import random
import re
import statistics
import sys
from collections import Counter
from pathlib import Path
from typing import Iterable

import start as lp


CANDIDATE_RE = re.compile(
    r"=== КАНДИДАТ \(A-Z\) ===\s*\n([A-Z]+)", re.MULTILINE
)
SCORE_RE = re.compile(r"Оценка эвристики:\s*([0-9.]+)")
COVERAGE_RE = re.compile(r"Покрытие словарём:\s*([0-9.]+)%")
WORDS_RE = re.compile(r"Распознано слов:\s*(\d+)")
CHAIN_RE = re.compile(r"Цепочка преобразований:\s*(.*)")
KEY_RE = re.compile(r"key=([ᚠ-᛿]+)")
PERIOD_RE = re.compile(r"period=(\d+)", re.IGNORECASE)


def read_candidate(path: Path) -> dict | None:
    raw = path.read_text(encoding="utf-8", errors="replace")
    match = CANDIDATE_RE.search(raw)
    if not match:
        return None
    text = match.group(1)
    chain_match = CHAIN_RE.search(raw)
    chain = chain_match.group(1).strip() if chain_match else ""
    period_match = PERIOD_RE.search(chain)
    key_match = KEY_RE.search(chain)
    score_match = SCORE_RE.search(raw)
    coverage_match = COVERAGE_RE.search(raw)
    words_match = WORDS_RE.search(raw)
    return {
        "file": str(path),
        "text": text,
        "sha256": hashlib.sha256(text.encode("ascii")).hexdigest(),
        "chain": chain,
        "period": int(period_match.group(1)) if period_match else None,
        "key": key_match.group(1) if key_match else None,
        "saved_score": float(score_match.group(1)) if score_match else None,
        "saved_coverage": float(coverage_match.group(1)) if coverage_match else None,
        "saved_words": int(words_match.group(1)) if words_match else None,
    }


def common_ngram_score(text: str) -> float:
    """Score based only on the repository's common bigram/trigram sets."""
    s = lp.letters_only(text)
    if len(s) < 3:
        return 0.0
    bigrams = sum(s[i:i + 2] in lp.COMMON_BIGRAMS for i in range(len(s) - 1))
    trigrams = sum(s[i:i + 3] in lp.COMMON_TRIGRAMS for i in range(len(s) - 2))
    bg = bigrams / (len(s) - 1)
    tg = trigrams / (len(s) - 2)
    return 100.0 * min(1.0, 0.45 * bg + 1.8 * tg)



def score_components(text: str) -> dict:
    """Expose the exact built-in score components for auditability."""
    clean = lp.letters_only(text)
    if not clean:
        return {
            "bigram_rate": 0.0, "trigram_rate": 0.0, "ngram_component": 0.0,
            "frequency_component": 0.0, "dictionary_coverage": 0.0,
            "base_score": 0.0, "model_score": None, "final_score_rebuilt": 0.0,
        }
    _segmented, coverage, _word_count = lp._word_segmentation(
        clean, lp._WORKER_WORDS, lp._WORKER_RANKS
    )
    bg = (sum(clean[i:i + 2] in lp.COMMON_BIGRAMS for i in range(len(clean) - 1))
          / max(1, len(clean) - 1))
    tg = (sum(clean[i:i + 3] in lp.COMMON_TRIGRAMS for i in range(len(clean) - 2))
          / max(1, len(clean) - 2))
    ngram = min(1.0, 0.45 * bg + 1.8 * tg)
    counts = [clean.count(ch) for ch in lp.LATIN]
    n = len(clean)
    chi = sum(
        (counts[i] - lp.LETTER_FREQ[ch] * n) ** 2
        / max(lp.LETTER_FREQ[ch] * n, 0.01)
        for i, ch in enumerate(lp.LATIN)
    )
    frequency = max(0.0, 1.0 - min(1.0, chi / max(55.0, n * 0.65)))
    base = 68.0 * ngram + 20.0 * coverage + 12.0 * frequency
    model = lp._ngram_score(clean)
    final = 0.35 * base + 0.65 * model if model is not None else base
    return {
        "bigram_rate": round(bg, 6),
        "trigram_rate": round(tg, 6),
        "ngram_component": round(ngram * 100.0, 4),
        "frequency_component": round(frequency * 100.0, 4),
        "dictionary_coverage": round(coverage * 100.0, 4),
        "base_score": round(base, 4),
        "model_score": None if model is None else round(float(model), 4),
        "final_score_rebuilt": round(final, 4),
    }


def model_score(text: str) -> float | None:
    value = lp._ngram_score(text)
    return None if value is None else float(value)


def permutation_test(text: str, iterations: int, rng: random.Random) -> dict:
    """One-sided conditional test against letter-order shuffles.

    The null preserves the exact monogram counts. Bonferroni correction is
    applied later across all candidate files in the analyzed batch.
    """
    clean = lp.letters_only(text)
    observed = common_ngram_score(clean)
    letters = list(clean)
    at_least = 0
    values = []
    for _ in range(max(1, iterations)):
        rng.shuffle(letters)
        score = common_ngram_score("".join(letters))
        values.append(score)
        if score >= observed:
            at_least += 1
    p_value = (at_least + 1) / (len(values) + 1)
    return {
        "ngram_order_score": round(observed, 4),
        "shuffle_mean": round(statistics.mean(values), 4),
        "shuffle_p95": round(sorted(values)[int(0.95 * (len(values) - 1))], 4),
        "permutation_p": round(p_value, 6),
    }


def analyze(paths: Iterable[Path], iterations: int, seed: int) -> dict:
    rng = random.Random(seed)
    candidates = [item for path in paths if (item := read_candidate(path))]
    # Collapse exact plaintext duplicates for candidate-family statistics,
    # while retaining the original file count in the report.
    unique = {}
    for item in candidates:
        unique.setdefault(item["sha256"], item)
    rows = []
    for item in unique.values():
        text = item["text"]
        score, segmented, coverage, word_count = lp.score_english(text)
        components = score_components(text)
        perm = permutation_test(text, iterations, rng)
        period = item["period"]
        rows.append({
            **{k: item[k] for k in ("file", "sha256", "period", "saved_score",
                                    "saved_coverage", "saved_words")},
            "length": len(text),
            "recomputed_score": round(score, 4),
            "recomputed_coverage": round(coverage * 100.0, 4),
            "recomputed_words": word_count,
            **components,
            "score_recalculation_delta": round(abs(float(score) - components["final_score_rebuilt"]), 6),
            "ngram_model_score": model_score(text),
            "mean_word_length": round(
                sum(len(token) for token in re.findall(r"\b[A-Z]+\b", segmented))
                / max(1, len(re.findall(r"\b[A-Z]+\b", segmented))), 3
            ),
            "short_word_share": round(
                sum(1 for token in re.findall(r"\b[A-Z]+\b", segmented)
                    if len(token) <= 2)
                / max(1, len(re.findall(r"\b[A-Z]+\b", segmented))), 4
            ),
            "key_reuse_ratio": round(len(text) / period, 3) if period else None,
            **perm,
        })
    n = max(1, len(rows))
    for row in rows:
        row["bonferroni_p"] = round(min(1.0, row["permutation_p"] * n), 6)
        row["long_key_warning"] = bool(
            row["key_reuse_ratio"] is not None and row["key_reuse_ratio"] < 3.0
        )
    rows.sort(key=lambda x: (
        x["ngram_model_score"] if x["ngram_model_score"] is not None
        else x["ngram_order_score"]
    ), reverse=True)
    periods = Counter(str(row["period"]) for row in rows if row["period"] is not None)
    return {
        "tool": "LP17 candidate diagnostics",
        "warning": (
            "Permutation p-values condition on each already-selected candidate. "
            "They do not account for the complete search procedure; Bonferroni "
            "only adjusts across the candidate files supplied here."
        ),
        "input_files": len(candidates),
        "unique_plaintexts": len(unique),
        "permutations_per_candidate": iterations,
        "seed": seed,
        "period_counts": dict(periods.most_common()),
        "candidates": rows,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate-dir", type=Path, default=Path("results"))
    parser.add_argument("--permutations", type=int, default=500)
    parser.add_argument("--seed", type=int, default=17029)
    parser.add_argument("--ngram-model", type=Path)
    parser.add_argument("--json-out", type=Path, default=Path("lp17_validation.json"))
    parser.add_argument("--csv-out", type=Path, default=Path("lp17_validation.csv"))
    args = parser.parse_args()
    if args.permutations < 1 or args.permutations > 100000:
        parser.error("--permutations must be between 1 and 100000")
    model_path = args.ngram_model
    if model_path is None:
        model_root = Path(lp.__file__).resolve().parent
        model_path = next(
            (candidate for candidate in (
                model_root / lp.NGRAM_MODEL_NAME,
                model_root / lp.QUADGRAM_MODEL_NAME,
            ) if candidate.is_file()),
            None,
        )
    if model_path is not None:
        lp._WORKER_NGRAM_MODEL = lp._load_ngram_model(str(model_path))
        if not lp._WORKER_NGRAM_MODEL:
            parser.error(f"Could not load n-gram model: {model_path}")
    if not args.candidate_dir.is_dir():
        parser.error(f"Candidate directory does not exist: {args.candidate_dir}")
    paths = sorted(args.candidate_dir.rglob("*.txt"))
    report = analyze(paths, args.permutations, args.seed)
    report["ngram_model_path"] = str(model_path) if model_path is not None else None
    args.json_out.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n",
                             encoding="utf-8")
    fields = [
        "file", "sha256", "period", "length", "saved_score",
        "recomputed_score", "saved_coverage", "recomputed_coverage",
        "saved_words", "recomputed_words", "bigram_rate", "trigram_rate",
        "ngram_component", "frequency_component", "dictionary_coverage",
        "base_score", "model_score", "final_score_rebuilt",
        "score_recalculation_delta", "ngram_model_score",
        "ngram_order_score", "shuffle_mean", "shuffle_p95",
        "permutation_p", "bonferroni_p", "mean_word_length",
        "short_word_share", "key_reuse_ratio", "long_key_warning",
    ]
    with args.csv_out.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(report["candidates"])
    print(f"Файлов: {report['input_files']}; уникальных текстов: {report['unique_plaintexts']}")
    print(f"JSON: {args.json_out}; CSV: {args.csv_out}")
    print("ВНИМАНИЕ: permutation p-value не является полной оценкой значимости "
          "после адаптивного криптопоиска.")
    for row in report["candidates"][:10]:
        print(
            f"{row['sha256'][:12]} period={row['period']} "
            f"ngram={row['ngram_order_score']:.2f} "
            f"p={row['permutation_p']:.4f} "
            f"p_adj={row['bonferroni_p']:.4f} "
            f"key_reuse={row['key_reuse_ratio']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
