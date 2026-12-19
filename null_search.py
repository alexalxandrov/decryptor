#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Run the complete LP17 search on the real transcription and shuffled controls.

Each trial gets an isolated copy of start.py and its own SQLite/checkpoint files.
Controls preserve the exact rune histogram and every separator/group position.
The empirical p-value compares the real run's maximum saved candidate score with
the maxima from complete, equal-budget randomized searches. It is descriptive:
with few controls its resolution is coarse, and it is valid only for the
declared search configuration and runtime budget.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import math
import random
import shutil
import sqlite3
import subprocess
import sys
from collections import Counter
from pathlib import Path

import start as lp


def randomized_transcription(raw_text: str, rng: random.Random) -> str:
    """Shuffle rune values while preserving rune counts and exact layout."""
    values, unknown = lp.parse_runes(raw_text)
    if unknown:
        raise ValueError("Исходная транскрипция содержит неизвестные символы.")
    shuffled = list(values)
    rng.shuffle(shuffled)
    iterator = iter(shuffled)
    out = []
    for char in raw_text:
        if char in lp.RUNE_TO_INDEX:
            out.append(lp.RUNE_ALPHABET[next(iterator)])
        else:
            out.append(char)
    return "".join(out)


def sha256_text(value: str) -> str:
    return hashlib.sha256(value.encode("utf-8")).hexdigest()


def write_json(path: Path, value: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_suffix(path.suffix + ".tmp")
    temp.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n",
                    encoding="utf-8")
    temp.replace(path)


def read_trial_max(run_dir: Path) -> dict:
    db_path = run_dir / "lp17_results.sqlite3"
    if not db_path.is_file():
        return {"max_score": None, "candidate_count": 0, "top_candidates": []}
    with sqlite3.connect(str(db_path)) as conn:
        row = conn.execute(
            "SELECT MAX(score), COUNT(*) FROM candidates"
        ).fetchone()
        top = conn.execute(
            "SELECT text, score, coverage, word_count, cipher_path "
            "FROM candidates ORDER BY score DESC LIMIT 10"
        ).fetchall()
    return {
        "max_score": float(row[0]) if row and row[0] is not None else None,
        "candidate_count": int(row[1] or 0) if row else 0,
        "top_candidates": [
            {
                "text": item[0],
                "score": float(item[1]),
                "coverage": float(item[2]),
                "word_count": int(item[3]),
                "cipher_path": item[4],
                "sha256": sha256_text(item[0]),
            }
            for item in top
        ],
    }


def run_trial(
    source_script: Path,
    source_root: Path,
    run_dir: Path,
    raw_text: str,
    hours: float,
    workers: int,
    beam_width: int,
    dictionary: Path | None,
) -> dict:
    run_dir.mkdir(parents=True, exist_ok=True)
    local_script = run_dir / "start.py"
    shutil.copy2(source_script, local_script)

    # Copy an optional language model so real and control trials load the
    # same model from the same relative location.
    for model_name in (lp.NGRAM_MODEL_NAME, lp.QUADGRAM_MODEL_NAME):
        model = source_root / model_name
        if model.is_file():
            shutil.copy2(model, run_dir / model_name)

    input_path = run_dir / "input.txt"
    input_path.write_text(raw_text, encoding="utf-8")
    command = [
        sys.executable, str(local_script),
        "--long-run-hours", str(hours),
        "--workers", str(workers),
        "--beam-width", str(beam_width),
        "--input", str(input_path),
    ]
    if dictionary is not None:
        local_dictionary = run_dir / dictionary.name
        shutil.copy2(dictionary, local_dictionary)
        command.extend(["--dictionary", str(local_dictionary)])

    log_path = run_dir / "run.log"
    timeout_seconds = hours * 3600.0 + 600.0
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    with log_path.open("w", encoding="utf-8") as log:
        try:
            completed = subprocess.run(
                command, cwd=run_dir, stdout=log, stderr=subprocess.STDOUT,
                timeout=timeout_seconds, check=False,
            )
        except subprocess.TimeoutExpired as exc:
            raise RuntimeError(
                f"Тайм-аут trial {run_dir.name}; см. {log_path}"
            ) from exc
    if completed.returncode != 0:
        tail = log_path.read_text(encoding="utf-8", errors="replace")[-4000:]
        raise RuntimeError(
            f"Поиск завершился с кодом {completed.returncode}. "
            f"Последние строки лога:\n{tail}"
        )
    result = read_trial_max(run_dir)
    result.update({
        "run": run_dir.name,
        "started_utc": started,
        "hours_budget": hours,
        "workers": workers,
        "beam_width": beam_width,
        "exit_code": completed.returncode,
        "log": str(log_path),
    })
    return result


def empirical_p_value(real_score: float, control_scores: list[float]) -> float:
    """One-sided Monte Carlo p-value with the standard +1 correction."""
    return (1 + sum(score >= real_score for score in control_scores)) / (
        len(control_scores) + 1
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="исходная транскрипция; по умолчанию встроенная LP17")
    parser.add_argument("--controls", type=int, default=10, help="число независимых рандомизированных запусков")
    parser.add_argument("--hours-per-run", type=float, default=0.25,
                        help="одинаковый бюджет времени для реального и каждого контрольного поиска")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--beam-width", type=int, default=40)
    parser.add_argument("--seed", type=int, default=17029)
    parser.add_argument("--dictionary", type=Path)
    parser.add_argument("--output", type=Path, default=Path("lp17_null_experiment"))
    args = parser.parse_args()

    if args.controls < 1 or args.controls > 1000:
        parser.error("--controls должен быть в диапазоне 1..1000")
    if not math.isfinite(args.hours_per_run) or args.hours_per_run <= 0:
        parser.error("--hours-per-run должен быть положительным конечным числом")
    if args.workers < 1 or args.workers > lp.MAX_WORKERS:
        parser.error(f"--workers должен быть в диапазоне 1..{lp.MAX_WORKERS}")
    if args.beam_width < 1 or args.beam_width > 1000:
        parser.error("--beam-width должен быть в диапазоне 1..1000")
    if args.dictionary is not None and not args.dictionary.is_file():
        parser.error(f"Словарь не найден: {args.dictionary}")

    source_root = Path(__file__).resolve().parent
    source_script = source_root / "start.py"
    raw_text = args.input.read_text(encoding="utf-8") if args.input else lp.PAGE17_DEFAULT
    values, unknown = lp.parse_runes(raw_text)
    if unknown or len(values) < 10:
        parser.error("Входная транскрипция должна содержать не менее 10 корректных рун.")
    output = args.output.resolve()
    if output.exists() and any(output.iterdir()):
        parser.error(f"Каталог результата уже существует и не пуст: {output}")
    output.mkdir(parents=True, exist_ok=True)

    manifest = {
        "experiment": "LP17 full-search randomized-transcription null model",
        "created_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "source_sha256": sha256_text(raw_text),
        "source_script_sha256": hashlib.sha256(source_script.read_bytes()).hexdigest(),
        "rune_count": len(values),
        "rune_histogram": {str(k): int(v) for k, v in sorted(Counter(values).items())},
        "group_lengths": list(lp.transcription_group_lengths(raw_text)),
        "controls_requested": args.controls,
        "hours_per_run": args.hours_per_run,
        "workers": args.workers,
        "beam_width": args.beam_width,
        "seed": args.seed,
        "null_model": (
            "Uniform shuffle of all rune values; exact rune histogram and every "
            "separator/layout position are preserved."
        ),
        "warning": (
            "This tests the complete implemented search under equal time budgets. "
            "It does not prove a plaintext; conclusions are conditional on this "
            "specific algorithm, scoring function, runtime, and null model."
        ),
        "trials": [],
    }
    manifest_path = output / "manifest.json"
    write_json(manifest_path, manifest)

    print("Запуск реального LP17 с нуля...", flush=True)
    real = run_trial(
        source_script, source_root, output / "real", raw_text,
        args.hours_per_run, args.workers, args.beam_width, args.dictionary,
    )
    manifest["real"] = real
    manifest["trials"].append(real)
    write_json(manifest_path, manifest)
    print(f"REAL max_score={real['max_score']} candidates={real['candidate_count']}", flush=True)

    for index in range(args.controls):
        rng = random.Random(args.seed + index)
        control_text = randomized_transcription(raw_text, rng)
        control_dir = output / f"control_{index + 1:03d}"
        print(f"Контроль {index + 1}/{args.controls}...", flush=True)
        result = run_trial(
            source_script, source_root, control_dir, control_text,
            args.hours_per_run, args.workers, args.beam_width, args.dictionary,
        )
        result["input_sha256"] = sha256_text(control_text)
        manifest["trials"].append(result)
        write_json(manifest_path, manifest)
        print(f"CONTROL {index + 1} max_score={result['max_score']} "
              f"candidates={result['candidate_count']}", flush=True)

    control_scores = [
        float(item["max_score"]) for item in manifest["trials"][1:]
        if item.get("max_score") is not None
    ]
    all_controls_valid = len(control_scores) == args.controls
    real_score = real.get("max_score")
    if real_score is not None and all_controls_valid:
        manifest["comparison"] = {
            "real_max_score": float(real_score),
            "control_max_scores": control_scores,
            "control_mean": sum(control_scores) / len(control_scores),
            "control_max": max(control_scores),
            "empirical_p": empirical_p_value(float(real_score), control_scores),
            "valid_controls": len(control_scores),
            "interpretation": (
                "Доля контрольных запусков с максимумом не ниже реального; "
                "оценка имеет грубое разрешение 1/(N+1)."
            ),
        }
    else:
        manifest["comparison"] = {
            "empirical_p": None,
            "valid_controls": len(control_scores),
            "error": "Недостаточно успешных запусков с сохранёнными кандидатами для сравнения.",
        }
    write_json(manifest_path, manifest)
    print(f"Отчёт: {manifest_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
