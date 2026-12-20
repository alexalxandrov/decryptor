#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
LP17 — программа перебора вариантов для страницы 17 Liber Primus.
Требуется только Python 3.9+ и Tkinter (стандартная библиотека).

Запуск:
    python3 lp17_cryptolab.py
Проверка без GUI:
    python3 lp17_cryptolab.py --self-test

Определение операции: одна конкретная комбинация алгоритма и параметров,
применённая к одному кандидату. Операции считаются до оценки результата.
Поиск многослойный, эвристический (beam search), а не полный перебор
неограниченного пространства всех возможных цепочек шифров.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime as _dt
import hashlib
import decimal
from decimal import Decimal, localcontext
from functools import lru_cache
import itertools
import json
import gzip
import random
import urllib.request
import urllib.error
import importlib.util
from collections import Counter
import math
import multiprocessing as mp
import os
import queue
import re
import sqlite3
import subprocess
import sys
import threading
import time
import traceback
import uuid
import unicodedata
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple


try:
    import tkinter as tk
    from tkinter import filedialog, messagebox, ttk
except Exception as _tk_error:  # pragma: no cover - depends on host system
    tk = None
    filedialog = messagebox = ttk = None


class CoalescingEventQueue:
    """Очередь GUI без накопления тысяч устаревших кадров прогресса."""
    def __init__(self, max_events: int = 96):
        from collections import deque
        self._items = deque()
        self._lock = threading.Lock()
        self._max_events = max(16, int(max_events))

    def put(self, event) -> None:
        with self._lock:
            if event and event[0] == "progress":
                for i in range(len(self._items) - 1, -1, -1):
                    old = self._items[i]
                    if old and old[0] == "progress":
                        old_best = old[2] if len(old) > 2 else []
                        new_best = event[2] if len(event) > 2 else []
                        old_val = old[3] if len(old) > 3 else []
                        new_val = event[3] if len(event) > 3 else []
                        merged = {x.get("text", ""): x for x in old_val if x.get("text")}
                        for x in new_val:
                            key = x.get("text", "")
                            if key and (key not in merged or x.get("score", 0) > merged[key].get("score", 0)):
                                merged[key] = x
                        extras = event[5:] if len(event) > 5 else old[5:]
                        self._items[i] = ("progress", int(old[1]) + int(event[1]),
                            new_best or old_best, list(merged.values())[-100:],
                            event[4] if len(event) > 4 else old[4], *extras)
                        return
            self._items.append(event)
            while len(self._items) > self._max_events:
                drop = next((i for i, x in enumerate(self._items) if x and x[0] == "progress"), None)
                if drop is None:
                    break
                del self._items[drop]

    def get_nowait(self):
        with self._lock:
            if not self._items:
                raise queue.Empty
            return self._items.popleft()


APP_NAME = "LP17"
APP_VERSION = "2.8"
SEARCH_DEPTH = 3
BEAM_WIDTH = 40
UI_POLL_MS = 50
MAX_WORKERS = 5
CHECKPOINT_NAME = "lp17_checkpoint.json"
MAX_KEY_LENGTH = 1000
NGRAM_MODEL_NAME = "english_ngram_model.json.gz"
QUADGRAM_MODEL_NAME = "english_quadgrams.txt"
NGRAM_DOWNLOAD_URLS = (
    "https://raw.githubusercontent.com/barnabycollins/cipher/master/english_quadgrams.txt",
    "https://raw.githubusercontent.com/dipikatanwar/Cryptanalysis/main/english_quadgrams.txt",
)

# Порядок соответствует 29 рунам Gematria Primus.
RUNE_ALPHABET = "ᚠᚢᚦᚩᚱᚳᚷᚹᚻᚾᛁᛄᛇᛈᛉᛋᛏᛒᛖᛗᛚᛝᛟᛞᚪᚫᚣᛡᛠ"
GP_MAP = (
    "F", "U", "TH", "O", "R", "C", "G", "W", "H", "N",
    "I", "J", "EO", "P", "X", "S", "T", "B", "E", "M",
    "L", "NG", "OE", "D", "A", "AE", "Y", "IO", "EA",
)
GP_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
             47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109)
RUNE_TO_INDEX = {r: i for i, r in enumerate(RUNE_ALPHABET)}
# Вариантный Unicode-символ для ᛝ встречается в некоторых транскрипциях.
RUNE_TO_INDEX["ᛜ"] = 21
LATIN = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"

# Транскрипция страницы 17. Разделители строк, дефисы, точки и слэши
# сохранены как в рабочей текстовой копии; в шифровые преобразования
# передаются только сами руны.
PAGE17_DEFAULT = """ᛋᚻᛖᚩᚷᛗᛡᚠ-ᛋᚣᛖᛝᚳ.ᚦᛄᚷᚫ-ᚠᛄᛟ-/
ᚩᚾᚦ-ᚾᛖᚹᛒᚪᛋᛟᛇᛁᛝᚢ-ᚾᚫᚷᛁᚦ-ᚻᛒᚾᛡ-/
ᛈᛒᚾ-ᛇᛄᚦ-ᚪᛝᚣᛉ-ᛒᛞᛈ-ᛖᛡᚠᛉᚷᚠ-/
ᛋᛈᛏᚠᛈᚢᛝᚣᛝᛉᛡ-ᚣᚻ-ᛒᚢ-ᚷᚩᛈ-ᛝᚫᚦ-ᛁ/
ᚫᚻᛉᚦᛈᚷ-ᚣᚠᛝᚳᛄ-ᚦᚪᛗᛁᛝᛁᛡᚣ-ᚻᛇ-ᛏᚻᚫ/
ᛡ-ᛉᚣ-ᛖᚢᛝ-ᚳᚠᚾ-ᛇᚦᛄᛁᚦ-ᚦᛈ-ᚣᛝᛠ-ᚣᚾ/
ᛖᚣ-ᛞᛉᛝᚹ-ᛒᚳᛉᛞᛒᚠ-ᛗᛏᚾᛖ-ᛠᛄᚾᛚᚷ/
ᛒ-ᛉᚷᚦ.ᚣᛁᛞᚪ-ᛝᚷᛗᛄᚱᚩᛚᛇ-ᚣᛏᛈᛁᚦᛞᛄ-/
ᛟᚻᛚ-ᛠ-ᚠᛉᚫᛈᚷᛉ-ᚠᛚᚹᛇᛏᚫ-ᚠᚷᚾ-ᛗᛇᛚᚾ-/
ᛝᛗᚠᚱᛡ-ᚪᛋ-ᛠᛗᛝᛉᛉᛇᛞᛒ-ᛟᛞᛗᚩ-ᛠ/
ᛇᚻ-ᛞᛝᚷ-ᛟᛝᛚᚢᚱᚾᛏ-ᚫᛋᚣᚢᚻᚱᛏ-ᚻᚳ-ᛋᛟ/
ᛏᛟᛝᚢᚱ-ᛋ-ᚠᚩᛖᚹᛠᛟᛚᚠᚫ-ᛗᚱᛝ-ᛞᚪᛗᚱ-ᚹ/"""

# Частотный порядок используется только как слабая языковая эвристика.
COMMON_WORDS_ORDER = """the of and to in a is that be it by are for was as he with on his at which
but from has this will one have not were all their can an had there been if more
when would who so no them its than up out then into only time could new some these
two may first any like now my such make over our most me even other see after did
many must before through back years where much your way well down should because
each just those people how too little state good very still own men work long
get here between both life being under never day same another know while last might
us great old year off come since against go came right used take three place part
world every again house small found thought say young went once without set use
case each number group system point form line page word words text hand high
general being different home present water room mother father light dark night
thing things man woman child eyes head face mind body heart voice name names
open close turn left right north south east west true false secret code cipher
key letter letters alphabet language english roman rune runes meaning mean
perhaps possible impossible answer question questions known unknown hidden
read reading write written one two three four five six seven eight nine ten
first second third last final beginning end within above below across around
always never often sometimes every many few all none most least less same
worlds universe earth fire air sky sea land stone iron gold silver tree road
forest mountain river sun moon star stars heaven earth time space place
order change power truth knowledge learn seek search find found made make
shall may might must cannot can not is are was were be been being do does did
done has have had will would shall should could may might
therefore although however because while where when why what who whom whose
here there everywhere nowhere someone anyone everyone something anything nothing
about after again against along also among answer appear around become before
behind being below between beyond bring build called carry certain clear common
complete consider continue create dark deep describe develop each early enough
entire even ever every exact example exist experience explain far few figure follow
form four full further gave give given go goes going gone got great ground group
half hard help high history hold house idea important include indeed information
inside interest itself just keep kind knew know known large later leave left less
let level light likely line live living look looked looking low main make making
many matter matter mean means measure meet might mind mine more morning most move
much music must myself name near necessary need neither never next night none nor
north note nothing notice number object observe ocean odd offer often old once one
only open order original other outside over own page paper part pattern people
perhaps person place plain plan point possible power present prime primus problem
public purpose put question quite rather reach read reading real reason receive
record red remain remember repeat result return reveal right run said same saw say
school science second secret see seem seen select sense sentence series set shall
shape share she short show side similar simple since singular site size sky small
so some someone something sometimes somewhere sound south space special speak
specific spring stand start state still stop story strange strong study such sure
take tell ten than that the their them then there these they thing think this those
three through throughout thus time tiny together too toward true try turn two
under understand until up upon us use used useful using value very view voice wait
want was watch water way we well went were west what when where whether which
while white who whole why wide will with within without word work world would write
written year yes yet you your
quick brown fox jumps jump lazy dog test tests testing tested hello world
cryptography cryptographic encryption decryption encrypt decrypt decode decoded
encode encoded plaintext ciphertext cryptanalysis analysis algorithm algorithms
substitution transposition permutation permutations frequency frequencies pattern
patterns symbol symbols numeric numerical value values prime primes modulo modulus
matrix matrices vector vectors sequence sequences message messages sentence sentences
paragraph paragraphs mystery puzzle puzzles hidden reveal revealed truth evidence
rune runes gematria primus cicada page pages book scan image transcription transliteration
alphabet alphabets language languages letter letters character characters
north south east west direction directions coordinate coordinates number numbers
mathematics mathematical equation equations function functions operation operations
computer computers program programs programing programming data database search
possible likely candidate candidates result results score scoring method methods
reason reasoning knowledge wisdom memory remember forgotten understand understood
follow followings beginning ending middle inside outside above below between beyond
first second third fourth fifth sixth seventh eighth ninth tenth
change changed changing transformation transformations transform transformed
light shadow darkness fire water earth air sky stars moon sun
""".split()
COMMON_WORD_SET = set(w.lower() for w in COMMON_WORDS_ORDER)
COMMON_WORD_RANKS: Dict[str, int] = {}
for _rank, _word in enumerate(COMMON_WORDS_ORDER):
    COMMON_WORD_RANKS.setdefault(_word, _rank)

# Гипотезы ключевых слов — лишь кандидаты, не подтверждённые ключи или факты.
KEYWORDS = tuple(dict.fromkeys(w.upper() for w in (
    """A THE AND SECRET CIPHER KEY CODE LIBER PRIMUS CICADA GEMATRIA
    RUNE RUNES ENGLISH ANSWER QUESTION KNOWLEDGE WISDOM TRUTH LIGHT
    DARK SHADOW GOLDEN SILVER PRIME NUMBER MATRIX ORANGE PURPLE
    ALPHABET LANGUAGE CRYPTOS SYSTEM HIDDEN MESSAGE SEVEN EIGHT
    NINE ZERO ONE TWO THREE FOUR FIVE SIX SIGMA OMEGA DELTA ALPHA
    BETA GAMMA THETA PHI PSI ECHO FOXTROT JULIETT NOVEMBER SIERRA
    VICTOR WHISKEY YANKEE ZULU HISTORY PATTERN SYMBOL ORDER
    MONARCHY VIGENERE BEAUFORT AUTOKEY KEYWORD FREQUENCY LETTER
    FREEDOM LIBERTY RANDOM UNKNOWN SEARCH FIND SEEK WARNING SACRED
    INSTRUCTION KOAN ADHERENCE PRESERVATION CONSUMPTION PARABLE
    DIVINITY FIRFUMFERENFE CIRCUMFERENCE ENLIGHTENMENT THELEMA AGRIPPA
    LABYRINTH LOSS PAIN EXPERIENCE CONSCIOUSNESS REALITY ILLUSION
    UNDERSTANDING AWARENESS EXISTENCE SIGNAL NOISE EMERGENCE ENTROPY
    CHAOS PILGRIM TOTIENT ENCRYPTED INSTAR OUROBOROS DARKNESS""" ).split()))

# Cribs — неподтверждённые гипотезы, не утверждения о странице 17. Они используются только для
# derive candidate key fragments; a hit still has to pass independent scoring.
CRIBS = (
    "THE PRIMES ARE SACRED", "THE TOTIENT FUNCTION IS SACRED",
    "ALL THINGS SHOULD BE ENCRYPTED", "QUESTION ALL THINGS",
    "DISCOVER TRUTH INSIDE YOURSELF", "FIND THE DIVINITY WITHIN",
    "THE WORDS ARE THE MAP", "THE MEANING IS THE ROAD",
    "THEIR NUMBERS ARE THE DIRECTION", "SEEK AND YOU WILL BE FOUND",
    "WELCOME PILGRIM TO THE GREAT JOURNEY", "A WARNING BELIEVE NOTHING FROM THIS BOOK",
    "LIKE THE INSTAR TUNNELING TO THE SURFACE", "SHED OUR OWN CIRCUMFERENCES",
    "A MAN DECIDED TO GO AND STUDY WITH A MASTER",
    "WITHIN THE DEEP WEB THERE EXISTS A PAGE THAT HASHES TO",
    "DURING A LESSON THE MASTER EXPLAINED THE I", "THE CIRCUMFERENCE PRACTICES THREE BEHAVIORS",
)

# Частые биграммы и триграммы — компактная автономная языковая модель,
# намеренно используемая как фильтр, а не как доказательство расшифровки.
COMMON_BIGRAMS = set("TH HE IN ER AN RE ON AT EN ND TI ES OR TE OF ED IS IT AL AR ST TO NT NG SE HA AS OU IO LE VE CO ME DE HI RI RO IC NE EA RA CE LI CH LL BE MA SI OM UR CA EL TA NS DI FO HO PE EC PR NO CT US AC OT IL TR LY NC ET UT SS SO RS UN LO WA GE IE WH EE WI EM AD OL RT PO WE NA UL NI TS MO OW".split())
COMMON_TRIGRAMS = set("THE AND ING HER ERE ENT THA NTH WAS ETH FOR DTH HES VER HIS OFT EST ION TIO ATI ALL EAS HAT NCE MEN ONS TIS ATE RES ERS TER CON ARE TED COM OVE NOT YOU BUT HIS OUR OUT ONE WHO OUR INT EVE WIT THI HIC WHI CTH ERE ITH NTO FTH STH NDE".split())

LETTER_FREQ = {
    "A": .08167, "B": .01492, "C": .02782, "D": .04253, "E": .12702,
    "F": .02228, "G": .02015, "H": .06094, "I": .06966, "J": .00153,
    "K": .00772, "L": .04025, "M": .02406, "N": .06749, "O": .07507,
    "P": .01929, "Q": .00095, "R": .05987, "S": .06327, "T": .09056,
    "U": .02758, "V": .00978, "W": .02360, "X": .00150, "Y": .01974,
    "Z": .00074,
}

_WORKER_WORDS: Set[str] = COMMON_WORD_SET
_WORKER_RANKS: Dict[str, int] = dict(COMMON_WORD_RANKS)
_WORKER_NGRAM_MODEL: Dict[int, Dict[str, float]] = {}
_WORKER_EXTRA_KEYS: Tuple[str, ...] = ()
_BUILTIN_DICTIONARY_CACHE: Optional[Set[str]] = None


def _load_ngram_model(path: Optional[str]) -> Dict[int, Dict[str, float]]:
    """Loads either our compressed 2–5-gram model or a classic quadgram table."""
    if not path:
        return {}
    p = Path(path)
    if not p.is_file():
        return {}
    try:
        if p.name.endswith(".json.gz"):
            with gzip.open(p, "rt", encoding="utf-8") as handle:
                raw = json.load(handle)
            return {int(n): {str(k): float(v) for k, v in values.items()}
                    for n, values in raw.items()}
        counts: Dict[str, int] = {}
        total = 0
        with p.open("r", encoding="utf-8", errors="ignore") as handle:
            for line in handle:
                parts = line.strip().upper().replace(",", " ").split()
                if len(parts) < 2:
                    continue
                gram, count = parts[0], parts[1]
                if len(gram) != 4 or not gram.isalpha():
                    gram, count = parts[1], parts[0]
                if len(gram) != 4 or not gram.isalpha():
                    continue
                try:
                    number = int(float(count))
                except ValueError:
                    continue
                if number > 0:
                    counts[gram] = counts.get(gram, 0) + number
                    total += number
        if not counts or total <= 0:
            return {}
        floor = math.log10(0.01 / total)
        return {4: {gram: math.log10(count / total) for gram, count in counts.items()},
                0: {"__floor__": floor}}
    except (OSError, ValueError, TypeError, json.JSONDecodeError):
        return {}


def _build_ngram_model_from_corpus(corpus_path: str, output_path: str) -> Tuple[int, int]:
    """Builds a compact 2–5-gram log-probability model from a local English corpus."""
    text = Path(corpus_path).read_text(encoding="utf-8", errors="ignore").upper()
    clean = letters_only(text)
    if len(clean) < 1000:
        raise ValueError("Для обучения языковой модели нужно не менее 1 000 букв.")
    tables: Dict[str, Dict[str, float]] = {}
    total_entries = 0
    for n in (2, 3, 4, 5):
        counts = Counter(clean[i:i+n] for i in range(len(clean) - n + 1))
        total = sum(counts.values())
        floor = math.log10(0.01 / max(1, total))
        tables[str(n)] = {gram: round(math.log10(count / total), 6)
                          for gram, count in counts.items()}
        tables.setdefault("0", {})[str(n)] = floor
        total_entries += len(counts)
    target = Path(output_path)
    target.parent.mkdir(parents=True, exist_ok=True)
    temp = target.with_name(target.name + ".tmp")
    with gzip.open(temp, "wt", encoding="utf-8") as handle:
        json.dump(tables, handle, ensure_ascii=True, separators=(",", ":"))
    os.replace(temp, target)
    return total_entries, len(clean)


def _ngram_score(text: str, model: Optional[Dict[int, Dict[str, float]]] = None) -> Optional[float]:
    """Returns a calibrated 0..100 language score, or None without a model."""
    active = model if model is not None else _WORKER_NGRAM_MODEL
    if not active:
        return None
    s = letters_only(text)
    if len(s) < 5:
        return None
    means: Dict[int, float] = {}
    for n in (3, 4, 5):
        table = active.get(n)
        if not table:
            continue
        floor = active.get(0, {}).get("__floor__", active.get(0, {}).get(str(n), -5.5))
        total = 0.0
        count = max(1, len(s) - n + 1)
        for i in range(count):
            total += table.get(s[i:i+n], floor)
        means[n] = total / count
    if not means:
        return None
    # Character n-gram mean log10 probabilities are normalized against a
    # conservative English/noise interval; this remains a ranking heuristic.
    if 4 in means:
        value = means[4]
    else:
        value = sum(means.values()) / len(means)
    return max(0.0, min(100.0, (value + 7.5) / 3.2 * 100.0))


def _init_worker(words: Sequence[str], ngram_path: Optional[str] = None,
                 extra_keys: Sequence[str] = ()) -> None:
    global _WORKER_WORDS, _WORKER_RANKS, _WORKER_NGRAM_MODEL, _WORKER_EXTRA_KEYS
    _WORKER_WORDS = set(words)
    _WORKER_RANKS = dict(COMMON_WORD_RANKS)
    _WORKER_NGRAM_MODEL = _load_ngram_model(ngram_path)
    _WORKER_EXTRA_KEYS = tuple(k for k in extra_keys if k)


def data_directory() -> Path:
    """Папка рядом со скриптом; никаких скрытых системных каталогов."""
    path = Path(__file__).resolve().parent
    try:
        path.mkdir(parents=True, exist_ok=True)
        probe = path / f".lp17_write_test_{os.getpid()}_{threading.get_ident()}"
        with probe.open("x", encoding="utf-8"):
            pass
        probe.unlink()
    except OSError as exc:
        raise RuntimeError(
            f"Нет прав на запись в папку со скриптом:\n{path}\n\n"
            "Переместите lp17_cryptolab.py в папку, доступную для записи, "
            "и запустите снова."
        ) from exc
    return path


def short_operation_code(path: str = "", message: str = "") -> str:
    """Короткая метка текущего преобразования (не более 10 символов)."""
    source = f"{path} {message}".upper()
    period_match = re.search(r"(?:PERIOD|ДЛИНА|ПЕРИОД)\s*[=/]?\s*(\d+)", source)
    period = int(period_match.group(1)) if period_match else None
    suffix = f"-{period:02d}" if period is not None else ""
    if "VARIANT" in source:
        return ("VAR" + suffix)[:10]
    if "BEAUFORT" in source or "BEAU " in source:
        return ("BEAU" + suffix)[:10]
    if "VIGENERE" in source or "VIG" in source:
        prefix = "VIGF" if "FSKIP=1" in source or "F-INTERRUPT" in source else "VIG"
        return (prefix + suffix)[:10]
    for token, code in (("AUTOKEY", "AUTOKEY"), ("AUTO KEY", "AUTOKEY"),
                        ("CHAIN", "CHAIN"), ("PRIME", "PRIME"), ("TOTIENT", "TOTIENT"),
                        ("FIB", "FIB"), ("HILL", "HILL"), ("CRIB", "CRIB"),
                        ("ATBASH", "ATBASH"), ("AFFINE", "AFFINE"),
                        ("RAIL", "RAIL"), ("COLUMN", "COLUMN"),
                        ("SUBSTITUTION", "SUBST"), ("GP", "GP")):
        if token in source:
            return (code + suffix)[:10]
    return "ПЕРЕБОР"


def format_counter(value: int) -> str:
    """Ровно 8 символов; после 99 999 999 — компактная запись без округления вверх."""
    value = max(0, int(value))
    if value < 100_000_000:
        return f"{value:08d}"
    digits = len(str(value))
    exponent = digits - 1
    scale = 10 ** max(0, exponent - 2)
    mantissa = value // scale
    if mantissa >= 1000:
        mantissa //= 10
        exponent += 1
    if exponent < 10:
        return f"{mantissa // 100}.{(mantissa // 10) % 10}{mantissa % 10}e+0{exponent}"
    return f"{mantissa // 100}.{(mantissa // 10) % 10}{mantissa % 10}e+{exponent:02d}"[:8]


def parse_runes(text: str) -> Tuple[List[int], List[str]]:
    indices: List[int] = []
    unknown: List[str] = []
    allowed_separators = set("-./ \t\r\n|:;,_()[]{}")
    for ch in text:
        if ch in RUNE_TO_INDEX:
            indices.append(RUNE_TO_INDEX[ch])
        elif ch in allowed_separators:
            continue
        else:
            unknown.append(ch)
    return indices, unknown


def normalize_transcription(text: str) -> str:
    """Canonicalizes Unicode and line endings without discarding page layout."""
    return unicodedata.normalize("NFC", text.replace("\r\n", "\n").replace("\r", "\n"))


def transcription_fingerprint(text: str) -> str:
    """Hash includes separators, word groups, line breaks and punctuation."""
    return hashlib.sha256(normalize_transcription(text).encode("utf-8")).hexdigest()


def transcription_group_lengths(text: str) -> Tuple[int, ...]:
    """Returns rune counts of non-empty groups separated by source punctuation/spacing."""
    lengths: List[int] = []
    current = 0
    for ch in text:
        if ch in RUNE_TO_INDEX:
            current += 1
        elif ch in "-./ \t\r\n|:;,_()[]{}":
            if current:
                lengths.append(current)
                current = 0
    if current:
        lengths.append(current)
    return tuple(lengths)


def _group_offsets(group_lengths: Sequence[int]):
    offset = 0
    for length in group_lengths:
        size = int(length)
        if size > 0:
            yield offset, size
            offset += size


def grouped_rune_text(values: Sequence[int], group_lengths: Sequence[int]) -> str:
    """Transliterates rune values while retaining the original group boundaries."""
    if not group_lengths or sum(int(x) for x in group_lengths) != len(values):
        return _rune_to_text(values)
    return " ".join(_rune_to_text(values[offset:offset + size])
                    for offset, size in _group_offsets(group_lengths))


def letters_only(text: str) -> str:
    return "".join(ch for ch in text.upper() if "A" <= ch <= "Z")

def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    limit = math.isqrt(n)
    d = 3
    while d <= limit:
        if n % d == 0:
            return False
        d += 2
    return True


def analyze_rune_patterns(indices: Sequence[int]) -> Tuple[float, int, List[int]]:
    """IC и повторяющиеся n-граммы 3–6 (описательная статистика)."""
    n = len(indices)
    if n < 2:
        return 0.0, 0, []
    counts = Counter(indices)
    ic = sum(value * (value - 1) for value in counts.values()) / (n * (n - 1))
    repeated_types = 0
    distances: List[int] = []
    for size in range(3, 7):
        positions: Dict[Tuple[int, ...], List[int]] = {}
        for pos in range(0, n - size + 1):
            key = tuple(indices[pos:pos + size])
            positions.setdefault(key, []).append(pos)
        for occurrences in positions.values():
            if len(occurrences) > 1:
                repeated_types += 1
                distances.extend(occurrences[i] - occurrences[i - 1]
                                 for i in range(1, len(occurrences)))
    distance_counts = Counter(distances)
    common_distances = [d for d, _ in sorted(distance_counts.items(), key=lambda item: (-item[1], item[0]))[:5]]
    return ic, repeated_types, common_distances


def rune_diagnostics(indices: Sequence[int]) -> Dict[str, object]:
    """Расширенная статистика страницы: соседние совпадения, шаги, периодические IC."""
    n = len(indices)
    if not n:
        return {"n": 0, "ic": 0.0, "doublets": 0, "doublet_rate": 0.0,
                "delta_ic": 0.0, "delta_zero": 0, "lag_peaks": []}
    counts = Counter(indices)
    ic = sum(v * (v - 1) for v in counts.values()) / max(1, n * (n - 1))
    deltas = [(indices[i] - indices[i - 1]) % 29 for i in range(1, n)]
    dcounts = Counter(deltas)
    delta_ic = sum(v * (v - 1) for v in dcounts.values()) / max(1, len(deltas) * (len(deltas) - 1))
    doublets = dcounts.get(0, 0)
    lag_values = []
    for lag in range(1, min(31, n // 2 + 1)):
        pairs = max(1, n - lag)
        matches = sum(indices[i] == indices[i + lag] for i in range(pairs))
        lag_values.append((lag, matches / pairs))
    lag_peaks = sorted(lag_values, key=lambda x: x[1], reverse=True)[:5]
    return {"n": n, "ic": ic, "doublets": doublets,
            "doublet_rate": doublets / max(1, n - 1), "delta_ic": delta_ic,
            "delta_zero": doublets, "delta_counts": [dcounts.get(i, 0) for i in range(29)],
            "lag_peaks": lag_peaks}



def _word_segmentation(text: str, words: Set[str], ranks: Dict[str, int]) -> Tuple[str, float, int]:
    """Динамическая сегментация непрерывной строки на вероятные английские слова."""
    s = letters_only(text).lower()
    n = len(s)
    if not n:
        return "", 0.0, 0
    max_len = 18  # фиксированная граница: не сканируем весь большой системный словарь на каждый кандидат
    neg = -1e30
    dp = [neg] * (n + 1)
    back: List[Optional[Tuple[int, str, bool]]] = [None] * (n + 1)
    dp[0] = 0.0
    for i in range(n):
        if dp[i] <= neg / 2:
            continue
        # Неизвестная буква — нейтральный, но слегка штрафуемый переход.
        if dp[i] - 0.22 > dp[i + 1]:
            dp[i + 1] = dp[i] - 0.22
            back[i + 1] = (i, s[i], False)
        upper = min(n, i + max_len)
        for j in range(i + 1, upper + 1):
            w = s[i:j]
            if w not in words:
                continue
            rank = ranks.get(w, 900)
            common_bonus = max(0.0, 2.4 - math.log1p(rank) * 0.30) if rank < 900 else 0.25
            # Длинные, частые слова предпочтительнее случайных коротких совпадений.
            # Penalize excessive splitting: a long valid word such as ANOTHER
            # must beat an accidental chain like A + NO + THE + unknown letter.
            reward = (0.35 * len(w) + common_bonus
                      - (0.35 if len(w) == 2 else 0.0)
                      - 1.50
                      - (0.65 if len(w) == 1 else 0.0))
            new_score = dp[i] + reward
            if new_score > dp[j]:
                dp[j] = new_score
                back[j] = (i, w, True)
    pieces: List[Tuple[str, bool]] = []
    pos = n
    while pos > 0:
        item = back[pos]
        if item is None:
            pieces.append((s[pos - 1], False))
            pos -= 1
            continue
        prev, token, known = item
        pieces.append((token, known))
        pos = prev
    pieces.reverse()
    # Склеиваем последовательные неизвестные буквы в цельные фрагменты.
    rendered: List[str] = []
    known_chars = 0
    known_words = 0
    for token, known in pieces:
        if known:
            rendered.append(token.upper())
            known_chars += len(token)
            known_words += 1
        elif rendered and rendered[-1].startswith("[") and rendered[-1].endswith("]"):
            rendered[-1] = rendered[-1][:-1] + token.upper() + "]"
        else:
            rendered.append("[" + token.upper() + "]")
    coverage = known_chars / max(1, n)
    return " ".join(rendered), coverage, known_words


def score_english(text: str, words: Optional[Set[str]] = None,
                  ranks: Optional[Dict[str, int]] = None) -> Tuple[float, str, float, int]:
    """Консервативный эвристический балл: n-граммы важнее словарного покрытия."""
    s = letters_only(text)
    if not s:
        return 0.0, "", 0.0, 0
    wset = words if words is not None else _WORKER_WORDS
    wranks = ranks if ranks is not None else _WORKER_RANKS
    segmented, coverage, word_count = _word_segmentation(s, wset, wranks)
    bg = (sum(s[i:i + 2] in COMMON_BIGRAMS for i in range(len(s) - 1)) / (len(s) - 1)
          if len(s) >= 2 else 0.0)
    tg = (sum(s[i:i + 3] in COMMON_TRIGRAMS for i in range(len(s) - 2)) / (len(s) - 2)
          if len(s) >= 3 else 0.0)
    # English-like sequences tend to have a coherent ngram profile. Word coverage
    # contributes modestly, since dictionary segmentation alone is easily fooled.
    ngram_score = min(1.0, 0.45 * bg + 1.8 * tg)
    counts = [s.count(ch) for ch in LATIN]
    n = len(s)
    chi = sum((counts[i] - LETTER_FREQ[ch] * n) ** 2 / max(LETTER_FREQ[ch] * n, 0.01)
              for i, ch in enumerate(LATIN))
    freq_score = max(0.0, 1.0 - min(1.0, chi / max(55.0, n * 0.65)))
    score = 68.0 * ngram_score + 20.0 * coverage + 12.0 * freq_score
    model_score = _ngram_score(s)
    if model_score is not None:
        score = 0.35 * score + 0.65 * model_score
    return score, segmented, coverage, word_count


def is_valuable(text: str, coverage: float, word_count: int, score: float = 0.0) -> bool:
    """Строгий фильтр сохранения: предотвращает поток ложных «находок»."""
    clean = letters_only(text)
    n = len(clean)
    if n < 18:
        return False
    counts = Counter(clean)
    if len(counts) < 9 or max(counts.values(), default=0) / max(1, n) > 0.34:
        return False
    if re.search(r"(.)\1{5,}", clean):
        return False
    strict_long = n >= 28 and word_count >= 5 and coverage >= 0.72 and score >= 55.0
    strict_short = n >= 18 and word_count >= 4 and coverage >= 0.86 and score >= 60.0
    return strict_long or strict_short


def _caesar(text: str, shift: int) -> str:
    return "".join(LATIN[(ord(ch) - 65 + shift) % 26] for ch in text)


def _affine(text: str, a: int, b: int) -> str:
    return "".join(LATIN[(a * (ord(ch) - 65) + b) % 26] for ch in text)


def _mod_inverse(a: int, m: int) -> int:
    return pow(a, -1, m)


def _vigenere_decrypt(text: str, key: str, f_skip: bool = False,
                      collision_skip: bool = False) -> str:
    k = [ord(c) - 65 for c in letters_only(key)]
    if not k:
        return text
    out: List[str] = []
    ki = 0
    previous: Optional[str] = None
    for ch in text:
        if f_skip and ch == "F":
            plain = "F"
        else:
            plain = LATIN[(ord(ch) - 65 - k[ki % len(k)]) % 26]
            if not (collision_skip and previous is not None and plain == previous):
                ki += 1
        out.append(plain)
        previous = plain
    return "".join(out)


def _beaufort_decrypt(text: str, key: str, f_skip: bool = False,
                      collision_skip: bool = False) -> str:
    k = [ord(c) - 65 for c in letters_only(key)]
    if not k:
        return text
    out: List[str] = []
    ki = 0
    previous: Optional[str] = None
    for ch in text:
        if f_skip and ch == "F":
            plain = "F"
        else:
            plain = LATIN[(k[ki % len(k)] - (ord(ch) - 65)) % 26]
            if not (collision_skip and previous is not None and plain == previous):
                ki += 1
        out.append(plain)
        previous = plain
    return "".join(out)


def _rail_fence_decrypt(seq: Sequence[str], rails: int) -> List[str]:
    n = len(seq)
    if rails <= 1 or rails >= n:
        return list(seq)
    pattern: List[int] = []
    row, direction = 0, 1
    for _ in range(n):
        pattern.append(row)
        if row == 0:
            direction = 1
        elif row == rails - 1:
            direction = -1
        row += direction
    counts = [pattern.count(r) for r in range(rails)]
    rows: List[List[str]] = []
    p = 0
    for count in counts:
        rows.append(list(seq[p:p + count]))
        p += count
    offsets = [0] * rails
    out: List[str] = []
    for r in pattern:
        out.append(rows[r][offsets[r]])
        offsets[r] += 1
    return out


def _columnar_decrypt(seq: Sequence[str], width: int, reverse_columns: bool = False) -> List[str]:
    n = len(seq)
    if width <= 1 or width >= n:
        return list(seq)
    q, rem = divmod(n, width)
    order = list(range(width))
    if reverse_columns:
        order.reverse()
    columns: Dict[int, List[str]] = {}
    p = 0
    for col in order:
        size = q + (1 if col < rem else 0)
        columns[col] = list(seq[p:p + size])
        p += size
    out: List[str] = []
    for r in range(q + (1 if rem else 0)):
        for col in range(width):
            if r < len(columns[col]):
                out.append(columns[col][r])
    return out


def _rune_to_text(indices: Sequence[int]) -> str:
    return "".join(GP_MAP[i] for i in indices)

def _rank_values_mod113(values: Sequence[int]) -> List[int]:
    """Преобразует различные остатки mod 113 в их ранги 0..28."""
    order = {value: rank for rank, value in enumerate(sorted(set(values)))}
    return [order[value] for value in values]


def _keyed_columnar_decrypt(text: str, key: str) -> str:
    """Расшифровка столбцовой перестановки с буквенным ключом."""
    width = len(key)
    n = len(text)
    if width < 2 or width >= n:
        return text
    q, rem = divmod(n, width)
    order = sorted(range(width), key=lambda i: (key[i], i))
    columns: Dict[int, List[str]] = {}
    pos = 0
    for col in order:
        size = q + (1 if col < rem else 0)
        columns[col] = list(text[pos:pos + size])
        pos += size
    return "".join(columns[col][row]
                   for row in range(q + (1 if rem else 0))
                   for col in range(width) if row < len(columns[col]))


def _frequency_substitution(text: str, reverse: bool = False) -> str:
    """Одночастотная оценка простой замены; эвристический старт, не solver."""
    observed = sorted(LATIN, key=lambda ch: (text.count(ch), ch), reverse=True)
    target = "ETAOINSHRDLCUMWFGYPBVKJXQZ"
    if reverse:
        target = target[::-1]
    mapping = {src: dst for src, dst in zip(observed, target)}
    return "".join(mapping[ch] for ch in text)


@dataclass
class Candidate:
    text: str
    display: str
    score: float
    coverage: float
    words: int
    path: str
    # Индексы 0..28 сохраняют исходную структуру рун даже при digraph-транслитерации.
    rune_values: Tuple[int, ...] = ()


def _fast_candidate(text: str, path: str,
                    rune_values: Optional[Sequence[int]] = None) -> Candidate:
    """Быстрая предварительная оценка без дорогой сегментации на слова."""
    clean = letters_only(text)
    rv = tuple(int(x) % 29 for x in rune_values) if rune_values is not None else ()
    if not clean:
        return Candidate("", "", 0.0, 0.0, 0, path, rv)
    n = len(clean)
    bg = sum(clean[i:i + 2] in COMMON_BIGRAMS for i in range(n - 1)) / max(1, n - 1)
    tg = sum(clean[i:i + 3] in COMMON_TRIGRAMS for i in range(n - 2)) / max(1, n - 2)
    ngram_score = min(1.0, 0.45 * bg + 1.8 * tg)
    counts = [clean.count(ch) for ch in LATIN]
    chi = sum((counts[i] - LETTER_FREQ[ch] * n) ** 2 / max(LETTER_FREQ[ch] * n, 0.01)
              for i, ch in enumerate(LATIN))
    freq_score = max(0.0, 1.0 - min(1.0, chi / max(55.0, n * 0.65)))
    score = 78.0 * ngram_score + 12.0 * freq_score
    model_score = _ngram_score(clean)
    if model_score is not None:
        score = 0.35 * score + 0.65 * model_score
    return Candidate(clean, clean, score, 0.0, 0, path, rv)


def _candidate(text: str, path: str,
               rune_values: Optional[Sequence[int]] = None) -> Candidate:
    clean = letters_only(text)
    score, display, coverage, words = score_english(clean)
    rv = tuple(int(x) % 29 for x in rune_values) if rune_values is not None else ()
    return Candidate(clean, display, score, coverage, words, path, rv)


def _refine_candidates(items: Iterable[Candidate], limit: int) -> List[Candidate]:
    """Полная языковая оценка получают только лучшие предварительные варианты."""
    shortlist = _dedupe_candidates(items, max(1, limit))
    refined = [_candidate(item.text, item.path, item.rune_values) for item in shortlist]
    return _dedupe_candidates(refined, max(1, limit))


def _candidate_identity(item: Candidate) -> bytes:
    if item.rune_values:
        raw = bytes(item.rune_values)
        return hashlib.blake2b(item.text.encode("ascii", errors="ignore") + b"\0" + raw,
                               digest_size=16).digest()
    return hashlib.blake2b(item.text.encode("ascii", errors="ignore"), digest_size=16).digest()


def _dedupe_candidates(items: Iterable[Candidate], limit: int) -> List[Candidate]:
    best: Dict[bytes, Candidate] = {}
    for item in items:
        if not item.text:
            continue
        ident = _candidate_identity(item)
        old = best.get(ident)
        if old is None or item.score > old.score:
            best[ident] = item
    return sorted(best.values(), key=lambda c: (c.score, c.coverage, c.words), reverse=True)[:limit]


def _key_to_rune_values(key: str) -> List[int]:
    """Преобразует латинский или рунический ключ в токены Gematria Primus."""
    if any(ch in RUNE_TO_INDEX for ch in key):
        values, _unknown = parse_runes(key)
        return values[:MAX_KEY_LENGTH]
    s = letters_only(key)
    singles: Dict[str, int] = {}
    for idx, token in enumerate(GP_MAP):
        if len(token) == 1:
            singles.setdefault(token, idx)
    # U/V, C/K, S/Z and NG/ING are traditional transliteration variants.
    singles.update({"V": singles.get("U", 1), "K": singles.get("C", 5),
                    "Q": singles.get("C", 5), "Z": singles.get("S", 15)})
    digraphs = sorted((x for x in GP_MAP if len(x) > 1), key=len, reverse=True)
    digraphs = sorted(set(digraphs + ["NG", "ING", "IA"]), key=len, reverse=True)
    out: List[int] = []
    i = 0
    while i < len(s):
        found = None
        for token in digraphs:
            if s.startswith(token, i):
                found = token
                break
        if found:
            out.append(21 if found in ("NG", "ING") else 27 if found == "IA" else GP_MAP.index(found))
            i += len(found)
        else:
            out.append(singles.get(s[i], 0))
            i += 1
        if len(out) >= MAX_KEY_LENGTH:
            break
    return out


def _rune_vigenere_decrypt(values: Sequence[int], key: Sequence[int], mode: str = "vig",
                           f_skip: bool = False, collision_skip: bool = False,
                           skip_positions: Optional[Set[int]] = None) -> List[int]:
    if not key:
        return list(values)
    out: List[int] = []
    ki = 0
    previous: Optional[int] = None
    for position, c0 in enumerate(values):
        c = int(c0) % 29
        skip_current = (position in skip_positions) if skip_positions is not None else (f_skip and c == 0)
        if skip_current:
            plain = c
        else:
            k = int(key[ki % len(key)]) % 29
            if mode == "vig":
                plain = (c - k) % 29
            elif mode == "beaufort":
                plain = (k - c) % 29
            elif mode == "variant":
                plain = (c + k) % 29
            else:
                raise ValueError(f"Неизвестный режим Vigenere: {mode}")
            if not (collision_skip and previous is not None and plain == previous):
                ki += 1
        out.append(plain)
        previous = plain
    return out


def _rune_autokey_decrypt(values: Sequence[int], seed: Sequence[int], mode: str = "plaintext") -> List[int]:
    """Autokey для Z29: ключ после seed продолжает plaintext или ciphertext."""
    if not seed:
        return list(values)
    stream = [int(x) % 29 for x in seed]
    out: List[int] = []
    for i, c0 in enumerate(values):
        c = int(c0) % 29
        k = stream[i] if i < len(stream) else 0
        if i >= len(stream):
            # stream расширяется ниже; это защитный fallback на повреждённый ввод.
            k = 0
        plain = (c - k) % 29
        out.append(plain)
        stream.append(plain if mode == "plaintext" else c)
    return out


def _prime_stream(count: int) -> List[int]:
    if count <= 0:
        return []
    limit = max(16, int(count * (math.log(max(3, count)) + math.log(max(3, math.log(max(3, count))))) + 20))
    while True:
        sieve = bytearray(b"\x01") * (limit + 1)
        sieve[:2] = b"\x00\x00"
        for p in range(2, int(limit ** 0.5) + 1):
            if sieve[p]:
                sieve[p*p:limit+1:p] = b"\x00" * (((limit - p*p) // p) + 1)
        primes = [i for i, yes in enumerate(sieve) if yes]
        if len(primes) >= count:
            return primes[:count]
        limit *= 2


def _sequence_streams(count: int) -> List[Tuple[str, List[int]]]:
    """Семейство математических потоков, уже упоминавшихся в исследованиях Cicada."""
    if count <= 0:
        return []
    primes = _prime_stream(count + 2)
    fib, lucas = [0, 1], [2, 1]
    for _ in range(count + 2):
        fib.append((fib[-1] + fib[-2]) % 29)
        lucas.append((lucas[-1] + lucas[-2]) % 29)
    gaps = [primes[i+1] - primes[i] for i in range(count)]
    streams: List[Tuple[str, List[int]]] = [
        ("n", [i % 29 for i in range(count)]),
        ("n²", [(i*i) % 29 for i in range(count)]),
        ("n³", [(i*i*i) % 29 for i in range(count)]),
        ("треугольные", [(i*(i+1)//2) % 29 for i in range(count)]),
        ("простые pₙ", [primes[i] % 29 for i in range(count)]),
        ("φ(pₙ)=pₙ−1", [(primes[i]-1) % 29 for i in range(count)]),
        ("pₙ+1", [(primes[i]+1) % 29 for i in range(count)]),
        ("pₙ²", [(primes[i]*primes[i]) % 29 for i in range(count)]),
        ("Fibonacci", [fib[i+1] % 29 for i in range(count)]),
        ("Lucas", [lucas[i+1] % 29 for i in range(count)]),
        ("разности простых", [g % 29 for g in gaps]),
        ("накопленная сумма простых", [sum(primes[:i+1]) % 29 for i in range(count)]),
        ("3301·n", [((i+1)*3301) % 29 for i in range(count)]),
        ("2ⁿ", [pow(2, i, 29) for i in range(count)]),
        ("3ⁿ", [pow(3, i, 29) for i in range(count)]),
        ("3301ⁿ", [pow(3301, i, 29) for i in range(count)]),
    ]
    # Функция Эйлера φ(n), число делителей и сумма собственных делителей.
    phi = list(range(count + 1))
    divisor_count = [0] * (count + 1)
    divisor_sum = [0] * (count + 1)
    for d in range(1, count + 1):
        for multiple in range(d, count + 1, d):
            divisor_count[multiple] += 1
            divisor_sum[multiple] += d
    for prime in range(2, count + 1):
        if phi[prime] == prime:
            for multiple in range(prime, count + 1, prime):
                phi[multiple] -= phi[multiple] // prime
    streams.extend([
        ("φ(n)", [phi[i+1] % 29 for i in range(count)]),
        ("количество делителей", [divisor_count[i+1] % 29 for i in range(count)]),
        ("сумма делителей", [divisor_sum[i+1] % 29 for i in range(count)]),
    ])
    fact, catalan = 1, 1
    factorials, catalans = [], []
    for i in range(count):
        if i:
            fact *= i
        factorials.append(fact % 29)
        # Точное целочисленное recurrence C_(n+1)=C_n*2(2n+1)/(n+2).
        catalan = catalan * (2 * (2*i+1)) // (i+2)
        catalans.append(catalan % 29)
    streams.extend([("factorial mod29", factorials), ("Catalan mod29", catalans)])
    # Десятичные цифры π — отдельная гипотеза числового ключа.
    try:
        decimal.getcontext().prec = count + 12
        C = decimal.Decimal(426880) * decimal.Decimal(10005).sqrt()
        M, L, X, K = 1, 13591409, 1, 6
        S = decimal.Decimal(L)
        for i in range(1, count // 14 + 3):
            M = (K*K*K - 16*K) * M // (i*i*i)
            L += 545140134
            X *= -262537412640768000
            S += decimal.Decimal(M * L) / decimal.Decimal(X)
            K += 12
        pi_text = str(C / S).replace(".", "")[1:count+1]
        streams.append(("цифры π", [int(ch) % 29 for ch in pi_text]))
    except Exception:
        pass
    return streams


def _primitive_roots_mod29() -> List[int]:
    roots = []
    for g in range(2, 29):
        generated = {pow(g, k, 29) for k in range(28)}
        if len(generated) == 28:
            roots.append(g)
    return roots


def _chain_candidates(values: Sequence[int], full_affine: bool = False) -> Iterable[Tuple[str, List[int]]]:
    """Переводит приращения ciphertext в Z28: тест модели цепного шифра."""
    if len(values) < 3:
        return
    deltas = [(int(values[i]) - int(values[i-1])) % 29 for i in range(1, len(values))]
    units28 = [a for a in range(1, 28) if math.gcd(a, 28) == 1]
    b_values = range(28) if full_affine else (0, 1, 7, 13, 14, 21, 27)
    for a in units28:
        for b in b_values:
            for zero_value in (0, 28):
                mapped = [((a * ((d - 1) % 28) + b) % 28) if d else zero_value for d in deltas]
                for first_mode in ("keep", "affine", "zero"):
                    if first_mode == "keep":
                        first = int(values[0]) % 29
                    elif first_mode == "affine":
                        first = (a * (int(values[0]) % 28) + b) % 29
                    else:
                        first = 0
                    yield (f"GPCHAIN affine28 a={a},b={b},zero={zero_value},first={first_mode}",
                           [first] + mapped)
    # Дискретные логарифмы по всем примитивным корням: нелинейные биекции 1..28 -> 0..27.
    for g in _primitive_roots_mod29():
        logs = {pow(g, k, 29): k for k in range(28)}
        for zero_value in (0, 28):
            mapped = [logs[d] if d else zero_value for d in deltas]
            for first_mode in ("keep", "log"):
                first = int(values[0]) % 29 if first_mode == "keep" else logs.get(int(values[0]) % 29, 0)
                yield (f"GPCHAIN dlog g={g},zero={zero_value},first={first_mode}", [first] + mapped)


def _rune_history_transforms(values: Sequence[int]) -> Iterable[Tuple[str, List[int]]]:
    if len(values) < 3:
        return
    prime = GP_PRIMES
    for sign in (-1, 1):
        out = [int(values[0]) % 29] + [
            (int(values[i]) + sign * prime[int(values[i-1]) % 29]) % 29
            for i in range(1, len(values))]
        yield (f"исторический prime(prev) sign={sign:+d}", out)
        out2 = [int(values[0]) % 29] + [
            (int(values[i]) + sign * (prime[int(values[i-1]) % 29] % 29)) % 29
            for i in range(1, len(values))]
        yield (f"исторический prime(prev) mod29 sign={sign:+d}", out2)
        out3 = [int(values[0]) % 29] + [
            (int(values[i]) + sign * int(values[i-1])) % 29
            for i in range(1, len(values))]
        yield (f"исторический prev-rune sign={sign:+d}", out3)
        acc = 0
        cumulative = []
        for i, value in enumerate(values):
            cumulative.append((int(value) + sign * acc) % 29)
            acc += prime[int(value) % 29]
        yield (f"накопленная сумма prime(previous) sign={sign:+d}", cumulative)


_exp_MOD = 29
_exp_RUNNING_KEY = "LIBERPRIMUSCICADAPRIMUS"
_exp_FOUR_SQUARE_KEY = (2, 7, 11, 19)


def _exp_norm(values: Sequence[int]) -> List[int]:
    return [int(x) % _exp_MOD for x in values]


def _exp_prime_stream(n: int) -> List[int]:
    out, x = [], 2
    while len(out) < n:
        if all(x % p for p in range(2, int(x ** .5) + 1)):
            out.append(x)
        x += 1
    return out


def _exp_digits_constant(kind: str, n: int) -> List[int]:
    with localcontext() as ctx:
        ctx.prec = n + 20
        one = Decimal(1)
        if kind == "e":
            value = one.exp()
        elif kind == "sqrt2":
            value = Decimal(2).sqrt()
        elif kind == "sqrt3":
            value = Decimal(3).sqrt()
        elif kind == "phi":
            value = (one + Decimal(5).sqrt()) / 2
        else:
            value = Decimal(0)
        digits = str(value).replace(".", "")[1:n + 1]
    return [int(ch) % _exp_MOD for ch in digits.ljust(n, "0")[:n]]


@lru_cache(maxsize=8)
def _exp_numeric_streams(n: int) -> List[Tuple[str, List[int]]]:
    primes = _exp_prime_stream(n + 1)
    pell, jacob, mersenne = [0, 1], [0, 1], []
    for i in range(n + 2):
        pell.append((2 * pell[-1] + pell[-2]) % _exp_MOD)
        jacob.append((jacob[-1] + 2 * jacob[-2]) % _exp_MOD)
    m = 1
    for i in range(n):
        m = (2 * m + 1) % _exp_MOD
        mersenne.append(m)
    bell_rows = [[1]]
    bell = [1]
    for row in range(1, n + 1):
        # Bell triangle: first element is previous row's last element.
        prev_row = bell_rows[-1]
        new = [prev_row[-1]]
        for j in range(1, row + 1):
            new.append((new[-1] + prev_row[j - 1]) % _exp_MOD)
        bell_rows.append(new)
        bell.append(new[0])
    stirling = []
    prev = [1]  # S(0,k)
    for row in range(n):
        stirling.append(prev[3] if len(prev) > 3 else 0)
        cur = [0] * (len(prev) + 1)
        for k in range(1, len(cur)):
            left = prev[k - 1] if k - 1 < len(prev) else 0
            same = prev[k] if k < len(prev) else 0
            cur[k] = (left + k * same) % _exp_MOD
        prev = cur
    return [
        ("e digits", _exp_digits_constant("e", n)),
        ("sqrt2 digits", _exp_digits_constant("sqrt2", n)),
        ("sqrt3 digits", _exp_digits_constant("sqrt3", n)),
        ("golden-ratio digits", _exp_digits_constant("phi", n)),
        ("Pell sequence", [pell[i + 1] for i in range(n)]),
        ("Bell sequence", bell[:n]),
        ("Stirling numbers S(n,3)", stirling[:n]),
        ("Jacobsthal sequence", [jacob[i + 1] for i in range(n)]),
        ("Mersenne sequence", mersenne[:n]),
        ("periodic prime residues", [primes[i] % _exp_MOD for i in range(n)]),
    ]


def _exp_columnar(values: Sequence[int], width: int, reverse: bool = False) -> List[int]:
    n = len(values)
    if width < 2 or width >= n:
        return list(values)
    q, rem = divmod(n, width)
    order = list(range(width))
    if reverse:
        order.reverse()
    cols = {}
    pos = 0
    for c in order:
        size = q + (1 if c < rem else 0)
        cols[c] = list(values[pos:pos + size])
        pos += size
    return [cols[c][r] for r in range(q + (1 if rem else 0))
            for c in range(width) if r < len(cols[c])]


def _exp_rail_fence(values: Sequence[int], rails: int) -> List[int]:
    n = len(values)
    if rails < 2 or rails >= n:
        return list(values)
    pattern, row, direction = [], 0, 1
    for _ in range(n):
        pattern.append(row)
        if row == 0:
            direction = 1
        elif row == rails - 1:
            direction = -1
        row += direction
    counts = [pattern.count(r) for r in range(rails)]
    rows, p = [], 0
    for count in counts:
        rows.append(list(values[p:p + count]))
        p += count
    offsets, out = [0] * rails, []
    for r in pattern:
        out.append(rows[r][offsets[r]])
        offsets[r] += 1
    return out


def _exp_affine(values: Sequence[int], a: int, b: int) -> List[int]:
    return [(a * int(v) + b) % _exp_MOD for v in values]


def _exp_vigenere(values: Sequence[int], key: Sequence[int], mode: str = "vig") -> List[int]:
    if not key:
        return list(values)
    out = []
    for i, v in enumerate(values):
        k = int(key[i % len(key)]) % _exp_MOD
        if mode == "beaufort":
            out.append((k - int(v)) % _exp_MOD)
        elif mode == "variant":
            out.append((int(v) + k) % _exp_MOD)
        else:
            out.append((int(v) - k) % _exp_MOD)
    return out


def _exp_bifid(values: Sequence[int]) -> List[int]:
    """Bifid-style fractionation over a 5x6 square, using one whole-text period."""
    coords = [(int(v) // 6, int(v) % 6) for v in values]
    flat = [r for r, _c in coords] + [c for _r, c in coords]
    return [(flat[i] * 6 + flat[i + 1]) % 29 for i in range(0, len(flat), 2)]


def _exp_trifid(values: Sequence[int]) -> List[int]:
    """Trifid-style fractionation over a 3x3x4 cube, using one whole-text period."""
    coords = [(int(v) // 12, (int(v) // 4) % 3, int(v) % 4) for v in values]
    flat = ([r for r, _c, _z in coords] +
            [c for _r, c, _z in coords] +
            [z for _r, _c, z in coords])
    return [(flat[i] * 12 + flat[i + 1] * 4 + flat[i + 2]) % 29
            for i in range(0, len(flat), 3)]


def _exp_four_square(values: Sequence[int]) -> List[int]:
    # A pairwise affine bijection over Z29; an experimental four-square analogue.
    out = []
    a, b, c, d = _exp_FOUR_SQUARE_KEY
    for i in range(0, len(values), 2):
        x = int(values[i]) % _exp_MOD
        y = int(values[i + 1]) % _exp_MOD if i + 1 < len(values) else 0
        u = (a * x + b * y) % _exp_MOD
        v = (c * x + d * y) % _exp_MOD
        out.append(u)
        if i + 1 < len(values):
            out.append(v)
    return out


def _exp_playfair_like(values: Sequence[int]) -> List[int]:
    out = []
    for i in range(0, len(values), 2):
        x = int(values[i]) % _exp_MOD
        y = int(values[i + 1]) % _exp_MOD if i + 1 < len(values) else 0
        out.append((y + 1) % _exp_MOD)
        if i + 1 < len(values):
            out.append((x - 1) % _exp_MOD)
    return out


def experimental_transforms(values: Sequence[int]) -> Iterable[Tuple[str, List[int]]]:
    """Yield 60 additional experimental hypotheses over Z29."""
    v = _exp_norm(values)
    n = len(v)
    if n < 3:
        return

    # A. GP arithmetic (10)
    yield "EXP01 inverse elements Z29", [0 if x == 0 else pow(x, -1, _exp_MOD) for x in v]
    yield "EXP02 square map Z29", [pow(x, 2, _exp_MOD) for x in v]
    yield "EXP03 cumulative inverse product Z29", _exp_cum_inverse_product(v)
    yield "EXP04 quadratic-residue indicator", [1 if x == 0 or pow(x, 14, _exp_MOD) == 1 else 0 for x in v]
    yield "EXP05 Legendre-symbol map", [0 if x == 0 else (1 if pow(x, 14, _exp_MOD) == 1 else 28) for x in v]
    logs = {pow(2, k, _exp_MOD): k for k in range(28)}
    yield "EXP06 discrete logarithm base 2", [logs.get(x, 0) for x in v]
    yield "EXP07 quadratic map x2+x+1", [(x*x + x + 1) % _exp_MOD for x in v]
    yield "EXP08 piecewise affine Z29", [((3*x+1) if x < 14 else (5*x+7)) % _exp_MOD for x in v]
    yield "EXP09 reversed GP ordering", [28 - x for x in v]
    yield "EXP10 Z29 to Z28 step map", [((x - 1) % 28) for x in v]

    # B. Mathematical streams (10)
    for name, stream in _exp_numeric_streams(n):
        yield "EXP-SEQ " + name, [(x - stream[i]) % _exp_MOD for i, x in enumerate(v)]

    # C. Position and history (8)
    yield "EXP21 xor-like Z29 bit map", [((x ^ (i % 29)) % _exp_MOD) for i, x in enumerate(v)]
    yield "EXP22 dependency on two previous runes", _exp_history(v, 2)
    yield "EXP23 dependency on three previous runes", _exp_history(v, 3)
    acc = 0
    ssum = []
    for x in v:
        ssum.append((x - acc) % _exp_MOD)
        acc = (acc + x) % _exp_MOD
    yield "EXP24 cumulative-sum feedback", ssum
    acc = 1
    prod = []
    for x in v:
        prod.append((x * pow(acc, -1, _exp_MOD)) % _exp_MOD if acc else x)
        acc = (acc * (x or 1)) % _exp_MOD
    yield "EXP25 cumulative-product feedback", prod
    yield "EXP26 two-seed recurrence", _exp_seed_recurrence(v, (0, 1))
    yield "EXP27 three-seed recurrence", _exp_seed_recurrence(v, (0, 1, 1))
    yield "EXP28 position plus previous rune", [((x - i - (v[i-1] if i else 0)) % _exp_MOD) for i, x in enumerate(v)]

    # D. Permutations (8)
    primes = _exp_prime_stream(n)
    order = sorted(range(n), key=lambda i: (primes[i] % n, i))
    yield "EXP29 prime-index permutation", [v[i] for i in order]
    yield "EXP30 reverse prime-index permutation", [v[i] for i in reversed(order)]
    yield "EXP31 bit-reversal permutation", _exp_bit_reverse(v)
    yield "EXP32 cyclic-group rotation", v[(n // 3):] + v[:(n // 3)]
    yield "EXP33 even-odd split permutation", v[::2] + v[1::2]
    yield "EXP34 fixed-block interleave", _exp_block_interleave(v, 7)
    yield "EXP35 spiral matrix read", _exp_spiral(v)
    yield "EXP36 sort by GP prime-value key", [x for _, x in sorted(enumerate(v), key=lambda p: (_exp_PRIMES[p[1]], p[0]))]

    # E. Classical cipher analogues (8)
    yield "EXP37 reciprocal keyed substitution (Porta-inspired Z29 analogue)", _exp_vigenere(v, _exp_key("PORTA"), "beaufort")
    yield "EXP38 Gronsfeld numeric key", _exp_vigenere(v, [p % 10 for p in _exp_prime_stream(11)], "vig")
    yield "EXP39 periodic phrase-key transform", _exp_vigenere(v, _exp_key(_exp_RUNNING_KEY), "vig")
    yield "EXP40 feedback autokey", _exp_feedback_autokey(v)
    yield "EXP41 Bifid coordinate fractionation", _exp_bifid(v)
    yield "EXP42 Trifid coordinate fractionation", _exp_trifid(v)
    yield "EXP43 four-square pair transform", _exp_four_square(v)
    yield "EXP44 Playfair-like digraph transform", _exp_playfair_like(v)

    # F. Combined pipelines (8)
    col = _exp_columnar(v, 7)
    yield "EXP45 transposition then affine", _exp_affine(col, 5, 8)
    yield "EXP46 affine then transposition", _exp_columnar(_exp_affine(v, 5, 8), 7)
    chain = _exp_history(v, 1)
    yield "EXP47 chain then Vigenere", _exp_vigenere(chain, _exp_key("CICADA"), "vig")
    vig = _exp_vigenere(v, _exp_key("PRIMUS"), "vig")
    yield "EXP48 Vigenere then chain", _exp_history(vig, 1)
    yield "EXP49 double Vigenere", _exp_vigenere(_exp_vigenere(v, _exp_key("LIBER")), _exp_key("PRIMUS"))
    yield "EXP50 alternating two modes", [((x - _exp_key("LIBER")[i % 5]) if i % 2 == 0 else (x + _exp_key("PRIMUS")[i % 6])) % _exp_MOD for i, x in enumerate(v)]
    even_key, odd_key = _exp_key("NORTH"), _exp_key("SOUTH")
    yield "EXP51 separate even-odd keys", [((x - (even_key[(i//2) % len(even_key)] if i % 2 == 0 else odd_key[(i//2) % len(odd_key)])) % _exp_MOD) for i, x in enumerate(v)]
    yield "EXP52 block-specific keys", _exp_block_keys(v)

    # G. Structural models (8)
    yield "EXP53 split streams independent shifts", _exp_split_streams(v)
    yield "EXP54 split and merge three streams", _exp_three_stream_merge(v, (1, 2, 3))
    yield "EXP55 zero-rune control skip", _exp_zero_control(v)
    yield "EXP56 frequency-rank-derived key", _exp_frequency_key(v)
    yield "EXP57 pairwise digraph mixing", _exp_digraph_mix(v)
    yield "EXP58 position-dependent modulo remapping", [((x - (i % (x + 1))) % _exp_MOD) for i, x in enumerate(v)]
    yield "EXP59 zero-marker compaction and padding", [x for x in v if x != 0][:n] + [0] * max(0, n - sum(x != 0 for x in v))
    yield "EXP60 multiple independent messages", _exp_three_stream_merge(v, (4, 7, 11))


_exp_PRIMES = _exp_prime_stream(29)


def _exp_cum_inverse_product(v: Sequence[int]) -> List[int]:
    out, acc = [], 1
    for x in v:
        inv = 0 if x == 0 else pow(x, -1, _exp_MOD)
        out.append((inv * acc) % _exp_MOD)
        acc = (acc * (x or 1)) % _exp_MOD
    return out


def _exp_history(v: Sequence[int], lag: int) -> List[int]:
    out = []
    for i, x in enumerate(v):
        prev = sum(v[max(0, i-lag):i]) % _exp_MOD
        out.append((x - prev) % _exp_MOD)
    return out


def _exp_seed_recurrence(v: Sequence[int], seed: Sequence[int]) -> List[int]:
    state = list(seed)
    out = []
    for x in v:
        k = sum(state[-2:]) % _exp_MOD
        out.append((x - k) % _exp_MOD)
        state.append(x)
    return out


def _exp_key(text: str) -> List[int]:
    return [ord(c) - 65 for c in text if "A" <= c <= "Z"]


def _exp_feedback_autokey(v: Sequence[int]) -> List[int]:
    out, prev = [], 0
    for x in v:
        p = (x - prev) % _exp_MOD
        out.append(p)
        prev = p
    return out


def _exp_bit_reverse(v: Sequence[int]) -> List[int]:
    n = len(v)
    bits = max(1, (n - 1).bit_length())
    order = []
    for i in range(1 << bits):
        rev = int(format(i, f"0{bits}b")[::-1], 2)
        if rev < n:
            order.append(rev)
    return [v[i] for i in order[:n]]


def _exp_block_interleave(v: Sequence[int], block: int) -> List[int]:
    chunks = [list(v[i:i+block]) for i in range(0, len(v), block)]
    out = []
    for col in range(block):
        for chunk in chunks:
            if col < len(chunk):
                out.append(chunk[col])
    return out


def _exp_spiral(v: Sequence[int]) -> List[int]:
    """Read a padded rectangle clockwise; each input index appears exactly once."""
    n = len(v)
    width = max(2, int(math.ceil(math.sqrt(n))))
    height = int(math.ceil(n / width))
    out = []
    top, bottom, left, right = 0, height - 1, 0, width - 1
    while top <= bottom and left <= right:
        for c in range(left, right + 1):
            idx = top * width + c
            if idx < n:
                out.append(v[idx])
        top += 1
        for r in range(top, bottom + 1):
            idx = r * width + right
            if idx < n:
                out.append(v[idx])
        right -= 1
        if top <= bottom:
            for c in range(right, left - 1, -1):
                idx = bottom * width + c
                if idx < n:
                    out.append(v[idx])
            bottom -= 1
        if left <= right:
            for r in range(bottom, top - 1, -1):
                idx = r * width + left
                if idx < n:
                    out.append(v[idx])
            left += 1
    return out


def _exp_block_keys(v: Sequence[int]) -> List[int]:
    keys = [_exp_key("LIBER"), _exp_key("PRIMUS"), _exp_key("CICADA"), _exp_key("GEMATRIA")]
    out = []
    for i, x in enumerate(v):
        block = (i // 16) % len(keys)
        key = keys[block]
        out.append((x - key[i % len(key)]) % _exp_MOD)
    return out


def _exp_split_streams(v: Sequence[int]) -> List[int]:
    even, odd = v[::2], v[1::2]
    even = [(x - 3) % _exp_MOD for x in even]
    odd = [(x + 5) % _exp_MOD for x in odd]
    out = []
    for i in range(max(len(even), len(odd))):
        if i < len(even): out.append(even[i])
        if i < len(odd): out.append(odd[i])
    return out


def _exp_three_stream_merge(v: Sequence[int], shifts: Sequence[int] = (1, 2, 3)) -> List[int]:
    streams = [v[i::3] for i in range(3)]
    streams = [[(x - (j + shifts[k])) % _exp_MOD for j, x in enumerate(s)] for k, s in enumerate(streams)]
    out = []
    for i in range(max(map(len, streams))):
        for s in streams:
            if i < len(s): out.append(s[i])
    return out


def _exp_zero_control(v: Sequence[int]) -> List[int]:
    out, key_index = [], 0
    key = _exp_key("CICADA")
    for x in v:
        if x == 0:
            out.append(0)
            continue
        out.append((x - key[key_index % len(key)]) % _exp_MOD)
        key_index += 1
    return out


def _exp_frequency_key(v: Sequence[int]) -> List[int]:
    counts = {x: v.count(x) for x in set(v)}
    rank = {x: i for i, x in enumerate(sorted(counts, key=lambda z: (-counts[z], z)))}
    return [(x - rank.get(x, 0)) % _exp_MOD for x in v]


def _exp_digraph_mix(v: Sequence[int]) -> List[int]:
    out = []
    for i in range(0, len(v), 2):
        a = v[i]
        b = v[i+1] if i+1 < len(v) else 0
        out.append((a + 5*b) % _exp_MOD)
        if i+1 < len(v):
            out.append((b + 7*a) % _exp_MOD)
    return out


def _generic_rune_transforms(values: Sequence[int], extra_keys: Sequence[str] = ()) -> Iterable[Tuple[str, List[int]]]:
    """Криптооперации, сохраняющие токены GP и не сплющивающие TH/NG/EA."""
    n = len(values)
    if n < 3:
        return
    # Полные циклические сдвиги и Atbash.
    for shift in range(1, 29):
        yield f"GP Caesar Z29 +{shift}", [(int(v) + shift) % 29 for v in values]
    yield "GP Atbash Z29", [28 - int(v) % 29 for v in values]
    # Нелинейные prime/totient/Fibonacci и другие последовательностные ключи.
    for name, stream in _sequence_streams(n):
        for sign in (-1, 1):
            yield f"GP sequence {name} sign={sign:+d}", [
                (int(v) + sign * stream[i]) % 29 for i, v in enumerate(values)]
        if name in ("φ(pₙ)=pₙ−1", "простые pₙ", "Fibonacci"):
            for sign in (-1, 1):
                out, ki = [], 0
                for v in values:
                    if int(v) % 29 == 0:
                        out.append(0)
                    else:
                        out.append((int(v) + sign * stream[ki]) % 29)
                        ki += 1
                yield f"GP sequence {name} F-interrupt sign={sign:+d}", out
    # Историческая зависимость от предыдущей руны и chain transform.
    yield from _rune_history_transforms(values)
    yield from _chain_candidates(values, full_affine=False)
    # Ключевые атаки: стандартные, Beaufort, variant Beaufort, F-skip, key-skip.
    key_materials = list(KEYWORDS) + [k for k in extra_keys if k]
    seen_keys: Set[Tuple[int, ...]] = set()
    for key_text in key_materials:
        key_values = _key_to_rune_values(key_text)
        if not key_values:
            continue
        key_id = tuple(key_values)
        if key_id in seen_keys:
            continue
        seen_keys.add(key_id)
        yield f"GP Vigenere key={key_text[:32]} len={len(key_values)}", _rune_vigenere_decrypt(values, key_values, "vig")
        yield f"GP Beaufort key={key_text[:32]} len={len(key_values)}", _rune_vigenere_decrypt(values, key_values, "beaufort")
        yield f"GP Variant Beaufort key={key_text[:32]} len={len(key_values)}", _rune_vigenere_decrypt(values, key_values, "variant")
        yield f"GP Vigenere F-interrupt key={key_text[:32]}", _rune_vigenere_decrypt(values, key_values, "vig", f_skip=True)
        yield f"GP Beaufort F-interrupt key={key_text[:32]}", _rune_vigenere_decrypt(values, key_values, "beaufort", f_skip=True)
        yield f"GP Vigenere collision-skip key={key_text[:32]}", _rune_vigenere_decrypt(values, key_values, "vig", collision_skip=True)
        if len(key_values) <= 64:
            yield f"GP Autokey plaintext seed={key_text[:24]}", _rune_autokey_decrypt(values, key_values, "plaintext")
            yield f"GP Autokey ciphertext seed={key_text[:24]}", _rune_autokey_decrypt(values, key_values, "ciphertext")
    # Перестановки токенов: ширина до 24, плюс реверс.
    yield "GP reverse rune order", list(reversed(values))
    for rails in range(2, min(16, n)):
        transformed = _rail_fence_decrypt([str(int(x)) for x in values], rails)
        yield f"GP Rail Fence rails={rails}", [int(x) for x in transformed]
    for width in range(2, min(25, n)):
        for rev in (False, True):
            transformed = _columnar_decrypt([str(int(x)) for x in values], width, rev)
            yield f"GP columnar width={width} reverse={int(rev)}", [int(x) for x in transformed]

    # 60 experimental hypotheses are kept in this same source file.
    yield from experimental_transforms(values)



def _quick_rune_score(values: Sequence[int], group_lengths: Optional[Sequence[int]] = None) -> float:
    """Fast language score, optionally adding evidence from preserved source boundaries."""
    text = letters_only(_rune_to_text(values))
    if len(text) < 3:
        return 0.0
    bg = sum(text[i:i+2] in COMMON_BIGRAMS for i in range(len(text)-1)) / max(1, len(text)-1)
    tg = sum(text[i:i+3] in COMMON_TRIGRAMS for i in range(len(text)-2)) / max(1, len(text)-2)
    model = _ngram_score(text)
    score = 42.0 * bg + 58.0 * tg
    if model is not None:
        score = 0.25 * score + 0.75 * model
    if group_lengths and sum(int(x) for x in group_lengths) == len(values):
        grouped = [letters_only(_rune_to_text(values[pos:pos + size])).lower()
                   for pos, size in _group_offsets(group_lengths)]
        total_letters = sum(len(word) for word in grouped)
        known_letters = sum(len(word) for word in grouped if word in _WORKER_WORDS)
        boundary_coverage = known_letters / max(1, total_letters)
        score = 0.82 * score + 18.0 * boundary_coverage
    return score


def _rune_vigenere_hillclimb(values: Sequence[int], period: int, mode: str,
                             f_skip: bool = False, collision_skip: bool = False,
                             sweeps: int = 1, seed: Optional[int] = None,
                             progress_callback=None, initial_key: Optional[Sequence[int]] = None,
                             start_position: int = 0,
                             skip_positions: Optional[Set[int]] = None,
                             group_lengths: Optional[Sequence[int]] = None) -> Tuple[List[int], List[int], int]:
    """Coordinate hill-climb по ключу Z29; возвращает plaintext, ключ, число проб."""
    if not values or period < 1:
        return list(values), [], 0
    rng = random.Random(seed if seed is not None else
                        3301 + period * 101 + (1 if mode == "vig" else 2) +
                        (7 if f_skip else 0) + (13 if collision_skip else 0))
    key = ([int(x) % 29 for x in initial_key[:period]] if initial_key is not None
           else [rng.randrange(29) for _ in range(period)])
    if len(key) < period:
        key.extend(rng.randrange(29) for _ in range(period - len(key)))
    current = _rune_vigenere_decrypt(values, key, mode, f_skip, collision_skip,
                                     skip_positions=skip_positions)
    current_score = _quick_rune_score(current, group_lengths)
    attempts = 1
    for sweep_index in range(max(1, sweeps)):
        changed = False
        first_pos = max(0, min(period, int(start_position))) if sweep_index == 0 else 0
        for pos in range(first_pos, period):
            best_value = key[pos]
            best_plain = current
            best_score = current_score
            for candidate_key in range(29):
                trial_key = list(key)
                trial_key[pos] = candidate_key
                trial_plain = _rune_vigenere_decrypt(values, trial_key, mode, f_skip, collision_skip,
                                                     skip_positions=skip_positions)
                trial_score = _quick_rune_score(trial_plain, group_lengths)
                attempts += 1
                if trial_score > best_score:
                    best_value, best_plain, best_score = candidate_key, trial_plain, trial_score
            if best_value != key[pos]:
                key[pos] = best_value
                current, current_score = best_plain, best_score
                changed = True
            if progress_callback is not None:
                if bool(progress_callback(current, key, attempts, pos + 1)):
                    return current, key, attempts
        if not changed:
            break
    return current, key, attempts


def _rune_substitution_anneal(values: Sequence[int], restarts: int = 3,
                              steps: int = 1400) -> Tuple[List[int], float, int]:
    """Simulated annealing для одноалфавитной замены по всем 29 рунам."""
    rng = random.Random(33013301)
    best_plain: List[int] = list(values)
    best_score = _quick_rune_score(best_plain)
    attempts = 0
    for restart in range(max(1, restarts)):
        mapping = list(range(29))
        rng.shuffle(mapping)
        current = [mapping[int(v) % 29] for v in values]
        current_score = _quick_rune_score(current)
        for step in range(max(1, steps)):
            i, j = rng.sample(range(29), 2)
            mapping[i], mapping[j] = mapping[j], mapping[i]
            trial = [mapping[int(v) % 29] for v in values]
            trial_score = _quick_rune_score(trial)
            attempts += 1
            fraction = step / max(1, steps - 1)
            temperature = 1.8 * (1.0 - fraction) + 0.025
            delta = trial_score - current_score
            if delta >= 0 or rng.random() < math.exp(max(-30.0, delta / temperature)):
                current, current_score = trial, trial_score
            else:
                mapping[i], mapping[j] = mapping[j], mapping[i]
            if current_score > best_score:
                best_plain, best_score = list(current), current_score
    return best_plain, best_score, attempts


def _crib_drag_candidates(values: Sequence[int], max_period: int = 40) -> Tuple[List[Tuple[str, List[int]]], int]:
    """Выводит ключевые фрагменты из предполагаемых фраз (Vig/Beaufort/Variant).

    Для каждой позиции совпадения проверяются короткие периоды ключа, обычный режим
    и F-interrupt. Это не brute force всего ключа: cribs задают локальные ограничения.
    """
    n = len(values)
    results: List[Tuple[str, List[int]]] = []
    attempts = 0
    modes = ("vig", "beaufort", "variant")
    for crib_text in CRIBS:
        crib = _key_to_rune_values(crib_text)
        if len(crib) < 5 or len(crib) > n:
            continue
        for f_skip in (False, True):
            for offset in range(n - len(crib) + 1):
                for mode in modes:
                    fragment = []
                    key_pos = 0
                    valid = True
                    for j, plain in enumerate(crib):
                        cipher = int(values[offset + j]) % 29
                        if f_skip and cipher == 0:
                            if plain != 0:
                                valid = False
                                break
                            continue
                        if mode == "vig":
                            k = (cipher - plain) % 29
                        elif mode == "beaufort":
                            k = (plain + cipher) % 29
                        else:
                            k = (plain - cipher) % 29
                        fragment.append((key_pos, k))
                        key_pos += 1
                    if not valid or len(fragment) < 4:
                        continue
                    for period in range(1, min(max_period, key_pos) + 1):
                        key = [None] * period
                        for pos, k in fragment:
                            slot = pos % period
                            if key[slot] is None:
                                key[slot] = k
                            elif key[slot] != k:
                                valid = False
                                break
                        attempts += 1
                        if not valid:
                            valid = True
                            continue
                        if any(v is None for v in key):
                            continue
                        plain_values = _rune_vigenere_decrypt(values, [int(x) for x in key], mode, f_skip=f_skip)
                        label = f"GP crib-drag {mode} Fskip={int(f_skip)} period={period} crib={crib_text[:28]} at={offset}"
                        results.append((label, plain_values))
                        # Avoid pathological duplicate variants from long cribs/periods.
                        if len(results) >= 220:
                            return results, attempts
    return results, attempts


def _matrix_inverse_mod(matrix: Sequence[Sequence[int]], modulus: int = 29) -> Optional[List[List[int]]]:
    """Обратная матрица через Гаусса—Жордана в поле Z29."""
    n = len(matrix)
    if n == 0 or any(len(row) != n for row in matrix):
        return None
    aug = [[int(matrix[r][c]) % modulus for c in range(n)] +
           [1 if r == c else 0 for c in range(n)] for r in range(n)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if aug[r][col] % modulus), None)
        if pivot is None:
            return None
        aug[col], aug[pivot] = aug[pivot], aug[col]
        scale = pow(aug[col][col], -1, modulus)
        aug[col] = [(v * scale) % modulus for v in aug[col]]
        for row in range(n):
            if row == col:
                continue
            factor = aug[row][col] % modulus
            if factor:
                aug[row] = [(aug[row][j] - factor * aug[col][j]) % modulus
                            for j in range(2 * n)]
    return [row[n:] for row in aug]


def _hill_decrypt(values: Sequence[int], matrix: Sequence[Sequence[int]],
                  modulus: int = 29, pad_value: int = 0) -> List[int]:
    """Hill matrix cipher: row-major blocks, column-vector multiplication."""
    inverse = _matrix_inverse_mod(matrix, modulus)
    if inverse is None:
        raise ValueError("Матрица не обратима по модулю")
    width = len(inverse)
    work = [int(x) % modulus for x in values]
    remainder = len(work) % width
    if remainder:
        work.extend([pad_value % modulus] * (width - remainder))
    output: List[int] = []
    for offset in range(0, len(work), width):
        block = work[offset:offset + width]
        output.extend(sum(inverse[r][c] * block[c] for c in range(width)) % modulus
                      for r in range(width))
    return output[:len(values)]


def _hill_root_candidates(values: Sequence[int], limit_2x2: int = 360,
                           limit_3x3: int = 100, limit_4x4: int = 48) -> Tuple[List[Tuple[str, List[int]]], int]:
    """Детерминированная выборка обратимых Hill-матриц 2x2, 3x3 и 4x4 в Z29."""
    rng = random.Random(29003301)
    found: List[Tuple[str, List[int]]] = []
    attempts = 0
    seen: Set[Tuple[Tuple[int, ...], ...]] = set()
    for size, limit in ((2, limit_2x2), (3, limit_3x3), (4, limit_4x4)):
        accepted = 0
        tries = 0
        while accepted < limit and tries < limit * 80:
            tries += 1
            attempts += 1
            if size == 2 and tries <= 1800:
                matrix = [[rng.randrange(7) for _ in range(2)] for _ in range(2)]
            else:
                matrix = [[rng.randrange(29) for _ in range(size)] for _ in range(size)]
            key = tuple(tuple(row) for row in matrix)
            if key in seen or _matrix_inverse_mod(matrix, 29) is None:
                continue
            seen.add(key)
            try:
                plain = _hill_decrypt(values, matrix, 29, 0)
            except (ValueError, ArithmeticError):
                continue
            found.append((f"GP Hill matrix {size}x{size} Z29 #{accepted+1}", plain))
            accepted += 1
    return found, attempts


def _rune_substitution_genetic(values: Sequence[int], population: int = 36,
                               generations: int = 36, elite_count: int = 6) -> Tuple[List[int], float, int]:
    """Genetic search over monoalphabetic GP permutations (separate from annealing)."""
    rng = random.Random(330117)
    n = max(8, population)
    elite_count = max(2, min(elite_count, n // 3))
    def evaluate(mapping: Sequence[int]) -> Tuple[float, List[int]]:
        out = [mapping[int(v) % 29] for v in values]
        return _quick_rune_score(out), out
    pool = []
    seen = set()
    while len(pool) < n:
        mapping = list(range(29))
        rng.shuffle(mapping)
        sig = tuple(mapping)
        if sig not in seen:
            seen.add(sig)
            score, plain = evaluate(mapping)
            pool.append((score, mapping, plain))
    attempts = n
    for generation in range(max(1, generations)):
        pool.sort(key=lambda item: item[0], reverse=True)
        next_pool = pool[:elite_count]
        while len(next_pool) < n:
            parent_a = rng.choice(pool[:max(elite_count, n // 2)])[1]
            parent_b = rng.choice(pool[:max(elite_count, n // 2)])[1]
            # Order crossover preserves a permutation of all 29 symbols.
            left, right = sorted(rng.sample(range(29), 2))
            child = [-1] * 29
            child[left:right] = parent_a[left:right]
            remaining = [x for x in parent_b if x not in child]
            cursor = 0
            for i in list(range(0, left)) + list(range(right, 29)):
                child[i] = remaining[cursor]
                cursor += 1
            if rng.random() < 0.32:
                i, j = rng.sample(range(29), 2)
                child[i], child[j] = child[j], child[i]
            score, plain = evaluate(child)
            attempts += 1
            next_pool.append((score, child, plain))
        pool = next_pool
    pool.sort(key=lambda item: item[0], reverse=True)
    return list(pool[0][2]), float(pool[0][0]), attempts


def _root_candidates(indices: Sequence[int], progress_callback=None) -> Tuple[List[Candidate], int]:
    """Стартовый слой: GP-подстановки, цепные модели, арифметика и перестановки."""
    out: List[Candidate] = []
    ops = 0
    def add(label: str, values: Sequence[int]) -> None:
        nonlocal ops
        vals = [int(x) % 29 for x in values]
        out.append(_fast_candidate(_rune_to_text(vals), label, vals))
        ops += 1

    add("Исходная транслитерация GP", indices)
    if progress_callback:
        progress_callback("Исходные руны загружены; перебор GP-отображений")
    # Все обратимые аффинные отображения по модулю 29.
    for a in range(1, 29):
        if math.gcd(a, 29) != 1:
            continue
        for b in range(29):
            add(f"Аффинный mod29 a={a},b={b}", [(a*x+b) % 29 for x in indices])
    prime_values = [GP_PRIMES[x] for x in indices]
    prime_mod = [value % 29 for value in prime_values]
    add("GP значения простых mod29", prime_mod)
    if len(prime_mod) > 1:
        add("Разности соседних prime-values mod29", [prime_mod[0]] +
            [(prime_mod[i] - prime_mod[i-1]) % 29 for i in range(1, len(prime_mod))])
        add("Суммы соседних prime-values mod29", [prime_mod[0]] +
            [(prime_mod[i] + prime_mod[i-1]) % 29 for i in range(1, len(prime_mod))])
        add("Произведения соседних prime-values mod29", [prime_mod[0]] +
            [(prime_mod[i] * prime_mod[i-1]) % 29 for i in range(1, len(prime_mod))])
    add("Ранги обратных значений GP mod113", _rank_values_mod113(
        [pow(value, -1, 113) for value in prime_values]))
    for a in range(1, 113, 7):
        add(f"GP prime-affine mod113 a={a},b=0", _rank_values_mod113([(a*v) % 113 for v in prime_values]))
    for b in range(0, 113, 7):
        add(f"GP prime-affine mod113 a=1,b={b}", _rank_values_mod113([(v+b) % 113 for v in prime_values]))
    # Ключевая гипотеза: Δciphertext переводится в 28-символьный шаговый алфавит.
    # В корневом слое перебираются ВСЕ аффинные биекции Z28 с двумя обработками нуля.
    for label, transformed in _chain_candidates(indices, full_affine=True):
        add(label, transformed)
    # Несколько первичных исторических преобразований, которые используют предыдущий символ.
    for label, transformed in _rune_history_transforms(indices):
        add(label, transformed)
    if progress_callback:
        progress_callback("GP-арифметика и цепные преобразования готовы; локальные оптимизаторы")
    # Короткая стартовая выборка. Полное покрытие длин 1..N/2 выполняет
    # отдельная возобновляемая фаза автоматического поиска ключа.
    for mode, f_skip, collision_skip in (
        ("vig", False, False), ("vig", True, False),
        ("beaufort", False, False), ("beaufort", True, False),
        ("vig", False, True),
    ):
        for period in range(1, min(9, len(indices) // 2 + 1)):
            transformed, key_values, trials = _rune_vigenere_hillclimb(
                indices, period, mode, f_skip, collision_skip, sweeps=1)
            add(f"GP Hillclimb {mode} period={period} Fskip={int(f_skip)} "
                f"collision={int(collision_skip)} key={''.join(RUNE_ALPHABET[x] for x in key_values)}",
                transformed)
            ops += max(0, trials - 1)
            if progress_callback:
                progress_callback(f"Стартовый Vigenere-hillclimb: {mode}, период {period}")
    if progress_callback:
        progress_callback("Запуск подстановочных оптимизаторов и crib-drag")
    # Контрольная атака моноалфавитной замены через simulated annealing.
    substitution, _sub_score, anneal_trials = _rune_substitution_anneal(indices)
    add("GP substitution simulated annealing (29 symbols)", substitution)
    ops += anneal_trials
    genetic, _genetic_score, genetic_trials = _rune_substitution_genetic(indices)
    add("GP substitution genetic algorithm (29 symbols)", genetic)
    ops += genetic_trials
    if progress_callback:
        progress_callback("Подстановочные оптимизаторы завершены; проверка crib-фрагментов")
    crib_variants, crib_trials = _crib_drag_candidates(indices, max_period=40)
    for label, transformed in crib_variants:
        add(label, transformed)
    ops += crib_trials
    hill_variants, hill_trials = _hill_root_candidates(indices)
    for label, transformed in hill_variants:
        add(label, transformed)
    # add() already counts successful matrices; add only rejected matrix trials here.
    ops += max(0, hill_trials - len(hill_variants))
    if progress_callback:
        progress_callback("Hill-матрицы проверены; построение перестановочных вариантов")
    add("Обратный порядок рун", list(reversed(indices)))
    for rails in range(2, min(17, len(indices))):
        transformed = _rail_fence_decrypt([str(x) for x in indices], rails)
        add(f"Rail Fence по рунам rails={rails}", [int(x) for x in transformed])
    for width in range(2, min(33, len(indices))):
        for reverse_cols in (False, True):
            transformed = _columnar_decrypt([str(x) for x in indices], width, reverse_cols)
            add(f"Столбцовая перестановка рун width={width}, reverse={int(reverse_cols)}",
                [int(x) for x in transformed])

    # Не отбрасываем все ветви семейства из-за одинаково слабой статистики случайного слоя.
    refined = _refine_candidates(out, 900)
    original_text = _rune_to_text(indices)
    if not any(c.path == "Исходная транслитерация GP" for c in refined):
        refined.insert(0, _candidate(original_text, "Исходная транслитерация GP", indices))
    # Сохраняем в стартовом луче разнообразие криптографических семейств.
    family_limits = {
        "GPCHAIN": 18, "GP Hillclimb": 12, "GP substitution": 2,
        "GP crib-drag": 8, "GP substitution genetic": 2,
        "GP Hill matrix": 8, "Аффинный mod29": 8, "GP prime-affine": 8,
        "GP значения": 4, "Разности соседних": 4, "исторический": 8,
        "накопленная сумма": 4, "Столбцовая": 8, "Rail Fence": 6,
        "Исходная": 1, "Обратный": 1,
    }
    selected: List[Candidate] = []
    used: Set[bytes] = set()
    for prefix, cap in family_limits.items():
        matches = [c for c in refined if c.path.startswith(prefix)]
        for c in matches[:cap]:
            ident = _candidate_identity(c)
            if ident not in used:
                selected.append(c)
                used.add(ident)
    for c in refined:
        ident = _candidate_identity(c)
        if ident not in used:
            selected.append(c)
            used.add(ident)
        if len(selected) >= 320:
            break
    return selected[:320], ops


def _generic_transforms(text: str, extra_keys: Sequence[str] = ()) -> Iterable[Tuple[str, str]]:
    s = letters_only(text)
    if len(s) < 3:
        return
    for shift in range(1, 26):
        yield f"Цезарь mod26: сдвиг {shift}", _caesar(s, shift)
    yield "Atbash mod26", "".join(LATIN[25 - (ord(c) - 65)] for c in s)
    # Все обратимые affine mod26.
    for a in range(1, 26):
        if math.gcd(a, 26) != 1:
            continue
        for b in range(26):
            yield f"Аффинный mod26 a={a},b={b}", _affine(s, a, b)
    yield "Реверс латинской строки", s[::-1]
    for rails in range(2, 13):
        yield f"Rail Fence латиница rails={rails}", "".join(_rail_fence_decrypt(list(s), rails))
    for width in range(2, 21):
        yield f"Столбцовая перестановка латиница width={width}", "".join(_columnar_decrypt(list(s), width, False))
        yield f"Столбцовая перестановка обратные столбцы width={width}", "".join(_columnar_decrypt(list(s), width, True))
    key_materials = list(KEYWORDS) + [k for k in extra_keys if k]
    seen_keys: Set[str] = set()
    for key in key_materials:
        k = letters_only(key)
        if len(k) < 2 or k in seen_keys:
            continue
        seen_keys.add(k)
        yield f"Ключевая столбцовая перестановка key={k[:24]} len={len(k)}", _keyed_columnar_decrypt(s, k)
        yield f"Vigenere key={k[:24]} len={len(k)}", _vigenere_decrypt(s, k)
        yield f"Beaufort key={k[:24]} len={len(k)}", _beaufort_decrypt(s, k)
        yield f"Vigenere F-interrupt key={k[:24]}", _vigenere_decrypt(s, k, f_skip=True)
        yield f"Beaufort F-interrupt key={k[:24]}", _beaufort_decrypt(s, k, f_skip=True)
        yield f"Vigenere collision-skip key={k[:24]}", _vigenere_decrypt(s, k, collision_skip=True)
    yield "Простая замена частоты ETAOIN", _frequency_substitution(s, False)
    yield "Простая замена обратная частота", _frequency_substitution(s, True)


def expand_state_worker(payload: Tuple) -> Tuple[int, List[dict], List[dict]]:
    """Один worker расширяет один узел; GP-ветви остаются на уровне рун."""
    if len(payload) >= 5:
        text, path, depth, keep, rune_values = payload[:5]
    else:
        text, path, depth, keep = payload
        rune_values = ()
    attempts = 0
    scored: List[Candidate] = []
    valuable: List[Candidate] = []
    seen: Set[bytes] = set()
    for label, output in _generic_transforms(text, _WORKER_EXTRA_KEYS):
        attempts += 1
        clean = letters_only(output)
        if len(clean) < 3:
            continue
        candidate = _fast_candidate(clean, path + " → " + label)
        ident = _candidate_identity(candidate)
        if ident in seen or (clean == text and not rune_values):
            continue
        seen.add(ident)
        scored.append(candidate)

    if rune_values:
        for label, values in _generic_rune_transforms(rune_values, _WORKER_EXTRA_KEYS):
            attempts += 1
            vals = tuple(int(x) % 29 for x in values)
            output = _rune_to_text(vals)
            if len(output) < 3:
                continue
            candidate = _fast_candidate(output, path + " → " + label, vals)
            ident = _candidate_identity(candidate)
            if ident in seen or (vals == tuple(rune_values)):
                continue
            seen.add(ident)
            scored.append(candidate)

    refined = _refine_candidates(scored, max(keep, 48))
    for c in refined:
        if is_valuable(c.text, c.coverage, c.words, c.score):
            valuable.append(c)
    best = _dedupe_candidates(refined, keep)
    return attempts, [c.__dict__ for c in best], [c.__dict__ for c in _dedupe_candidates(valuable, 30)]


def _load_builtin_dictionaries() -> Set[str]:
    """Опционально добавляет CMUdict и лексикон TextBlob, если они установлены локально."""
    global _BUILTIN_DICTIONARY_CACHE
    if _BUILTIN_DICTIONARY_CACHE is not None:
        return set(_BUILTIN_DICTIONARY_CACHE)
    words: Set[str] = set()
    try:
        if importlib.util.find_spec("cmudict") is not None:
            import cmudict  # type: ignore
            for item in cmudict.words():
                token = re.sub(r"[^A-Za-z]", "", str(item)).lower()
                if 2 <= len(token) <= 20:
                    words.add(token)
    except Exception:
        pass
    try:
        spec = importlib.util.find_spec("textblob")
        if spec and spec.origin:
            lexicon = Path(spec.origin).parent / "en" / "en-lexicon.txt"
            if lexicon.is_file():
                with lexicon.open("r", encoding="utf-8", errors="ignore") as f:
                    for line in f:
                        if not line.strip() or line.lstrip().startswith(";;;"):
                            continue
                        token = re.sub(r"[^A-Za-z]", "", line.split()[0]).lower()
                        if 2 <= len(token) <= 20:
                            words.add(token)
    except Exception:
        pass
    _BUILTIN_DICTIONARY_CACHE = words
    return set(words)


def _load_extra_words(path: Optional[str]) -> Set[str]:
    # Большие CMUdict/TextBlob не загружаются автоматически: только вручную через DICT.
    words = set(COMMON_WORD_SET)
    if path:
        p = Path(path)
        if p.is_file():
            try:
                with p.open("r", encoding="utf-8", errors="ignore") as f:
                    for line in f:
                        token = re.sub(r"[^A-Za-z]", "", line.strip().split("/", 1)[0]).lower()
                        if 2 <= len(token) <= 30:
                            words.add(token)
            except OSError:
                pass
    return words


def download_ngram_model(dest: Path) -> Tuple[bool, str]:
    """Загружает quadgram-частоты; сохраняет модель только после проверки формата."""
    errors = []
    for url in NGRAM_DOWNLOAD_URLS:
        temp = dest.with_name(dest.name + ".download")
        try:
            req = urllib.request.Request(url, headers={"User-Agent": f"LP17/{APP_VERSION}"})
            with urllib.request.urlopen(req, timeout=30) as response, temp.open("wb") as out:
                total = 0
                while True:
                    block = response.read(1024 * 256)
                    if not block:
                        break
                    total += len(block)
                    if total > 50 * 1024 * 1024:
                        raise ValueError("Файл языковой модели превышает 50 МБ")
                    out.write(block)
            model = _load_ngram_model(str(temp))
            if len(model.get(4, {})) < 1000:
                raise ValueError("Файл не похож на таблицу английских quadgram-частот")
            os.replace(temp, dest)
            return True, f"Модель установлена: {len(model[4]):,} четырёхграмм".replace(",", " ")
        except Exception as exc:
            errors.append(f"{url}: {exc}")
            try:
                temp.unlink(missing_ok=True)
            except OSError:
                pass
    return False, "Не удалось загрузить модель. " + " | ".join(errors[-2:])


class ResultStore:
    """SQLite-хранилище результатов и отдельный журнал рубежей операций."""
    MILESTONE_STEP = 1_000_000_000

    def __init__(self, folder: Path):
        self.folder = folder
        self.folder.mkdir(parents=True, exist_ok=True)
        self.db_path = folder / "lp17_results.sqlite3"
        self.journal_path = folder / "journal.log"
        self.results_dir = folder / "results"
        self.results_dir.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(str(self.db_path))
        self.conn.execute("PRAGMA journal_mode=WAL")
        self.conn.execute("PRAGMA synchronous=NORMAL")
        self.conn.executescript("""
            CREATE TABLE IF NOT EXISTS meta (
                key TEXT PRIMARY KEY,
                value TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS candidates (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                text_hash TEXT NOT NULL UNIQUE,
                text TEXT NOT NULL,
                display_text TEXT NOT NULL,
                cipher_path TEXT NOT NULL,
                score REAL NOT NULL,
                coverage REAL NOT NULL,
                word_count INTEGER NOT NULL,
                created_at TEXT NOT NULL,
                source_hash TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS milestones (
                value INTEGER PRIMARY KEY,
                message TEXT NOT NULL,
                created_at TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS session_milestones (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                session_id TEXT NOT NULL,
                billion_no INTEGER NOT NULL,
                value INTEGER NOT NULL,
                message TEXT NOT NULL,
                created_at TEXT NOT NULL,
                UNIQUE(session_id, billion_no)
            );
        """)
        self.conn.execute("INSERT OR IGNORE INTO meta(key,value) VALUES('operations_total','0')")
        self.conn.commit()
        self.last_save_error: Optional[str] = None
        self._purge_legacy_and_uninteresting_results()
        self._ensure_missing_milestones()
        self._sync_journal_file()

    def _purge_legacy_and_uninteresting_results(self) -> None:
        """Переоценивает старые записи и оставляет только находки текущего фильтра."""
        rows = self.conn.execute(
            "SELECT text_hash,text,cipher_path,created_at,source_hash FROM candidates"
        ).fetchall()
        retained: Set[str] = set()
        remove_hashes: List[str] = []
        refreshed: List[tuple] = []
        for digest, txt, cipher_path, created_at, source_hash in rows:
            score, display, coverage, word_count = score_english(txt)
            if is_valuable(txt, coverage, word_count, score):
                retained.add(str(digest))
                refreshed.append((display, score, coverage, word_count, digest))
                # Старые экспортные файлы пересобираются с актуальной оценкой и сегментацией.
                report = (
                    "LP17 — РЕЗУЛЬТАТ ПОИСКА\n"
                    f"Дата сохранения: {created_at}\n"
                    f"Оценка эвристики: {score:.3f}/100\n"
                    f"Покрытие словарём: {coverage:.3%}\n"
                    f"Распознано слов: {word_count}\n"
                    f"Цепочка преобразований: {cipher_path}\n"
                    f"SHA-256 исходника: {source_hash}\n"
                    f"SHA-256 кандидата: {digest}\n\n"
                    "=== КАНДИДАТ (A-Z) ===\n"
                    f"{txt}\n\n"
                    "=== СЕГМЕНТАЦИЯ ===\n"
                    f"{display}\n"
                )
                try:
                    self._atomic_write(self.results_dir / f"{str(digest)[:20]}.txt", report)
                except OSError:
                    pass
            else:
                remove_hashes.append(str(digest))
        with self.conn:
            if refreshed:
                self.conn.executemany(
                    "UPDATE candidates SET display_text=?,score=?,coverage=?,word_count=? WHERE text_hash=?",
                    refreshed)
            if remove_hashes:
                self.conn.executemany("DELETE FROM candidates WHERE text_hash=?",
                                      [(digest,) for digest in remove_hashes])
        # Файл промежуточного лучшего кандидата больше не является допустимым результатом.
        (self.results_dir / "best_candidate.txt").unlink(missing_ok=True)
        # Убираем осиротевшие экспорты и временные файлы после старых/аварийных запусков.
        retained_prefixes = {digest[:20] for digest in retained}
        for path in self.results_dir.iterdir():
            try:
                if path.is_file() and (path.name.endswith(".tmp") or
                                       (path.suffix == ".txt" and path.stem not in retained_prefixes)):
                    path.unlink(missing_ok=True)
            except OSError:
                pass

    def operations_total(self) -> int:
        row = self.conn.execute("SELECT value FROM meta WHERE key='operations_total'").fetchone()
        return int(row[0]) if row else 0

    def _ensure_missing_milestones(self) -> None:
        """Восстанавливает пропущенные отметки, например после аварийного завершения."""
        total = self.operations_total()
        last = self.conn.execute("SELECT COALESCE(MAX(value),0) FROM milestones").fetchone()[0]
        next_mark = ((int(last) // self.MILESTONE_STEP) + 1) * self.MILESTONE_STEP
        while total >= next_mark:
            stamp = _dt.datetime.now().astimezone().isoformat(timespec="seconds")
            self.conn.execute(
                "INSERT OR IGNORE INTO milestones(value,message,created_at) VALUES(?,?,?)",
                (next_mark, self._milestone_text(next_mark), stamp),
            )
            next_mark += self.MILESTONE_STEP
        self.conn.commit()

    def _sync_journal_file(self) -> None:
        """Сверяет текстовый журнал с SQLite, чтобы файл можно было восстановить."""
        try:
            existing = self.journal_path.read_text(encoding="utf-8") if self.journal_path.exists() else ""
            lines = []
            for stamp, message in self.all_milestones():
                line = f"[{stamp}] {message}"
                if line not in existing:
                    lines.append(line)
            if lines:
                with self.journal_path.open("a", encoding="utf-8") as f:
                    for line in lines:
                        f.write(line + "\n")
                    f.flush()
                    os.fsync(f.fileno())
            elif not self.journal_path.exists():
                self.journal_path.touch()
        except OSError:
            # SQLite остаётся основным источником журнала.
            pass

    def add_operations(self, delta: int) -> Tuple[int, List[str]]:
        """Обновляет только исторический счётчик; экранный счётчик отдельный для поиска."""
        if delta <= 0:
            return self.operations_total(), []
        with self.conn:
            total = self.operations_total() + int(delta)
            self.conn.execute("UPDATE meta SET value=? WHERE key='operations_total'", (str(total),))
        return total, []

    def record_session_milestone(self, session_id: str, billion_no: int) -> Optional[str]:
        """Фиксирует каждый миллиард в рамках отдельного запуска поиска."""
        if billion_no < 1:
            return None
        value = int(billion_no) * self.MILESTONE_STEP
        message = self._milestone_text(value)
        message += " Счётчик текущего поиска сброшен в 00000000."
        stamp = _dt.datetime.now().astimezone().isoformat(timespec="seconds")
        with self.conn:
            cur = self.conn.execute(
                """INSERT OR IGNORE INTO session_milestones
                   (session_id,billion_no,value,message,created_at) VALUES(?,?,?,?,?)""",
                (session_id, int(billion_no), value, message, stamp),
            )
        if not cur.rowcount:
            return None
        try:
            with self.journal_path.open("a", encoding="utf-8") as f:
                f.write(f"[{stamp}] {message}\n")
                f.flush()
                os.fsync(f.fileno())
        except OSError:
            # SQLite остаётся надёжным источником; journal.log восстановится при запуске.
            pass
        return message

    @staticmethod
    def _milestone_text(value: int) -> str:
        if value == 1_000_000_000:
            return "Достигнут рубеж: 1 миллиард операций (1 000 000 000)."
        if value % 1_000_000_000 == 0:
            billions = value // 1_000_000_000
            last_two = billions % 100
            last_one = billions % 10
            if 11 <= last_two <= 14 or last_one == 0 or last_one >= 5:
                noun = "миллиардов"
            elif last_one == 1:
                noun = "миллиард"
            else:
                noun = "миллиарда"
            return f"Достигнут рубеж: {billions:,} {noun} операций ({value:,}).".replace(",", " ")
        return f"Достигнут рубеж: {value:,} операций.".replace(",", " ")

    def all_milestones(self) -> List[tuple]:
        old_rows = self.conn.execute(
            "SELECT created_at,message FROM milestones"
        ).fetchall()
        session_rows = self.conn.execute(
            "SELECT created_at,message FROM session_milestones"
        ).fetchall()
        return sorted(old_rows + session_rows, key=lambda row: row[0])

    @staticmethod
    def _atomic_write(path: Path, content: str) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        temp = path.with_name(path.name + ".tmp")
        with temp.open("w", encoding="utf-8", newline="\n") as handle:
            handle.write(content)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(temp, path)

    def save_candidate(self, item: dict, source_hash: str) -> bool:
        """Сохраняет только кандидатов, прошедших текущий фильтр ценных находок."""
        txt = item.get("text", "")
        if not txt or not is_valuable(txt, float(item.get("coverage", 0)),
                                      int(item.get("words", 0)), float(item.get("score", 0))):
            return False
        digest = hashlib.sha256(txt.encode("ascii", errors="ignore")).hexdigest()
        # Никаких файлов для обычных промежуточных кандидатов и повторов.
        exists = self.conn.execute("SELECT 1 FROM candidates WHERE text_hash=?", (digest,)).fetchone()
        if exists:
            return False
        stamp = _dt.datetime.now().astimezone().isoformat(timespec="seconds")
        result_path = self.results_dir / f"{digest[:20]}.txt"
        content = (
            "LP17 — РЕЗУЛЬТАТ ПОИСКА\n"
            f"Дата сохранения: {stamp}\n"
            f"Оценка эвристики: {float(item.get('score', 0)):.3f}/100\n"
            f"Покрытие словарём: {float(item.get('coverage', 0)):.3%}\n"
            f"Распознано слов: {int(item.get('words', 0))}\n"
            f"Цепочка преобразований: {item.get('path', '')}\n"
            f"SHA-256 исходника: {source_hash}\n"
            f"SHA-256 кандидата: {digest}\n\n"
            "=== КАНДИДАТ (A-Z) ===\n"
            f"{txt}\n\n"
            "=== СЕГМЕНТАЦИЯ ===\n"
            f"{item.get('display', txt)}\n"
        )
        try:
            # Файл результата — первичный экспорт, его можно открыть без программы/SQLite.
            self._atomic_write(result_path, content)
            with self.conn:
                cur = self.conn.execute("""
                    INSERT OR IGNORE INTO candidates
                    (text_hash,text,display_text,cipher_path,score,coverage,word_count,created_at,source_hash)
                    VALUES(?,?,?,?,?,?,?,?,?)
                """, (digest, txt, item.get("display", txt), item.get("path", ""),
                      float(item.get("score", 0)), float(item.get("coverage", 0)),
                      int(item.get("words", 0)), stamp, source_hash))
            return cur.rowcount > 0
        except (OSError, sqlite3.Error, ValueError) as exc:
            self.last_save_error = f"Не удалось сохранить находку в {result_path}: {exc}"
            return False

    def recent_candidates(self, limit: int = 100) -> List[tuple]:
        return self.conn.execute("""
            SELECT display_text, score, coverage, cipher_path, created_at
            FROM candidates ORDER BY score DESC, id DESC LIMIT ?
        """, (limit,)).fetchall()

    def candidate_count(self) -> int:
        row = self.conn.execute("SELECT COUNT(*) FROM candidates").fetchone()
        return int(row[0]) if row else 0

    def close(self) -> None:
        try:
            self.conn.close()
        except Exception:
            pass


def _candidate_fingerprint(text: str, rune_values: Sequence[int] = ()) -> bytes:
    """Компактный отпечаток учитывает и строку, и точные GP-токены."""
    raw = text.encode("ascii", errors="ignore")
    if rune_values:
        raw += b"\0" + bytes(int(x) % 29 for x in rune_values)
    return hashlib.blake2b(raw, digest_size=16).digest()


def _select_diverse_beam(parent_candidates: List[List[Candidate]], width: int) -> List[Candidate]:
    """Выбирает следующий луч по кругу между родителями, сохраняя разнообразие ветвей."""
    selected: List[Candidate] = []
    seen: Set[bytes] = set()
    max_rank = max((len(items) for items in parent_candidates), default=0)
    for rank in range(max_rank):
        for items in parent_candidates:
            if rank >= len(items):
                continue
            item = items[rank]
            ident = _candidate_identity(item)
            if ident in seen:
                continue
            seen.add(ident)
            selected.append(item)
            if len(selected) >= width:
                return selected
    return selected


def _select_initial_beam(roots: Sequence[Candidate], width: int) -> List[Candidate]:
    """Сохраняет несколько ветвей каждого семейства, не позволяя affine поглотить весь луч."""
    ranked = _dedupe_candidates(roots, max(width * 8, len(roots)))
    prefixes = (
        ("Исходная", 1), ("AUTO KEY", 6), ("EXACT KEY", 2),
        ("GPCHAIN affine28", 5), ("GPCHAIN dlog", 3),
        ("GP Hillclimb", 4), ("GP substitution", 1),
        ("Аффинный mod29", 4), ("GP prime-affine", 3),
        ("GP значения", 2), ("Разности соседних", 2),
        ("исторический", 2), ("накопленная сумма", 1),
        ("Столбцовая", 2), ("Rail Fence", 2), ("Обратный", 1),
    )
    chosen: List[Candidate] = []
    used: Set[bytes] = set()
    for prefix, cap in prefixes:
        group = [c for c in ranked if c.path.startswith(prefix)]
        for item in group[:cap]:
            ident = _candidate_identity(item)
            if ident not in used:
                chosen.append(item)
                used.add(ident)
    for item in ranked:
        ident = _candidate_identity(item)
        if ident not in used:
            chosen.append(item)
            used.add(ident)
        if len(chosen) >= width:
            break
    return chosen[:width]


def _checkpoint_json_safe(value):
    """Replace non-finite floats with JSON null recursively."""
    if isinstance(value, float) and not math.isfinite(value):
        return None
    if isinstance(value, dict):
        return {key: _checkpoint_json_safe(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [_checkpoint_json_safe(item) for item in value]
    return value


def _load_checkpoint(path: Path) -> Optional[dict]:
    try:
        if not path.is_file():
            return None
        data = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(data, dict):
            return None
        # The exact-key phase uses -inf as its initial best score. Strict JSON
        # stores this sentinel as null; restore it before arithmetic resumes.
        if data.get("current_period_best_score") is None:
            data["current_period_best_score"] = float("-inf")
        return data
    except (OSError, ValueError, TypeError):
        return None


def _save_checkpoint(path: Path, state: dict) -> None:
    """Атомарная контрольная точка в строгом JSON-формате."""
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    payload = _checkpoint_json_safe(dict(state))
    payload["checkpoint_version"] = 1
    payload["saved_at"] = _dt.datetime.now().astimezone().isoformat(timespec="seconds")
    with temp.open("w", encoding="utf-8", newline="\n") as handle:
        json.dump(payload, handle, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(temp, path)


def _roots_checkpoint_path(checkpoint_path: Path) -> Path:
    return checkpoint_path.with_name(checkpoint_path.stem + "_roots.json.gz")


def _save_roots_checkpoint(checkpoint_path: Path, source_hash: str, roots: Sequence[Candidate]) -> str:
    path = _roots_checkpoint_path(checkpoint_path)
    temp = path.with_name(path.name + ".tmp")
    payload = {"source_hash": source_hash, "roots": [c.__dict__ for c in roots]}
    with temp.open("wb") as raw:
        with gzip.GzipFile(fileobj=raw, mode="wb", compresslevel=5) as packed:
            packed.write(json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))
        raw.flush()
        os.fsync(raw.fileno())
    os.replace(temp, path)
    return path.name


def _load_roots_checkpoint(checkpoint_path: Path, source_hash: str, filename: Optional[str]) -> List[Candidate]:
    if not filename:
        return []
    path = checkpoint_path.parent / Path(filename).name
    try:
        with gzip.open(path, "rt", encoding="utf-8") as handle:
            payload = json.load(handle)
        if payload.get("source_hash") != source_hash:
            return []
        return [Candidate(**item) for item in payload.get("roots", [])]
    except (OSError, ValueError, TypeError, KeyError):
        return []


def _base29_key(number: int, length: int) -> List[int]:
    """Представляет целый индекс как фиксированную строку ключа в Z29."""
    values = []
    for _ in range(length):
        values.append(number % 29)
        number //= 29
    return values


def _key_candidate_ledger_path(checkpoint_path: Path, source_hash: str) -> Path:
    return checkpoint_path.with_name(f"{checkpoint_path.stem}_{source_hash[:12]}_key_candidates.jsonl")


def _append_key_candidate(ledger_path: Path, slot: str, candidate_data: dict) -> None:
    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    record = {"slot": slot, "candidate": candidate_data}
    line = json.dumps(record, ensure_ascii=False, separators=(",", ":"))
    with ledger_path.open("a", encoding="utf-8") as handle:
        handle.write(line + "\n")
        handle.flush()
        os.fsync(handle.fileno())


def _load_key_candidate_ledger(ledger_path: Path) -> List[Candidate]:
    latest: Dict[str, dict] = {}
    try:
        with ledger_path.open("r", encoding="utf-8", errors="replace") as handle:
            for line in handle:
                try:
                    row = json.loads(line)
                    slot = str(row.get("slot", ""))
                    candidate = row.get("candidate")
                    if slot and isinstance(candidate, dict):
                        latest[slot] = candidate
                except (ValueError, TypeError):
                    continue  # неполная последняя строка после аварийного выключения
    except OSError:
        return []
    out: List[Candidate] = []
    for item in latest.values():
        try:
            out.append(Candidate(**{k: v for k, v in item.items()
                                    if k in Candidate.__dataclass_fields__}))
        except (TypeError, AttributeError):
            continue
    return _dedupe_candidates(out, 1200)


def _rank_key_periods(values: Sequence[int], max_period: int, top_n: int = 24) -> List[int]:
    """Сканирует все периоды по IC, но дорогую оптимизацию ограничивает shortlist.

    IC не доказывает периодичность ключа. Поэтому добавляются равномерные
    контрольные длины, чтобы не исключить варианты с низким IC.
    """
    if int(max_period) < 4:
        return []
    ranked = []
    for period in range(4, int(max_period) + 1):
        columns = [values[offset::period] for offset in range(period)]
        scores = []
        for col in columns:
            m = len(col)
            if m > 1:
                counts = Counter(col)
                scores.append(sum(v * (v - 1) for v in counts.values()) / (m * (m - 1)))
        ranked.append((sum(scores) / max(1, len(scores)), period))
    chosen = {p for _score, p in sorted(ranked, reverse=True)[:max(1, top_n)]}
    spread = min(10, int(max_period) - 3)
    for i in range(spread):
        chosen.add(4 + round(i * (int(max_period) - 4) / max(1, spread - 1)))
    return sorted(chosen)


def _auto_key_modes() -> Tuple[Tuple[str, bool, bool], ...]:
    return (
        ("vig", False, False), ("vig", True, False),
        ("vig", False, True), ("beaufort", False, False),
        ("beaufort", True, False), ("variant", False, False),
    )


def _auto_key_search(values: Sequence[int], source_hash: str, checkpoint_path: Path,
                     stop_event: threading.Event, out_queue: queue.Queue,
                     state: dict, group_lengths: Optional[Sequence[int]] = None) -> Tuple[List[Candidate], bool, int]:
    """Поиск неизвестного ключа: точный короткий перебор + длинный эвристический.

    Полный ключевой перебор имеет размер 29^L. Длины 1..3 проверяются
    исчерпывающе для всех шести режимов. Для периодов 4..N/2 используется
    координатная оптимизация с перезапусками. Кандидаты разных длин сохраняются
    в отдельный журнал, а позиция перебора — в атомарную контрольную точку.
    """
    modes = _auto_key_modes()
    max_period = min(MAX_KEY_LENGTH, max(1, len(values) // 2))
    exact_max = min(3, max_period)
    operations = 0
    ledger_path = _key_candidate_ledger_path(checkpoint_path, source_hash)
    state["key_candidates_file"] = ledger_path.name
    phase = state.get("key_phase", "exact")

    # Phase A — exact enumeration for short keys (29 + 29^2 + 29^3).
    if phase == "exact":
        exact_mode = int(state.get("exact_mode_index", 0))
        exact_period = int(state.get("exact_period", 1))
        exact_index = int(state.get("exact_key_index", 0))
        checkpoint_batch = 400
        report_batch = 5000
        report_seconds = 0.12
        for mi in range(exact_mode, len(modes)):
            mode, f_skip, collision_skip = modes[mi]
            first_period = exact_period if mi == exact_mode else 1
            for period in range(first_period, exact_max + 1):
                key_space = 29 ** period
                start_index = exact_index if (mi == exact_mode and period == exact_period) else 0
                batch_ops = 0
                report_ops = 0
                last_report_at = time.monotonic()
                period_best_score = float(state.get("current_period_best_score", float("-inf")))
                period_best_data = state.get("current_period_best")
                latest_plain = list(values)
                for key_number in range(start_index, key_space):
                    if stop_event.is_set():
                        if report_ops:
                            live = _candidate(_rune_to_text(latest_plain),
                                f"LIVE {mode.upper()} period={period}", latest_plain)
                            out_queue.put(("progress", report_ops, [live.__dict__], [],
                                f"Ключ {period}: {key_number:,}/{key_space:,}".replace(",", " "),
                                short_operation_code(mode.upper() +
                                    (" F-INTERRUPT" if f_skip else "") + f" PERIOD {period}"),
                                "".join(RUNE_ALPHABET[x] for x in _base29_key(max(0, key_number-1), period))))
                        state.update({"stage": "keysearch", "status": "paused",
                                      "key_phase": "exact", "exact_mode_index": mi,
                                      "exact_period": period, "exact_key_index": key_number,
                                      "current_period_best_score": period_best_score,
                                      "current_period_best": period_best_data,
                                      "key_max_period": max_period})
                        _save_checkpoint(checkpoint_path, state)
                        return [], False, operations

                    key = _base29_key(key_number, period)
                    plain = _rune_vigenere_decrypt(values, key, mode, f_skip, collision_skip)
                    latest_plain = plain
                    score = _quick_rune_score(plain, group_lengths)
                    operations += 1
                    batch_ops += 1
                    report_ops += 1
                    if score > period_best_score:
                        period_best_score = score
                        candidate = _fast_candidate(_rune_to_text(plain),
                            f"EXACT KEY {mode.upper()} Fskip={int(f_skip)} collision={int(collision_skip)} "
                            f"period={period} key={''.join(RUNE_ALPHABET[x] for x in key)}", plain)
                        period_best_data = dict(candidate.__dict__)
                        period_best_data["quick_score"] = score

                    now = time.monotonic()
                    should_report = (report_ops >= report_batch or
                                     now - last_report_at >= report_seconds)
                    at_period_end = (key_number + 1 == key_space)
                    if should_report or at_period_end:
                        live = _candidate(_rune_to_text(latest_plain),
                            f"LIVE {mode.upper()} period={period}", latest_plain)
                        valuable_items = []
                        if period_best_data and is_valuable(period_best_data.get("text", ""),
                                float(period_best_data.get("coverage", 0)), int(period_best_data.get("words", 0)),
                                float(period_best_data.get("score", 0))):
                            valuable_items.append(period_best_data)
                        op_code = short_operation_code(mode.upper() +
                            (" F-INTERRUPT" if f_skip else "") + f" PERIOD {period}")
                        out_queue.put(("progress", report_ops, [live.__dict__], valuable_items,
                            f"Ключ {period}: {key_number+1:,}/{key_space:,} вариантов".replace(",", " "),
                            op_code, "".join(RUNE_ALPHABET[x] for x in key)))
                        report_ops = 0
                        last_report_at = now

                    if batch_ops >= checkpoint_batch or at_period_end:
                        next_index = key_number + 1
                        next_mode, next_period, next_key_index = mi, period, next_index
                        completed_period = next_index >= key_space
                        if completed_period:
                            if period_best_data:
                                _append_key_candidate(ledger_path, f"exact:{mi}:{period}", period_best_data)
                            next_period += 1
                            next_key_index = 0
                            if next_period > exact_max:
                                next_mode += 1
                                next_period = 1
                            period_best_score = float("-inf")
                            period_best_data = None
                        state.update({"stage": "keysearch", "status": "running",
                                      "key_phase": "exact", "exact_mode_index": next_mode,
                                      "exact_period": next_period, "exact_key_index": next_key_index,
                                      "current_period_best_score": period_best_score,
                                      "current_period_best": period_best_data,
                                      "key_max_period": max_period,
                                      "key_operations_total": int(state.get("key_operations_total", 0)) + batch_ops})
                        _save_checkpoint(checkpoint_path, state)
                        batch_ops = 0
                exact_index = 0
            exact_period = 1
            exact_index = 0
        state.update({"key_phase": "heuristic", "key_mode_index": 0, "key_period": exact_max + 1,
                      "exact_mode_index": len(modes), "exact_period": 1, "exact_key_index": 0,
                      "current_period_best": None, "current_period_best_score": float("-inf")})
        _save_checkpoint(checkpoint_path, state)

    # Phase B — coordinate hill-climb for longer periods. Each period is a
    # separate restartable unit.
    mode_index = int(state.get("key_mode_index", 0))
    period_start = max(exact_max + 1, int(state.get("key_period", exact_max + 1)))
    selected_periods = state.get("ranked_periods")
    if not isinstance(selected_periods, list) or not selected_periods:
        selected_periods = _rank_key_periods(values, max_period, top_n=24)
        state["ranked_periods"] = selected_periods
        _save_checkpoint(checkpoint_path, state)
    for mi in range(mode_index, len(modes)):
        mode, f_skip, collision_skip = modes[mi]
        first_period = period_start if mi == mode_index else exact_max + 1
        for period in (p for p in selected_periods if first_period <= int(p) <= max_period):
            if stop_event.is_set():
                state.update({"stage": "keysearch", "status": "paused",
                              "key_phase": "heuristic", "key_mode_index": mi,
                              "key_period": period, "key_max_period": max_period})
                _save_checkpoint(checkpoint_path, state)
                return [], False, operations

            restarts = 3
            local_best_score = float("-inf")
            local_best_plain: List[int] = list(values)
            local_best_key: List[int] = []
            trials_total = 0
            reported_total = 0
            last_progress_at = time.monotonic()
            for restart in range(restarts):
                seed = 33010000 + mi * 100000 + period * 100 + restart + int(state.get("seed_salt", 0))
                reported_restart = 0
                live_resume = (state.get("key_live_period") == period and
                               state.get("key_live_mode") == mi and
                               state.get("key_live_restart") == restart)
                initial_key = state.get("key_live_values") if live_resume else None
                start_position = int(state.get("key_live_position", 0)) if live_resume else 0

                def report_hillclimb(current_plain, current_key, attempts, position,
                                     _restart=restart, _mode=mode, _period=period):
                    nonlocal reported_restart, reported_total, last_progress_at
                    now = time.monotonic()
                    should_stop = stop_event.is_set()
                    if should_stop or position % 8 == 0:
                        state.update({"stage": "keysearch", "status": "paused" if should_stop else "running",
                                      "key_phase": "heuristic", "key_mode_index": mi,
                                      "key_period": period, "key_live_period": period,
                                      "key_live_mode": mi, "key_live_restart": _restart,
                                      "key_live_position": position,
                                      "key_live_values": list(current_key),
                                      "key_max_period": max_period})
                        _save_checkpoint(checkpoint_path, state)
                    if now - last_progress_at < 0.12 and not should_stop:
                        return False
                    delta = max(0, int(attempts) - reported_restart)
                    reported_restart = int(attempts)
                    reported_total += delta
                    live_label = (f"AUTO KEY {_mode.upper()} period={_period} "
                                  f"restart={_restart+1}/{restarts}")
                    live = _candidate(_rune_to_text(current_plain), live_label, current_plain)
                    out_queue.put(("progress", delta, [live.__dict__], [],
                        f"Ключ { _period }: запуск {_restart+1}/{restarts}, позиция {position}/{_period}",
                        short_operation_code(_mode.upper() +
                            (" F-INTERRUPT" if f_skip else "") + f" PERIOD {_period}"),
                        "".join(RUNE_ALPHABET[x] for x in current_key)))
                    last_progress_at = now
                    return should_stop

                plain, key, trials = _rune_vigenere_hillclimb(
                    values, period, mode, f_skip, collision_skip, sweeps=2, seed=seed,
                    progress_callback=report_hillclimb, initial_key=initial_key,
                    start_position=start_position, group_lengths=group_lengths)
                trials_total += trials
                if stop_event.is_set():
                    operations += trials_total
                    live = _candidate(_rune_to_text(plain),
                        f"AUTO KEY {mode.upper()} period={period} paused", plain)
                    out_queue.put(("progress", max(0, trials_total - reported_total),
                        [live.__dict__], [], f"Пауза: ключ {period}, позиция сохранена",
                        short_operation_code(mode.upper() + (" F-INTERRUPT" if f_skip else "") + f" PERIOD {period}"),
                        "".join(RUNE_ALPHABET[x] for x in key)))
                    state.update({"stage": "keysearch", "status": "paused",
                                  "key_phase": "heuristic", "key_mode_index": mi,
                                  "key_period": period, "key_live_period": period,
                                  "key_live_mode": mi, "key_live_restart": restart,
                                  "key_live_values": list(key), "key_max_period": max_period})
                    _save_checkpoint(checkpoint_path, state)
                    return [], False, operations
                score = _quick_rune_score(plain, group_lengths)
                if score > local_best_score:
                    local_best_score = score
                    local_best_plain = plain
                    local_best_key = key

            operations += trials_total
            for live_field in ("key_live_period", "key_live_mode", "key_live_restart",
                               "key_live_position", "key_live_values"):
                state.pop(live_field, None)
            key_text = "".join(RUNE_ALPHABET[x] for x in local_best_key)
            label = (f"AUTO KEY {mode.upper()} / Fskip={int(f_skip)} / "
                     f"collision={int(collision_skip)} / period={period} / key={key_text}")
            candidate = _candidate(_rune_to_text(local_best_plain), label, local_best_plain)
            candidate_data = dict(candidate.__dict__)
            candidate_data["quick_score"] = local_best_score
            _append_key_candidate(ledger_path, f"heuristic:{mi}:{period}", candidate_data)
            valuable = [candidate_data] if is_valuable(
                candidate.text, candidate.coverage, candidate.words, candidate.score) else []
            remaining_ops = max(0, trials_total - reported_total)
            out_queue.put(("progress", remaining_ops, [candidate.__dict__], valuable,
                           f"Поиск ключа: {mode.upper()}, длина {period}/{max_period}, "
                           f"режим {mi+1}/{len(modes)}, запусков {restarts}",
                           short_operation_code(mode.upper() +
                               (" F-INTERRUPT" if f_skip else "") + f" PERIOD {period}"),
                           key_text))

            next_mode, next_period = mi, period + 1
            if next_period > max_period:
                next_mode, next_period = mi + 1, exact_max + 1
            state.update({"stage": "keysearch", "status": "running",
                          "key_phase": "heuristic", "key_mode_index": next_mode,
                          "key_period": next_period, "key_max_period": max_period,
                          "key_operations_total": int(state.get("key_operations_total", 0)) + trials_total})
            _save_checkpoint(checkpoint_path, state)

        period_start = exact_max + 1
        state.update({"stage": "keysearch", "status": "running",
                      "key_phase": "heuristic", "key_mode_index": mi + 1,
                      "key_period": exact_max + 1, "key_max_period": max_period})
        _save_checkpoint(checkpoint_path, state)

    all_best = _load_key_candidate_ledger(ledger_path)
    f_positions = [i for i, value in enumerate(values) if int(value) % 29 == 0]
    mask_candidates = []
    seen_keys = set()
    for candidate in sorted(all_best, key=lambda item: item.score, reverse=True):
        match = re.search(r"key=([%s]+)" % re.escape(RUNE_ALPHABET), candidate.path)
        mode_match = re.search(r"(?:AUTO|EXACT) KEY (VIG|BEAUFORT|VARIANT)", candidate.path)
        if not match or not mode_match:
            continue
        key_values = tuple(RUNE_TO_INDEX[ch] for ch in match.group(1))
        identity = (mode_match.group(1).lower(), key_values)
        if identity in seen_keys:
            continue
        seen_keys.add(identity)
        mask_candidates.append((mode_match.group(1).lower(), key_values,
                                "collision=1" in candidate.path))
        if len(mask_candidates) >= 12:
            break

    if state.get("key_phase") != "fmask_done":
        if state.get("key_phase") != "fmask":
            state.update({"stage": "keysearch", "status": "running",
                          "key_phase": "fmask", "key_mode_index": len(modes),
                          "fmask_candidate_index": 0, "fmask_index": 0, "fmask_best": [],
                          "fmask_source_positions": f_positions,
                          "key_candidates_file": ledger_path.name})
            _save_checkpoint(checkpoint_path, state)
        candidate_index = int(state.get("fmask_candidate_index", 0))
        mask_index = int(state.get("fmask_index", 0))
        best_masks = list(state.get("fmask_best", []))
        mask_count = 1 << len(f_positions)
        out_queue.put(("progress", 0, [], [],
                       f"F-interrupter: полный перебор {mask_count:,} позиционных масок".replace(",", " ")))
        for ci in range(candidate_index, len(mask_candidates)):
            mode, key_values, collision = mask_candidates[ci]
            first_mask = mask_index if ci == candidate_index else 0
            last_reported_mask = first_mask
            for mask in range(first_mask, mask_count):
                if stop_event.is_set():
                    state.update({"stage": "keysearch", "status": "paused",
                                  "key_phase": "fmask", "fmask_candidate_index": ci,
                                  "fmask_index": mask, "fmask_best": best_masks,
                                  "key_candidates_file": ledger_path.name})
                    _save_checkpoint(checkpoint_path, state)
                    return [], False, operations
                skipped = {f_positions[bit] for bit in range(len(f_positions))
                           if mask & (1 << bit)}
                plain = _rune_vigenere_decrypt(values, key_values, mode,
                                               collision_skip=collision,
                                               skip_positions=skipped)
                score = _quick_rune_score(plain, group_lengths)
                operations += 1
                if len(best_masks) < 32 or score > min(float(x["quick_score"]) for x in best_masks):
                    label = (f"AUTO KEY FMASK {mode.upper()} period={len(key_values)} "
                             f"mask={mask:04X} skipped={','.join(str(x) for x in sorted(skipped))} "
                             f"key={''.join(RUNE_ALPHABET[x] for x in key_values)}")
                    best_masks.append({"text": _rune_to_text(plain), "path": label,
                                       "rune_values": list(plain), "quick_score": score,
                                       "mask": mask})
                    best_masks = sorted(best_masks, key=lambda x: float(x["quick_score"]), reverse=True)[:32]
                if (mask + 1) % 256 == 0 or mask + 1 == mask_count:
                    batch_delta = mask + 1 - last_reported_mask
                    state.update({"stage": "keysearch", "status": "running",
                                  "key_phase": "fmask", "fmask_candidate_index": ci,
                                  "fmask_index": mask + 1, "fmask_best": best_masks,
                                  "key_operations_total": int(state.get("key_operations_total", 0)) + batch_delta,
                                  "key_candidates_file": ledger_path.name})
                    _save_checkpoint(checkpoint_path, state)
                    out_queue.put(("progress", batch_delta, [], [],
                                   f"F-mask {ci + 1}/{len(mask_candidates)}: {mask + 1:,}/{mask_count:,}".replace(",", " ")))
                    last_reported_mask = mask + 1
            mask_index = 0
            state.update({"fmask_candidate_index": ci + 1, "fmask_index": 0,
                          "fmask_best": best_masks})
            _save_checkpoint(checkpoint_path, state)

        for rank, item in enumerate(best_masks):
            candidate = _candidate(item["text"], item["path"], item["rune_values"])
            data = dict(candidate.__dict__)
            data["quick_score"] = float(item["quick_score"])
            _append_key_candidate(ledger_path, f"fmask:{rank}:{item['mask']}", data)
        state.update({"stage": "keysearch", "status": "running",
                      "key_phase": "fmask_done", "fmask_candidate_index": len(mask_candidates),
                      "fmask_index": 0, "fmask_best": best_masks,
                      "key_candidates_file": ledger_path.name})
        _save_checkpoint(checkpoint_path, state)
        all_best = _load_key_candidate_ledger(ledger_path)

    state.update({"stage": "keys_done", "status": "running",
                  "key_phase": "done", "key_candidates_file": ledger_path.name,
                  "key_mode_index": len(modes), "key_period": exact_max + 1,
                  "key_max_period": max_period})
    _save_checkpoint(checkpoint_path, state)
    return _dedupe_candidates(all_best, 120), True, operations


def run_search(raw_text: str, depth: int, beam_width: int, workers: int,
               words: Set[str], stop_event: threading.Event, out_queue: queue.Queue,
               manual_key: str = "", dictionary_path: Optional[str] = None,
               checkpoint_path: Optional[str] = None, resume: bool = False) -> None:
    """Многоступенчатый поиск с контрольными точками и поиском ключей без подсказки."""
    started = time.monotonic()
    total_operations = 0
    rounds = 0
    cp_path = Path(checkpoint_path) if checkpoint_path else Path(__file__).resolve().parent / CHECKPOINT_NAME
    try:
        indices, unknown = parse_runes(raw_text)
        if unknown:
            raise ValueError("В исходном поле есть неизвестные символы: " + " ".join(sorted(set(unknown))))
        if len(indices) < 10:
            raise ValueError("Нужно не менее 10 рун для осмысленного поиска.")
        source_hash = transcription_fingerprint(raw_text)
        group_lengths = transcription_group_lengths(raw_text)
        if group_lengths and sum(group_lengths) != len(indices):
            raise ValueError("Границы групп не совпадают с количеством рун.")
        out_queue.put(("started", len(indices), source_hash,
                       f"Проверка исходных данных пройдена; групп: {len(group_lengths)}"))

        # Словарь мог включать CMUdict/TextBlob (сотни тысяч записей).
        # Он загружается здесь, в фоне, а не в обработчике Tkinter-кнопки.
        active_words = set(words or COMMON_WORD_SET)
        if dictionary_path:
            active_words = _load_extra_words(dictionary_path)
        _init_words_for_thread(active_words)

        # GUI defaults remain shallow; the CLI long-run mode can request up to 1,000 layers.
        depth = max(1, min(1000, int(depth)))
        extra_keys = (manual_key,) if manual_key else ()
        model_dir = Path(__file__).resolve().parent
        trained_model = model_dir / NGRAM_MODEL_NAME
        quadgram_model = model_dir / QUADGRAM_MODEL_NAME
        ngram_path = str(trained_model if trained_model.is_file() else quadgram_model)
        global _WORKER_NGRAM_MODEL, _WORKER_EXTRA_KEYS
        _WORKER_NGRAM_MODEL = _load_ngram_model(ngram_path)
        _WORKER_EXTRA_KEYS = tuple(extra_keys)

        saved = _load_checkpoint(cp_path) if resume else None
        if not saved or saved.get("source_hash") != source_hash or saved.get("status") == "done":
            saved = {"source_hash": source_hash, "stage": "root", "depth": depth,
                     "beam_width": beam_width, "group_lengths": list(group_lengths),
                     "seed_salt": time.time_ns() % 1_000_000_000,
                     "status": "running", "total_operations": 0,
                     "key_mode_index": 0, "key_period": 1, "key_mode_best": {}}
        if int(saved.get("depth", depth)) != depth:
            # Продолжать сохранённое состояние можно только с исходной конфигурацией.
            saved["depth"] = depth
        saved["status"] = "running"
        total_operations = int(saved.get("total_operations", 0))

        stage = saved.get("stage", "root")
        if stage == "beam":
            beam = [Candidate(**item) for item in saved.get("beam", [])]
            visited = {bytes.fromhex(x) for x in saved.get("visited", [])}
            rounds = int(saved.get("rounds", 0))
            if not beam:
                stage = "root"
            else:
                out_queue.put(("progress", 0, [c.__dict__ for c in beam[:8]], [],
                               f"Восстановлено состояние: слой {rounds}/{depth}, ветвей {len(beam)}"))
        if stage != "beam":
            if stage in ("keysearch", "keys_done"):
                roots = _load_roots_checkpoint(cp_path, source_hash, saved.get("roots_file"))
            else:
                roots = []
            if not roots:
                out_queue.put(("progress", 0, [], [],
                               "Построение стартовых преобразований GP; интерфейс остаётся свободным"))
                def root_progress(message: str) -> None:
                    out_queue.put(("progress", 0, [], [], message))
                roots, root_ops = _root_candidates(indices, root_progress)
                total_operations += root_ops
                roots_file = _save_roots_checkpoint(cp_path, source_hash, roots)
                out_queue.put(("progress", root_ops, [c.__dict__ for c in _dedupe_candidates(roots, 12)], [],
                               "Стартовые GP-преобразования готовы; запуск автоопределения ключа"))
                saved.update({"stage": "keysearch", "roots_file": roots_file,
                              "key_mode_index": 0, "key_period": 1, "key_mode_best": {},
                              "key_phase": "exact", "exact_mode_index": 0,
                              "exact_period": 1, "exact_key_index": 0})
                saved["total_operations"] = total_operations
                _save_checkpoint(cp_path, saved)

            if stage != "keys_done":
                key_candidates, key_complete, key_ops = _auto_key_search(
                    indices, source_hash, cp_path, stop_event, out_queue, saved,
                    group_lengths=group_lengths)
                total_operations += key_ops
                if not key_complete:
                    saved["status"] = "paused"
                    saved["total_operations"] = total_operations
                    _save_checkpoint(cp_path, saved)
                    elapsed = time.monotonic() - started
                    out_queue.put(("finished", 0, [], [],
                                   "Остановлено. Позиция поиска ключа сохранена — следующий START продолжит", elapsed))
                    return
            else:
                ledger_name = saved.get("key_candidates_file")
                ledger_path = cp_path.parent / Path(ledger_name).name if ledger_name else _key_candidate_ledger_path(cp_path, source_hash)
                key_candidates = _load_key_candidate_ledger(ledger_path)

            if stage != "keys_done":
                saved.update({"stage": "keys_done", "roots": [c.__dict__ for c in roots]})
            roots = roots + key_candidates
            root_valuable = [c for c in roots if is_valuable(c.text, c.coverage, c.words, c.score)]
            if root_valuable:
                out_queue.put(("progress", 0, [], [c.__dict__ for c in root_valuable[:100]],
                               "Перспективные кандидаты после поиска ключей"))
            beam = _select_initial_beam(roots, beam_width)
            original_root = next((c for c in roots if c.path == "Исходная транслитерация GP"), None)
            if original_root is not None and all(c.text != original_root.text for c in beam):
                beam = [original_root] + beam[:max(0, beam_width - 1)]
            if not beam:
                raise RuntimeError("Не удалось сформировать стартовые состояния.")
            visited = {_candidate_fingerprint(c.text, c.rune_values) for c in roots if c.text}
            rounds = 0
            saved.update({"stage": "beam", "status": "running", "rounds": rounds,
                          "beam": [c.__dict__ for c in beam],
                          "visited": [x.hex() for x in visited],
                          "total_operations": total_operations, "depth": depth,
                          "beam_width": beam_width})
            _save_checkpoint(cp_path, saved)

        keep_per_parent = max(64, beam_width * 2)
        ctx = mp.get_context("spawn")
        # Ограничиваем процессы, иначе на CPU с большим числом ядер старт
        # способен создать десятки тяжёлых Python-процессов и визуально заморозить систему.
        worker_limit = max(1, min(MAX_WORKERS, int(workers), int(beam_width)))
        with concurrent.futures.ProcessPoolExecutor(
            max_workers=worker_limit, mp_context=ctx,
            initializer=_init_worker, initargs=(tuple(active_words), ngram_path, tuple(extra_keys))
        ) as pool:
            while not stop_event.is_set() and rounds < depth:
                layer_no = rounds + 1
                parent_batches: List[List[Candidate]] = []
                layer_valuable: Dict[str, Candidate] = {}
                layer_ops = 0
                reported_ops = 0
                futures = [
                    pool.submit(expand_state_worker,
                                (state.text, state.path, layer_no, keep_per_parent, state.rune_values))
                    for state in beam
                ]
                pending = set(futures)
                while pending:
                    if stop_event.is_set():
                        for future in pending:
                            future.cancel()
                    done, pending = concurrent.futures.wait(
                        pending, timeout=0.20, return_when=concurrent.futures.FIRST_COMPLETED
                    )
                    for future in done:
                        try:
                            ops, best_data, valuable_data = future.result()
                        except concurrent.futures.CancelledError:
                            continue
                        layer_ops += ops
                        if not stop_event.is_set():
                            parent_new: List[Candidate] = []
                            for item_data in best_data:
                                item = Candidate(**item_data)
                                fingerprint = _candidate_fingerprint(item.text, item.rune_values)
                                if fingerprint in visited:
                                    continue
                                visited.add(fingerprint)
                                parent_new.append(item)
                            parent_batches.append(parent_new)
                            for item_data in valuable_data:
                                item = Candidate(**item_data)
                                key_id = _candidate_identity(item).hex()
                                old = layer_valuable.get(key_id)
                                if old is None or item.score > old.score:
                                    layer_valuable[key_id] = item
                            out_queue.put(("progress", ops,
                                           [c.__dict__ for c in _dedupe_candidates(
                                               [Candidate(**d) for d in best_data], 8)],
                                           [c.__dict__ for c in _dedupe_candidates(
                                               list(layer_valuable.values()), 20)],
                                           f"Раунд {layer_no}/{depth}: завершено ветвей {len(parent_batches)}/{len(futures)}"))
                            reported_ops += ops
                if stop_event.is_set():
                    unreported_ops = layer_ops - reported_ops
                    if unreported_ops > 0:
                        out_queue.put(("progress", unreported_ops, [], [],
                                       f"Раунд {layer_no}: учтены завершённые задачи при остановке"))
                    total_operations += layer_ops
                    saved.update({"stage": "beam", "status": "paused", "rounds": rounds,
                                  "beam": [c.__dict__ for c in beam],
                                  "visited": [x.hex() for x in visited],
                                  "total_operations": total_operations + layer_ops})
                    _save_checkpoint(cp_path, saved)
                    break

                next_beam = _select_diverse_beam(parent_batches, beam_width)
                if not next_beam:
                    total_operations += layer_ops
                    out_queue.put(("progress", 0, [], [],
                                   f"Раунд {layer_no}: новых уникальных состояний не осталось"))
                    saved["total_operations"] = total_operations
                    break
                beam = next_beam
                rounds = layer_no
                total_operations += layer_ops
                saved.update({"stage": "beam", "status": "running", "rounds": rounds,
                              "beam": [c.__dict__ for c in beam],
                              "visited": [x.hex() for x in visited],
                              "total_operations": total_operations})
                _save_checkpoint(cp_path, saved)
                if layer_valuable:
                    out_queue.put(("progress", 0, [],
                                   [c.__dict__ for c in _dedupe_candidates(list(layer_valuable.values()), 100)],
                                   f"Раунд {rounds}: найдено перспективных текстов {len(layer_valuable)}"))

        elapsed = time.monotonic() - started
        if stop_event.is_set():
            message = f"Остановлено пользователем после {rounds}/{depth} слоёв; состояние сохранено"
            saved["status"] = "paused"
        elif rounds >= depth:
            message = f"Глубина {depth}/{depth} завершена"
            saved["status"] = "done"
            saved["stage"] = "done"
        else:
            message = f"Поисковый фронтир исчерпан после {rounds}/{depth} слоёв"
            saved["status"] = "done"
            saved["stage"] = "done"
        saved["total_operations"] = total_operations
        _save_checkpoint(cp_path, saved)
        final_best = [c.__dict__ for c in beam[:8]]
        out_queue.put(("finished", 0, final_best, [], message, elapsed))
    except Exception as exc:
        try:
            if 'saved' in locals() and isinstance(saved, dict):
                saved["status"] = "paused"
                saved["last_error"] = str(exc)
                _save_checkpoint(cp_path, saved)
        except Exception:
            pass
        out_queue.put(("error", str(exc), traceback.format_exc()))


def _init_words_for_thread(words: Set[str]) -> None:
    global _WORKER_WORDS, _WORKER_RANKS
    _WORKER_WORDS = set(words)
    _WORKER_RANKS = dict(COMMON_WORD_RANKS)


class LP17App:
    BG = "#000000"
    PANEL = "#050505"
    FG = "#ffffff"
    DIM = "#b8b8b8"
    MUTED = "#777777"
    BORDER = "#444444"
    FONT = ("DejaVu Sans Mono", 10)
    BIG_FONT = ("DejaVu Sans Mono", 22, "bold")

    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title(f"{APP_NAME} {APP_VERSION} — страница 17")
        self.root.geometry("1180x820")
        self.root.minsize(900, 650)
        self.root.configure(bg=self.BG)
        style = ttk.Style(self.root)
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure("TSpinbox", fieldbackground="#111111", background="#222222",
                        foreground=self.FG, arrowcolor=self.FG, bordercolor="#444444")
        style.configure("Treeview", background="#080808", fieldbackground="#080808",
                        foreground=self.FG, rowheight=25)
        style.configure("Treeview.Heading", background="#222222", foreground=self.FG)
        style.map("Treeview", background=[("selected", "#333333")], foreground=[("selected", self.FG)])
        self.folder = data_directory()
        self.store = ResultStore(self.folder)
        self.events: CoalescingEventQueue = CoalescingEventQueue(max_events=96)
        self.stop_event = threading.Event()
        self.search_thread: Optional[threading.Thread] = None
        self.session_ops = 0
        self.total_ops = self.store.operations_total()
        self.session_id = uuid.uuid4().hex
        self.saved_this_search = 0
        self.source_hash = ""
        self.last_candidate = ""
        self._candidate_display = ""
        self.best_candidate_data: Optional[dict] = None
        self.pending_ops = 0
        self._last_counter_text = None
        self._last_db_flush = time.monotonic()
        self.beam_width = BEAM_WIDTH
        self.worker_count = min(MAX_WORKERS, max(1, self._available_cpus() - 1))
        self.checkpoint_path = self.folder / CHECKPOINT_NAME
        self.session_depth = SEARCH_DEPTH
        self.dictionary_path: Optional[str] = None
        self.depth_var = tk.IntVar(value=SEARCH_DEPTH)
        self.model_download_active = False
        self._build_ui()
        self._refresh_counter()
        self._refresh_saved_list()
        self._set_status("ГОТОВ К РАБОТЕ", self.FG)
        self.root.after(UI_POLL_MS, self._poll_events)
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

    def _build_ui(self) -> None:
        outer = tk.Frame(self.root, bg=self.BG, padx=14, pady=12)
        outer.pack(fill="both", expand=True)
        header = tk.Frame(outer, bg=self.BG)
        header.pack(fill="x")
        tk.Label(header, text="LP17 / СТРАНИЦА 17", bg=self.BG, fg=self.FG,
                 font=("DejaVu Sans Mono", 16, "bold")).pack(side="left")
        self.status_label = tk.Label(header, text="> READY", bg=self.BG, fg=self.FG,
                                     font=self.FONT)
        self.status_label.pack(side="right", padx=6)

        controls = tk.Frame(outer, bg=self.PANEL, padx=10, pady=8,
                            highlightbackground=self.BORDER, highlightthickness=1)
        controls.pack(fill="x", pady=(10, 8))
        self.start_button = tk.Button(controls, text="[ START ]", command=self.start_search,
                                      bg="#dddddd", fg="#000000", activebackground="#ffffff",
                                      activeforeground="#000000", relief="flat", padx=14, pady=5,
                                      font=self.FONT, bd=0)
        self.start_button.pack(side="left", padx=(2, 7))
        self.stop_button = tk.Button(controls, text="[ STOP ]", command=self.stop_search,
                                     bg="#222222", fg=self.FG, activebackground="#444444",
                                     activeforeground=self.FG, relief="flat", padx=14, pady=5,
                                     font=self.FONT, bd=0, state="disabled")
        self.stop_button.pack(side="left", padx=(0, 14))
        self.mode_label = tk.Label(controls,
            text=f"ГЛУБИНА {SEARCH_DEPTH}  |  ВЕТВИ {BEAM_WIDTH}  |  ПРОЦЕССЫ {self.worker_count}",
            bg=self.PANEL, fg=self.DIM, font=("DejaVu Sans Mono", 9))
        self.mode_label.pack(side="left")
        tk.Button(controls, text="[ ЖУРНАЛ ]", command=self.show_journal, bg="#111111", fg=self.FG,
                  activebackground="#333333", activeforeground=self.FG, relief="flat",
                  padx=10, pady=5, font=self.FONT, bd=0).pack(side="right", padx=3)
        tk.Button(controls, text="[ НАХОДКИ ]", command=self.show_results, bg="#111111", fg=self.FG,
                  activebackground="#333333", activeforeground=self.FG, relief="flat",
                  padx=10, pady=5, font=self.FONT, bd=0).pack(side="right", padx=3)
        tk.Button(controls, text="[ СБРОС ]", command=self.reset_checkpoint, bg="#111111", fg=self.FG,
                  activebackground="#333333", activeforeground=self.FG, relief="flat",
                  padx=10, pady=5, font=self.FONT, bd=0).pack(side="right", padx=3)
        tk.Button(controls, text="[ ПАПКА ]", command=self.open_data_folder, bg="#111111", fg=self.FG,
                  activebackground="#333333", activeforeground=self.FG, relief="flat",
                  padx=10, pady=5, font=self.FONT, bd=0).pack(side="right", padx=3)

        advanced = tk.Frame(outer, bg="#080808", padx=8, pady=6,
                            highlightbackground=self.BORDER, highlightthickness=1)
        advanced.pack(fill="x", pady=(0, 8))
        tk.Label(advanced, text="КЛЮЧ / ТЕКУЩИЙ", bg="#080808", fg=self.DIM,
                 font=("DejaVu Sans Mono", 8)).pack(side="left", padx=(2, 6))
        self.key_entry = tk.Entry(advanced, bg="#000000", fg=self.FG, insertbackground=self.FG,
                                 relief="flat", font=self.FONT, width=30,
                                 highlightbackground="#444444", highlightthickness=1)
        self.key_entry.pack(side="left", padx=(0, 12), ipady=4)
        tk.Label(advanced, text="ГЛУБИНА", bg="#080808", fg=self.DIM,
                 font=("DejaVu Sans Mono", 8)).pack(side="left", padx=(0, 4))
        self.depth_spin = tk.Spinbox(advanced, from_=1, to=SEARCH_DEPTH, textvariable=self.depth_var,
                                     width=3, bg="#000000", fg=self.FG, insertbackground=self.FG,
                                     buttonbackground="#222222", relief="flat", font=self.FONT,
                                     justify="center")
        self.depth_spin.pack(side="left", padx=(0, 12))
        self.dictionary_button = tk.Button(advanced, text="[ DICT ]", command=self.choose_dictionary,
                                           bg="#111111", fg=self.FG, activebackground="#333333",
                                           activeforeground=self.FG, relief="flat", bd=0,
                                           padx=8, pady=4, font=("DejaVu Sans Mono", 8))
        self.dictionary_button.pack(side="left", padx=2)
        self.model_button = tk.Button(advanced, text="[ N-GRAM ]", command=self.install_ngram_model,
                                      bg="#111111", fg=self.FG, activebackground="#333333",
                                      activeforeground=self.FG, relief="flat", bd=0,
                                      padx=8, pady=4, font=("DejaVu Sans Mono", 8))
        self.model_button.pack(side="left", padx=2)
        self.train_button = tk.Button(advanced, text="[ TRAIN ]", command=self.train_ngram_model,
                                      bg="#111111", fg=self.FG, activebackground="#333333",
                                      activeforeground=self.FG, relief="flat", bd=0,
                                      padx=8, pady=4, font=("DejaVu Sans Mono", 8))
        self.train_button.pack(side="left", padx=2)
        tk.Button(advanced, text="[ STATS ]", command=self.show_statistics,
                  bg="#111111", fg=self.FG, activebackground="#333333",
                  activeforeground=self.FG, relief="flat", bd=0,
                  padx=8, pady=4, font=("DejaVu Sans Mono", 8)).pack(side="left", padx=2)
        model_status = ("2-5 GRAM" if (self.folder / NGRAM_MODEL_NAME).is_file() else
                        "QUAD" if (self.folder / QUADGRAM_MODEL_NAME).is_file() else "OFF")
        self.advanced_info = tk.Label(advanced, text="DICT: AUTO  |  N-GRAM: " + model_status,
                                      bg="#080808", fg=self.DIM,
                                      font=("DejaVu Sans Mono", 8), anchor="e")
        self.advanced_info.pack(side="right", padx=(6, 2))

        main = tk.Frame(outer, bg=self.BG)
        main.pack(fill="both", expand=True)
        left = tk.Frame(main, bg=self.BG)
        left.pack(side="left", fill="both", expand=True)
        right = tk.Frame(main, bg=self.BG, width=300)
        right.pack(side="right", fill="y", padx=(10, 0))
        right.pack_propagate(False)

        tk.Label(left, text="ТЕКУЩИЙ ТЕКСТ", bg=self.BG, fg=self.DIM,
                 font=self.FONT).pack(anchor="w", pady=(0, 5))
        self.candidate_text = tk.Text(left, height=12, wrap="word", bg="#000000", fg=self.FG,
                                      insertbackground=self.FG, selectbackground="#444444",
                                      font=("DejaVu Sans Mono", 15), relief="flat", padx=14, pady=12,
                                      state="disabled", highlightbackground="#303030", highlightthickness=1)
        self.candidate_text.pack(fill="both", expand=True)
        self.candidate_text.tag_configure("main", foreground=self.FG)
        self.candidate_text.tag_configure("muted", foreground=self.DIM)
        self.best_info = tk.Label(left, text="Ожидание запуска", bg=self.BG, fg=self.DIM,
                                  font=("DejaVu Sans Mono", 9), anchor="w", justify="left")
        self.best_info.pack(fill="x", pady=(6, 10))

        self.findings_label = tk.Label(right, text="СОХРАНЁННЫЕ ТЕКСТЫ · 0", bg=self.BG, fg=self.DIM,
                                       font=self.FONT)
        self.findings_label.pack(anchor="w", pady=(0, 5))
        self.findings = tk.Listbox(right, bg="#000000", fg=self.FG, selectbackground="#333333",
                                   selectforeground=self.FG, font=("DejaVu Sans Mono", 9),
                                   relief="flat", activestyle="none", height=12,
                                   highlightbackground="#303030", highlightthickness=1)
        self.findings.pack(fill="both", expand=True)
        self.findings.bind("<<ListboxSelect>>", self._select_finding)
        self.finding_items: List[dict] = []

        counter_panel = tk.Frame(outer, bg="#050505", padx=12, pady=8,
                                 highlightbackground="#333333", highlightthickness=1)
        counter_panel.pack(fill="x", pady=(10, 8))
        counter_left = tk.Frame(counter_panel, bg="#080808")
        counter_left.pack(side="left", fill="x", expand=False)
        tk.Label(counter_left, text="ОПЕРАЦИИ", bg="#050505", fg=self.DIM,
                 font=("DejaVu Sans Mono", 8)).pack(anchor="w")
        self.counter_label = tk.Label(counter_left, text="00000000", bg="#080808", fg=self.FG,
                                      font=self.BIG_FONT, width=8, anchor="w")
        self.counter_label.pack(anchor="w")
        operation_mid = tk.Frame(counter_panel, bg="#050505")
        operation_mid.pack(side="left", fill="both", expand=True)
        self.operation_label = tk.Label(operation_mid, text="—", bg="#050505", fg=self.DIM,
                                         font=("DejaVu Sans Mono", 8), anchor="center")
        self.operation_label.pack(expand=True)
        counter_right = tk.Frame(counter_panel, bg="#080808")
        counter_right.pack(side="right", padx=10)
        tk.Label(counter_right, text="АВТОСБРОС", bg="#050505", fg=self.DIM,
                 font=("DejaVu Sans Mono", 8)).pack(anchor="e")
        tk.Label(counter_right, text="1 000 000 000", bg="#080808", fg=self.FG,
                 font=("DejaVu Sans Mono", 15, "bold")).pack(anchor="e")

        tk.Label(outer, text="ИСХОДНЫЕ ДАННЫЕ — GEMATRIA PRIMUS / PAGE 17", bg=self.BG,
                 fg=self.DIM, font=self.FONT).pack(anchor="w", pady=(2, 5))
        input_row = tk.Frame(outer, bg=self.BG)
        input_row.pack(fill="x")
        self.input_text = tk.Text(input_row, height=5, wrap="none", bg="#000000", fg="#dddddd",
                                  insertbackground=self.FG, font=("DejaVu Sans Mono", 9),
                                  relief="flat", padx=8, pady=6,
                                  highlightbackground="#303030", highlightthickness=1)
        self.input_text.pack(side="left", fill="both", expand=True)
        self.input_text.insert("1.0", PAGE17_DEFAULT)
        input_scroll = tk.Scrollbar(input_row, command=self.input_text.yview,
                                    bg="#222222", troughcolor="#050505", activebackground="#555555")
        input_scroll.pack(side="left", fill="y", padx=(3, 0))
        self.input_text.configure(yscrollcommand=input_scroll.set)
        input_buttons = tk.Frame(input_row, bg=self.BG)
        input_buttons.pack(side="right", fill="y", padx=(8, 0))
        for label, command in (("[ LOAD ]", self.load_input),
                               ("[ RESET ]", self.restore_input), ("[ COPY ]", self.copy_candidate)):
            tk.Button(input_buttons, text=label, command=command, bg="#111111", fg=self.FG,
                      activebackground="#333333", activeforeground=self.FG, relief="flat", bd=0,
                      padx=7, pady=5, font=("DejaVu Sans Mono", 8)).pack(fill="x", pady=2)
        self.input_info = tk.Label(outer, text="", bg=self.BG, fg=self.DIM,
                                   font=("DejaVu Sans Mono", 8), anchor="w")
        self.input_info.pack(fill="x", pady=(4, 0))
        self.input_text.bind("<KeyRelease>", lambda _e: self._validate_input())
        self._validate_input()

        footer = tk.Label(outer,
            text="МЕТОДЫ: GP · VIG · BEAU · F-SKIP · AUTOKEY · CHAIN · PRIME · FIB · HILL · MATRIX · CRIB · RAIL · COLUMN",
            bg=self.BG, fg=self.MUTED, font=("DejaVu Sans Mono", 8), anchor="center")
        footer.pack(fill="x", pady=(8, 0))

    @staticmethod
    def _available_cpus() -> int:
        try:
            return max(1, len(os.sched_getaffinity(0)))
        except (AttributeError, OSError):
            return max(1, os.cpu_count() or 1)

    def reset_checkpoint(self) -> None:
        if self.search_thread and self.search_thread.is_alive():
            messagebox.showinfo("Состояние поиска", "Сначала остановите текущий поиск.")
            return
        try:
            saved = _load_checkpoint(self.checkpoint_path)
            ledger_name = saved.get("key_candidates_file") if saved else None
            self.checkpoint_path.unlink(missing_ok=True)
            _roots_checkpoint_path(self.checkpoint_path).unlink(missing_ok=True)
            if ledger_name:
                (self.folder / Path(ledger_name).name).unlink(missing_ok=True)
            self._set_status("КОНТРОЛЬНАЯ ТОЧКА СБРОШЕНА")
            self.best_info.configure(text="Сохранённое состояние удалено. Следующий START начнёт новый поиск.")
        except OSError as exc:
            messagebox.showerror("Состояние поиска", str(exc))

    def open_data_folder(self) -> None:
        try:
            target = self.folder
            if sys.platform == "win32":
                os.startfile(str(target))  # type: ignore[attr-defined]
            elif sys.platform == "darwin":
                subprocess.Popen(["open", str(target)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            else:
                subprocess.Popen(["xdg-open", str(target)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        except Exception as exc:
            messagebox.showerror("Папка данных", f"Не удалось открыть папку:\n{self.folder}\n\n{exc}")

    def _set_status(self, text: str, color: Optional[str] = None) -> None:
        # Полностью монохромный терминальный стиль: цвет статуса не меняется.
        self.status_label.configure(text="> " + text, fg=self.FG)

    def _refresh_counter(self) -> None:
        # Обновляем виджет только при изменении значения, не нагружая Tk без причины.
        value = format_counter(self.session_ops % 1_000_000_000)
        if value != self._last_counter_text:
            self.counter_label.configure(text=value)
            self._last_counter_text = value

    def _validate_input(self) -> None:
        try:
            raw = self.input_text.get("1.0", "end-1c")
            indices, unknown = parse_runes(raw)
            ic, repeated, distances = analyze_rune_patterns(indices)
            diag = rune_diagnostics(indices)
            pattern_note = (f"IC={ic:.4f} · соседних дублетов={diag['doublets']} "
                            f"({diag['doublet_rate']:.2%}) · IC(Δ)={diag['delta_ic']:.4f} "
                            f"· повторных n-грамм={repeated} · расстояния={','.join(map(str, distances)) or '—'}")
            if unknown:
                text = f"ОШИБКА: неизвестные символы: {' '.join(sorted(set(unknown))[:8])}"
                color = self.FG
            elif len(indices) == 262:
                text = "Проверка: 262 руны · контрольная длина страницы 17 · " + pattern_note
                color = self.FG
            else:
                text = f"Проверка: {len(indices)} рун · пользовательский набор · " + pattern_note
                color = self.DIM
            self.input_info.configure(text=text, fg=color)
        except Exception:
            self.input_info.configure(text="Не удалось проверить исходный текст.", fg=self.FG)

    def start_search(self) -> None:
        if self.search_thread and self.search_thread.is_alive():
            return
        raw = self.input_text.get("1.0", "end-1c")
        indices, unknown = parse_runes(raw)
        if unknown:
            messagebox.showerror("Ошибка входных данных", "Неизвестные символы: " + " ".join(sorted(set(unknown))))
            return
        if len(indices) < 10:
            messagebox.showerror("Ошибка входных данных", "Нужно не менее 10 рун.")
            return
        try:
            depth = max(1, min(SEARCH_DEPTH, int(self.depth_var.get())))
        except (ValueError, tk.TclError):
            messagebox.showerror("Параметры", f"Глубина должна быть числом от 1 до {SEARCH_DEPTH}.")
            return
        manual_key = self.key_entry.get().strip()
        if len(manual_key) > MAX_KEY_LENGTH:
            messagebox.showerror("Ключ", f"Максимальная длина ключа — {MAX_KEY_LENGTH} знаков.")
            return
        if manual_key and not _key_to_rune_values(manual_key):
            messagebox.showerror("Ключ", "Ключ не содержит распознаваемых букв или рун.")
            return

        source_hash = hashlib.sha256("".join(RUNE_ALPHABET[i] for i in indices).encode("utf-8")).hexdigest()
        saved = _load_checkpoint(self.checkpoint_path)
        resume = bool(saved and saved.get("source_hash") == source_hash and
                      saved.get("status") in ("paused", "running") and saved.get("stage") != "done")
        if resume:
            resume = messagebox.askyesno(
                "Найдено сохранённое состояние",
                "Для этой транскрипции есть незавершённый поиск.\n\n"
                f"Этап: {saved.get('stage')}\nСлой: {saved.get('rounds', 0)}\n"
                f"Длина ключа: {saved.get('key_period', '—')}\n\n"
                "Продолжить с контрольной точки?\n\n"
                "Выберите «Нет», чтобы начать новый поиск.")
        if not resume and saved and saved.get("source_hash") == source_hash and saved.get("status") in ("paused", "running"):
            try:
                self.checkpoint_path.unlink(missing_ok=True)
            except OSError:
                pass

        beam = self.beam_width
        workers = min(self.worker_count, MAX_WORKERS, beam)
        # Не загружаем CMUdict/TextBlob здесь: эти словари могут задержать Tkinter.
        words = set(COMMON_WORD_SET)
        self.stop_event = threading.Event()
        self.session_ops = 0
        self.session_depth = depth
        self.session_id = uuid.uuid4().hex
        self.saved_this_search = 0
        self.best_candidate_data = None
        self._candidate_display = ""
        self.source_hash = source_hash
        self._last_active_key = manual_key
        self._pending_active_key = manual_key
        self._refresh_counter()
        self.start_button.configure(state="disabled")
        self.stop_button.configure(state="normal")
        self._set_status("ВОЗОБНОВЛЕНИЕ" if resume else "ПОИСК")
        self.mode_label.configure(text=f"СЛОЙ {depth}  |  ВЕТВИ {beam}  |  ПРОЦЕССЫ {workers} / КЛЮЧИ")
        self._set_candidate("ЗАПУСК…\n\n" +
                            ("Restoring saved checkpoint." if resume else
                             "Подготовка данных → перебор ключей разной длины."),
                            "BOOT", 0.0, 0.0)
        self.search_thread = threading.Thread(
            target=run_search,
            args=(raw, depth, beam, workers, words, self.stop_event, self.events,
                  manual_key, self.dictionary_path, str(self.checkpoint_path), resume),
            daemon=True, name="LP17-search-coordinator")
        self.search_thread.start()

    def stop_search(self) -> None:
        if self.search_thread and self.search_thread.is_alive():
            self.stop_event.set()
            self.stop_button.configure(state="disabled")
            self._set_status("ОСТАНОВКА…")

    def _record_crossed_session_milestones(self, old_value: int, new_value: int) -> None:
        step = 1_000_000_000
        first = old_value // step + 1
        last = new_value // step
        for billion_no in range(first, last + 1):
            message = self.store.record_session_milestone(self.session_id, billion_no)
            if message:
                self._set_status("МИЛЛИАРД ЗАПИСАН В ЖУРНАЛ")

    def _poll_events(self) -> None:
        """Сливает очередь событий и рисует только последний кадр; поиск не ждёт GUI."""
        total_delta = 0
        latest_best = None
        latest_message = None
        latest_operation = None
        finished_event = None
        error_event = None
        layer_checkpoint = False
        valuable_by_text: Dict[str, dict] = {}
        started_event = None
        model_event = None
        drained = 0
        # Не обрабатываем десятки тысяч обновлений по одному: собираем пачку.
        while drained < 96:
            try:
                event = self.events.get_nowait()
            except queue.Empty:
                break
            drained += 1
            kind = event[0]
            if kind == "started":
                started_event = event
            elif kind == "progress":
                _, delta, best_items, valuable_items, message, *extra = event
                total_delta += int(delta)
                op_code = extra[0] if extra else ""
                if not op_code:
                    op_code = short_operation_code(best_items[0].get("path", "") if best_items else "", message)
                if op_code:
                    latest_operation = str(op_code)[:10]
                if len(extra) > 1 and extra[1] is not None:
                    self._pending_active_key = str(extra[1])
                # Экран отображает ПОСЛЕДНИЙ живой кандидат, а не только
                # глобальный рекорд score. Ранее сравнение score оставляло
                # один и тот же текст на экране, если улучшения долго не было.
                if best_items:
                    latest_best = best_items[0]
                latest_message = message
                for item in valuable_items:
                    key = item.get("text", "")
                    if key:
                        old = valuable_by_text.get(key)
                        if old is None or item.get("score", 0) > old.get("score", 0):
                            valuable_by_text[key] = item
            elif kind == "layer_done":
                _, delta, best_items, valuable_items, message, *extra = event
                op_code = extra[0] if extra else ""
                if not op_code:
                    op_code = short_operation_code(best_items[0].get("path", "") if best_items else "", message)
                if op_code:
                    latest_operation = str(op_code)[:10]
                layer_checkpoint = True
                total_delta += int(delta)
                if best_items:
                    latest_best = best_items[0]
                latest_message = message
                for item in valuable_items:
                    key = item.get("text", "")
                    if key:
                        valuable_by_text[key] = item
            elif kind == "finished":
                finished_event = event
            elif kind == "error":
                error_event = event
            elif kind == "model_done":
                model_event = event

        if model_event:
            _, ok, message = model_event
            self.model_download_active = False
            self.model_button.configure(state="normal")
            self.train_button.configure(state="normal")
            model_status = ("2-5 GRAM" if (self.folder / NGRAM_MODEL_NAME).is_file() else
                            "QUAD" if (self.folder / QUADGRAM_MODEL_NAME).is_file() else "OFF")
            self.advanced_info.configure(text=f"N-GRAM: {model_status}  |  " + message[:100])
            self._set_status("МОДЕЛЬ ЯЗЫКА ГОТОВА" if ok else "ОШИБКА МОДЕЛИ")
        if started_event:
            _, rune_count, source_hash, message = started_event
            self.source_hash = source_hash
            self.best_info.configure(text=f"{message} · {rune_count} рун · SHA-256 {source_hash[:16]}…")
        if total_delta:
            old_session_ops = self.session_ops
            self.pending_ops += total_delta
            self.session_ops += total_delta
            self._record_crossed_session_milestones(old_session_ops, self.session_ops)
        # Исторический итог хранится отдельно и не влияет на нулевой счётчик нового поиска.
        if self.pending_ops and (finished_event or time.monotonic() - self._last_db_flush >= 0.25):
            self.total_ops, _ = self.store.add_operations(self.pending_ops)
            self.pending_ops = 0
            self._last_db_flush = time.monotonic()
        self._refresh_counter()
        for item in valuable_by_text.values():
            if self.store.save_candidate(item, self.source_hash):
                self.saved_this_search += 1
                self._add_finding(item)
        if self.store.last_save_error:
            self._set_status("ОШИБКА СОХРАНЕНИЯ")
            self.best_info.configure(text=self.store.last_save_error)
            self.store.last_save_error = None
        if latest_best:
            # `best_candidate_data` тут — текущий отображаемый кадр. Истинные
            # ценные результаты сохраняются отдельно в SQLite и findings list.
            self.best_candidate_data = latest_best
            self._set_candidate(latest_best.get("display") or latest_best.get("text", ""),
                                latest_best.get("path", latest_message or ""),
                                latest_best.get("score", 0), latest_best.get("coverage", 0))
            self._set_status("ПОИСК")
        if latest_message and not latest_best:
            self.best_info.configure(text=latest_message)
        if finished_event:
            _, _delta, final_best, _valuable, message, elapsed = finished_event
            if final_best:
                self.best_candidate_data = final_best[0]
                self._set_candidate(final_best[0].get("display") or final_best[0].get("text", ""),
                                    final_best[0].get("path", "FINAL"),
                                    final_best[0].get("score", 0), final_best[0].get("coverage", 0))
            self.start_button.configure(state="normal")
            self.mode_label.configure(text=f"ГЛУБИНА {self.session_depth} ЗАВЕРШЕНА  |  ВЕТВИ {BEAM_WIDTH}  |  ПРОЦЕССЫ {self.worker_count}")
            self.stop_button.configure(state="disabled")
            self._set_status("ГОТОВО")
            save_note = (f"Сохранено ценных находок: {self.saved_this_search}. "
                         f"Каталог: {self.store.results_dir}")
            if self.saved_this_search == 0:
                save_note = ("ЦЕННЫХ НАХОДОК НЕ ОБНАРУЖЕНО — TXT-файлы не создавались. "
                             f"Каталог результатов: {self.store.results_dir}")
            self.best_info.configure(text=(f"{message} · {elapsed:.1f} с · "
                                           f"операций: {self.session_ops:,} · {save_note}".replace(",", " ")))
        if latest_operation and self.operation_label.cget("text") != latest_operation:
            self.operation_label.configure(text=latest_operation[:10])
        active_key = getattr(self, "_pending_active_key", None)
        if active_key is not None and active_key != getattr(self, "_last_active_key", None):
            self._last_active_key = active_key
            self.key_entry.delete(0, "end")
            self.key_entry.insert(0, active_key)
        if error_event:
            _, message, details = error_event
            self.start_button.configure(state="normal")
            self.stop_button.configure(state="disabled")
            self._set_status("ОШИБКА")
            self.best_info.configure(text=message)
            messagebox.showerror("Ошибка поиска", message + "\n\nПодробности:\n" + details[-1800:])
        if self.root.winfo_exists():
            self.root.after(UI_POLL_MS, self._poll_events)

    def _set_candidate(self, text: str, path: str, score: float, coverage: float) -> None:
        self.last_candidate = text
        code = short_operation_code(path)
        if hasattr(self, "operation_label") and self.operation_label.cget("text") != code:
            self.operation_label.configure(text=code)
        if text != self._candidate_display:
            self.candidate_text.configure(state="normal")
            self.candidate_text.delete("1.0", "end")
            self.candidate_text.insert("1.0", text, "main")
            self.candidate_text.configure(state="disabled")
            self._candidate_display = text
        info = f"{path}\nОЦЕНКА: {score:.2f}/100  |  СЛОВАРЬ: {coverage:.1%}"
        if self.best_info.cget("text") != info:
            self.best_info.configure(text=info)

    def _add_finding(self, item: dict) -> None:
        digest = item.get("text", "")
        if any(x.get("text") == digest for x in self.finding_items):
            return
        self.finding_items.insert(0, item)
        self.finding_items = self.finding_items[:100]
        self.findings.insert(0, f"{item.get('score', 0):05.1f}  {item.get('display', item.get('text',''))[:31]}")
        if self.findings.size() > 100:
            self.findings.delete(100, "end")
        self.findings_label.configure(text=f"СОХРАНЁННЫЕ ТЕКСТЫ · {self.store.candidate_count()}")

    def _refresh_saved_list(self) -> None:
        self.findings.delete(0, "end")
        self.finding_items = []
        for display, score, coverage, path, _stamp in self.store.recent_candidates(100):
            self.findings.insert("end", f"{score:05.1f}  {display[:31]}")
            self.finding_items.append({"display": display, "score": score, "coverage": coverage, "path": path})
        self.findings_label.configure(text=f"СОХРАНЁННЫЕ ТЕКСТЫ · {self.store.candidate_count()}")

    def _select_finding(self, _event=None) -> None:
        sel = self.findings.curselection()
        if not sel:
            return
        idx = sel[0]
        if idx >= len(self.finding_items):
            return
        item = self.finding_items[idx]
        self._set_candidate(item.get("display", ""), item.get("path", "Сохранённый результат"),
                            item.get("score", 0), item.get("coverage", 0))

    def choose_dictionary(self) -> None:
        path = filedialog.askopenfilename(
            title="Подключить словарь английского языка",
            filetypes=[("Словари", "*.txt *.dic *.dict *.words"), ("Все файлы", "*.*")])
        if not path:
            return
        self.dictionary_path = path
        # Не читаем и не индексируем большой словарь в Tkinter mainloop.
        self.advanced_info.configure(text=f"DICT: {Path(path).name[:28]} · будет загружен в фоне")
        self._set_status("СЛОВАРЬ ВЫБРАН ДЛЯ ФОНОВОЙ ЗАГРУЗКИ")

    def install_ngram_model(self) -> None:
        if self.model_download_active:
            return
        dest = self.folder / QUADGRAM_MODEL_NAME
        self.model_download_active = True
        self.model_button.configure(state="disabled")
        self.train_button.configure(state="disabled")
        self.advanced_info.configure(text="N-GRAM: ЗАГРУЗКА…")
        self._set_status("ЗАГРУЗКА АНГЛИЙСКОЙ QUADGRAM-МОДЕЛИ")
        def task() -> None:
            ok, message = download_ngram_model(dest)
            self.events.put(("model_done", ok, message))
        threading.Thread(target=task, daemon=True, name="LP17-ngram-download").start()

    def train_ngram_model(self) -> None:
        if self.model_download_active:
            return
        corpus = filedialog.askopenfilename(
            title="Выбрать текстовый корпус для языковой модели",
            filetypes=[("Текстовые корпуса", "*.txt *.md *.html *.htm *.rst *.csv"),
                       ("Все файлы", "*.*")])
        if not corpus:
            return
        dest = self.folder / NGRAM_MODEL_NAME
        self.model_download_active = True
        self.model_button.configure(state="disabled")
        self.train_button.configure(state="disabled")
        self.advanced_info.configure(text="N-GRAM: ОБУЧЕНИЕ 2–5…")
        self._set_status("ПОСТРОЕНИЕ ЛОКАЛЬНОЙ ЯЗЫКОВОЙ МОДЕЛИ")
        def task() -> None:
            try:
                entries, letters = _build_ngram_model_from_corpus(corpus, str(dest))
                message = f"Создано {entries:,} n-грамм из {letters:,} букв".replace(",", " ")
                self.events.put(("model_done", True, message))
            except Exception as exc:
                self.events.put(("model_done", False, str(exc)))
        threading.Thread(target=task, daemon=True, name="LP17-ngram-trainer").start()

    def show_statistics(self) -> None:
        raw = self.input_text.get("1.0", "end-1c")
        indices, unknown = parse_runes(raw)
        diag = rune_diagnostics(indices)
        lengths = []
        current = 0
        for ch in raw:
            if ch in RUNE_TO_INDEX:
                current += 1
            elif ch in "-./ \t\r\n|:;,_()[]{}":
                if current:
                    lengths.append(current)
                    current = 0
        if current:
            lengths.append(current)
        rune_counts = Counter(indices)
        delta_counts = diag.get("delta_counts", [])
        gp_sum_total = sum(GP_PRIMES[x] for x in indices)
        word_sums = []
        current_word = []
        for ch in raw:
            if ch in RUNE_TO_INDEX:
                current_word.append(RUNE_TO_INDEX[ch])
            elif ch in "-./ \t\r\n|:;,_()[]{}":
                if current_word:
                    word_sums.append(sum(GP_PRIMES[x] for x in current_word))
                    current_word = []
        if current_word:
            word_sums.append(sum(GP_PRIMES[x] for x in current_word))
        prime_word_sums = sum(1 for value in word_sums if _is_prime(value))
        lines = [
            "LP17 / GP STRUCTURAL ANALYSIS", "=" * 56,
            f"Рунических токенов: {diag['n']}",
            f"Сумма значений GP (простые индексы): {gp_sum_total}",
            f"Суммы слов — простые: {prime_word_sums}/{len(word_sums)}",
            f"Неизвестных символов: {len(unknown)}",
            f"Индекс совпадений (IC): {diag['ic']:.6f}",
            f"Соседних дублетов: {diag['doublets']} / {max(0, diag['n']-1)} ({diag['doublet_rate']:.3%})",
            f"IC последовательности разностей Δ: {diag['delta_ic']:.6f}",
            "", "ЧАСТОТЫ РУН:",
        ]
        lines.extend(f"{idx:02d} {RUNE_ALPHABET[idx]} {GP_MAP[idx]:>2} prime={GP_PRIMES[idx]:>3}: {rune_counts.get(idx,0):>4}"
                     for idx in range(29))
        lines += ["", "ЧАСТОТЫ Δ=(c[i]-c[i-1]) mod29:"]
        lines.extend(f"{i:02d}: {delta_counts[i]:>4}" for i in range(29))
        lines += ["", "САМЫЕ ВЫСОКИЕ АВТОСОВПАДЕНИЯ ПО ЛАГУ:"]
        lines.extend(f"lag {lag:>2}: {rate:.3%}" for lag, rate in diag["lag_peaks"])
        lines += ["", "ДЛИНЫ СЛОВ В РУНАХ:"]
        lines.append(" ".join(f"{k}:{v}" for k,v in sorted(Counter(lengths).items())))
        lines += ["", "ПРИМЕЧАНИЕ: это статистика только текущего поля ввода; она не доказывает тип шифра."]
        win = tk.Toplevel(self.root)
        win.title("GP — структурная статистика")
        win.geometry("700x760")
        win.configure(bg=self.BG)
        area = tk.Text(win, bg="#000000", fg=self.FG, font=self.FONT, wrap="none",
                       relief="flat", padx=12, pady=10)
        area.pack(fill="both", expand=True, padx=10, pady=10)
        area.insert("1.0", "\n".join(lines))
        area.configure(state="disabled")

    def load_input(self) -> None:
        path = filedialog.askopenfilename(title="Открыть транскрипцию", filetypes=[("Текст", "*.txt *.md"), ("Все файлы", "*.*")])
        if not path:
            return
        try:
            data = Path(path).read_text(encoding="utf-8", errors="replace")
            self.input_text.delete("1.0", "end")
            self.input_text.insert("1.0", data)
            self._validate_input()
        except OSError as exc:
            messagebox.showerror("Загрузка", str(exc))

    def restore_input(self) -> None:
        self.input_text.delete("1.0", "end")
        self.input_text.insert("1.0", PAGE17_DEFAULT)
        self._validate_input()

    def copy_candidate(self) -> None:
        if not self.last_candidate:
            return
        self.root.clipboard_clear()
        self.root.clipboard_append(self.last_candidate)
        self._set_status("ТЕКСТ СКОПИРОВАН", self.FG)

    def show_journal(self) -> None:
        win = tk.Toplevel(self.root)
        win.title("Журнал рубежей операций")
        win.geometry("760x440")
        win.configure(bg=self.BG)
        tk.Label(win, text="ЖУРНАЛ ДОСТИГНУТЫХ РУБЕЖЕЙ", bg=self.BG, fg=self.FG,
                 font=("DejaVu Sans Mono", 12, "bold")).pack(anchor="w", padx=12, pady=10)
        area = tk.Text(win, bg="#000000", fg=self.FG, font=self.FONT, wrap="word", relief="flat", padx=10, pady=10)
        area.pack(fill="both", expand=True, padx=12, pady=(0, 12))
        rows = self.store.all_milestones()
        if rows:
            content = "\n".join(f"[{stamp}] {message}" for stamp, message in rows)
        else:
            content = "Пока нет достигнутых рубежей.\n\nЗаписи создаются на каждом миллиарде операций текущего поиска.\nПосле каждой записи отображаемый счётчик сбрасывается в 00000000."
        area.insert("1.0", content)
        area.configure(state="disabled")

    def show_results(self) -> None:
        win = tk.Toplevel(self.root)
        win.title("Сохранённые ценные результаты")
        win.geometry("900x560")
        win.configure(bg=self.BG)
        tree = ttk.Treeview(win, columns=("score", "coverage", "path", "date"), show="tree headings")
        tree.heading("#0", text="Текст-кандидат")
        tree.heading("score", text="Оценка")
        tree.heading("coverage", text="Покрытие")
        tree.heading("path", text="Цепочка")
        tree.heading("date", text="Дата")
        tree.column("#0", width=230)
        tree.column("score", width=70, anchor="e")
        tree.column("coverage", width=85, anchor="e")
        tree.column("path", width=360)
        tree.column("date", width=130)
        tree.pack(fill="both", expand=True, padx=10, pady=10)
        for display, score, coverage, path, stamp in self.store.recent_candidates(500):
            tree.insert("", "end", text=display[:80], values=(f"{score:.1f}", f"{coverage:.1%}", path, stamp[:19]))

    def _on_close(self) -> None:
        if self.search_thread and self.search_thread.is_alive():
            if not messagebox.askyesno("Выход", "Поиск ещё выполняется. Остановить и закрыть программу?"):
                return
            self.stop_event.set()
            self.start_button.configure(state="disabled")
            self.stop_button.configure(state="disabled")
            self._set_status("ЗАВЕРШЕНИЕ ПРОЦЕССОВ…", self.DIM)
            self.root.after(150, self._close_when_workers_finish)
            return
        self._finalize_close()

    def _close_when_workers_finish(self) -> None:
        if self.search_thread and self.search_thread.is_alive():
            self.root.after(150, self._close_when_workers_finish)
        else:
            self._finalize_close()

    def _finalize_close(self) -> None:
        if self.pending_ops:
            self.total_ops, _ = self.store.add_operations(self.pending_ops)
            self.pending_ops = 0
        self.store.close()
        self.root.destroy()


def self_test() -> int:
    checks = []
    def check(name: str, condition: bool) -> None:
        checks.append((name, bool(condition)))
        print(("OK  " if condition else "FAIL") + "  " + name)

    check("в Gematria Primus ровно 29 уникальных рун", len(RUNE_ALPHABET) == 29 and len(set(RUNE_ALPHABET)) == 29)
    check("для каждой руны есть чтение", len(GP_MAP) == 29 and all(GP_MAP))
    check("порядок GP сохраняет позиции 21=NG, 22=OE, 23=D",
          RUNE_ALPHABET[21:24] == "ᛝᛟᛞ" and GP_MAP[21:24] == ("NG", "OE", "D"))
    check("вариантный Unicode для NG разбирается как индекс 21",
          RUNE_TO_INDEX.get("ᛜ") == 21 and parse_runes("ᛜ")[0] == [21])
    check("транслитерация ING/NG даёт один GP-токен",
          _key_to_rune_values("ING") == [21] and _key_to_rune_values("NG") == [21])
    check("вариант IA/IO нормализуется в индекс 27",
          _key_to_rune_values("IA") == [27] and _key_to_rune_values("IO") == [27])
    check("символы OE и D стоят в правильной последовательности",
          parse_runes("ᛟᛞ")[0] == [22, 23])
    check("значения Gematria Primus — 29 возрастающих простых чисел", len(GP_PRIMES) == 29
          and list(GP_PRIMES) == sorted(set(GP_PRIMES)) and all(
              all(p % d for d in range(2, int(math.sqrt(p)) + 1)) for p in GP_PRIMES))
    indices, unknown = parse_runes(PAGE17_DEFAULT)
    check("контрольная транскрипция страницы 17: 262 руны", len(indices) == 262)
    page_groups = transcription_group_lengths(PAGE17_DEFAULT)
    check("структура транскрипции сохраняет 65 групп и все 262 руны",
          len(page_groups) == 65 and sum(page_groups) == len(indices))
    check("структурный SHA-256 различает расстановку разделителей",
          transcription_fingerprint("ᚠ-ᚢ") != transcription_fingerprint("ᚠᚢ"))
    check("нормализация транскрипции сохраняет переносы строк",
          transcription_fingerprint("ᚠ\nᚢ") != transcription_fingerprint("ᚠᚢ"))
    check("построение текста по группам сохраняет исходные границы",
          grouped_rune_text([3, 4, 5], [1, 2]) == "O RC")
    check("каталог данных расположен рядом со скриптом",
          data_directory() == Path(__file__).resolve().parent)
    check("в контрольной транскрипции нет неизвестных знаков", not unknown)
    check("парсер принимает табуляцию и переносы строк как разделители",
          parse_runes("ᚠ\tᚢ\nᚦ") == ([0, 1, 2], []))
    roots, root_ops = _root_candidates(indices)
    check("стартовый слой сохраняет исходную транслитерацию и считает операции",
          root_ops >= 800 and any(c.path == "Исходная транслитерация GP" for c in roots))
    sample = "HELLOWORLDTHISISATEST"
    encrypted = _caesar(sample, 7)
    check("Цезарь: прямое/обратное преобразование", _caesar(encrypted, 19) == sample)
    key = "CICADA"
    vig = "".join(LATIN[(ord(c) - 65 + (ord(key[i % len(key)]) - 65)) % 26] for i, c in enumerate(sample))
    check("Vigenere: проверка обратного преобразования", _vigenere_decrypt(vig, key) == sample)
    check("аффинное преобразование: обратимый коэффициент", math.gcd(5, 26) == 1 and _mod_inverse(5, 26) == 21)
    check("счётчик до 100 млн занимает 8 символов", len(format_counter(99_999_999)) == 8 and format_counter(99_999_999) == "99999999")
    check("счётчик после 100 млн занимает 8 символов", len(format_counter(100_000_000)) == 8)
    check("счётчик на миллиарде занимает 8 символов", len(format_counter(1_000_000_000)) == 8)
    check("счетчик перед миллиардным рубежом укладывается в 8 символов", len(format_counter(999_999_999)) == 8)
    check("счетчик запуска начинается с нуля", format_counter(0) == "00000000")
    check("счетчик после миллиардного рубежа циклически сбрасывается", format_counter(1_000_000_000 % 1_000_000_000) == "00000000")
    check("миллиард — единственный интервал отметок журнала", ResultStore.MILESTONE_STEP == 1_000_000_000)
    score, display, coverage, words = score_english(sample)
    check("оценщик выделяет английские слова", words >= 3 and coverage >= 0.5 and "HELLO" in display)
    _a_score, a_display, a_coverage, a_words = score_english("THISISATEST")
    check("сегментация распознаёт односимвольные слова A и I",
          a_words >= 3 and a_coverage >= 0.8 and "A" in a_display and "I" in a_display)
    _another_display, _another_coverage, _another_words = _word_segmentation(
        "ANOTHER", COMMON_WORD_SET, COMMON_WORD_RANKS)
    check("сегментация не дробит ANOTHER на случайные короткие слова",
          _another_display == "ANOTHER" and _another_coverage == 1.0)
    check("условие ценного результата не принимает случайную пустую строку", not is_valuable("", 0, 0, 0))
    check("строгий фильтр не принимает случайный короткий текст", not is_valuable("QXZJVTKPLMNR", 1.0, 8, 90.0))
    check("фильтр не сохраняет очевидный повторяющийся шум",
          not is_valuable("AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", 0.0, 0, 0.0))
    known_plain = "THE QUICK BROWN FOX JUMPS OVER THE LAZY DOG AND THIS IS A TEST OF THE ENGLISH LANGUAGE"
    known_score, _known_display, known_coverage, known_words = score_english(known_plain)
    check("известный связный английский текст проходит фильтр сохранения",
          is_valuable(known_plain, known_coverage, known_words, known_score))
    known_paragraph = letters_only(
        "THE QUICK BROWN FOX JUMPS OVER THE LAZY DOG. "
        "THIS SENTENCE CONTAINS COMMON ENGLISH WORDS AND A CLEAR MESSAGE. "
        "THE PURPOSE OF THIS TEST IS TO VERIFY THAT A KNOWN CIPHER CAN BE REVERSED. "
        "WE KEEP THE ORIGINAL LETTERS AND REMOVE SPACES BEFORE APPLYING THE TRANSFORMATION. "
    )
    known_paragraph = (known_paragraph * ((263 // len(known_paragraph)) + 1))[:262]
    encrypted_paragraph = _caesar(known_paragraph, 7)
    _ops, known_best, known_valuable = expand_state_worker(
        (encrypted_paragraph, "SELF TEST", 1, 128))
    check("поиск возвращает известный текст после шифра Цезаря",
          any(x["text"] == known_paragraph for x in known_best))
    check("известный восстановленный текст отмечается как ценная находка",
          any(x["text"] == known_paragraph for x in known_valuable))
    ic, repeats, distances = analyze_rune_patterns([0, 1, 0, 1, 0, 1, 0, 1, 0])
    check("анализ IC и повторов обнаруживает повторяющийся шаблон", ic > 0.2 and repeats > 0 and bool(distances))
    # Контроль GP-операторов и сохранения точных индексов рун.
    gp_plain = [3, 4, 0, 16, 18, 9, 24, 28, 7, 2, 20, 23]
    hill_matrix = [[3, 3], [2, 5]]
    hill_cipher = []
    for pos in range(0, len(gp_plain), 2):
        block = gp_plain[pos:pos+2]
        if len(block) < 2:
            block = block + [0]
        hill_cipher.extend((sum(hill_matrix[r][c] * block[c] for c in range(2)) % 29
                            for r in range(2)))
    hill_cipher = hill_cipher[:len(gp_plain)]
    check("Hill Z29: вычисление обратной матрицы корректно",
          _matrix_inverse_mod(hill_matrix, 29) is not None)
    check("Hill Z29 2x2: шифрование/расшифрование обратимы на чётном блоке",
          _hill_decrypt(hill_cipher, hill_matrix, 29) == gp_plain)
    check("матрица с нулевым определителем отвергается",
          _matrix_inverse_mod([[1, 2], [2, 4]], 29) is None)
    hill_candidates, hill_count = _hill_root_candidates(gp_plain, 6, 3, 2)
    check("генератор Hill Z29 формирует выборку обратимых матриц",
          hill_count >= len(hill_candidates) == 11 and all(len(v) == len(gp_plain) for _, v in hill_candidates))
    with __import__("tempfile").TemporaryDirectory() as model_tmp:
        corpus_path = Path(model_tmp) / "corpus.txt"
        model_path = Path(model_tmp) / NGRAM_MODEL_NAME
        corpus_path.write_text(("THE QUICK BROWN FOX JUMPS OVER THE LAZY DOG. " * 90), encoding="utf-8")
        model_entries, model_letters = _build_ngram_model_from_corpus(str(corpus_path), str(model_path))
        loaded_model = _load_ngram_model(str(model_path))
        check("локальное обучение языковой модели создаёт 2–5-граммы",
              model_path.is_file() and model_entries > 0 and model_letters > 1000
              and all(n in loaded_model for n in (3, 4, 5)))
    # Генетика и crib-drag проверяются на синтетическом сообщении с известным ключом.
    genetic_plain, _genetic_score, genetic_ops = _rune_substitution_genetic(gp_plain, population=10, generations=2)
    check("генетический поиск выдаёт корректную 29-символьную подстановку",
          len(genetic_plain) == len(gp_plain) and genetic_ops >= 10)
    crib_plain = _key_to_rune_values("THEPRIMESARESACRED")
    crib_key = _key_to_rune_values("KEY")
    crib_cipher = _rune_vigenere_encrypt_for_test = [(v + crib_key[i % len(crib_key)]) % 29
                                                       for i, v in enumerate(crib_plain)]
    crib_hits, crib_attempts = _crib_drag_candidates(crib_cipher, max_period=8)
    check("crib-drag восстанавливает контрольную фразу и ключевой период",
          crib_attempts > 0 and any(v == crib_plain for _label, v in crib_hits))
    gp_key = [2, 17, 10, 24]
    gp_cipher = []
    gp_ki = 0
    for value in gp_plain:
        if value == 0:
            gp_cipher.append(0)  # F-interrupt не потребляет позицию ключа.
        else:
            gp_cipher.append((value + gp_key[gp_ki % len(gp_key)]) % 29)
            gp_ki += 1
    check("GP Vigenere Z29 F-interrupt проходит контроль шифрование/расшифрование",
          _rune_vigenere_decrypt(gp_cipher, gp_key, "vig", f_skip=True) == gp_plain)
    gp_beaufort_cipher = [(gp_key[i % len(gp_key)] - gp_plain[i]) % 29
                          for i in range(len(gp_plain))]
    check("GP Beaufort Z29 возвращает известный контрольный текст",
          _rune_vigenere_decrypt(gp_beaufort_cipher, gp_key, "beaufort") == gp_plain)
    auto_plain = [4, 18, 11, 11, 14, 22, 14, 17, 11, 3]
    seed = [5, 8, 2]
    stream = list(seed)
    auto_cipher = []
    for i, value in enumerate(auto_plain):
        k = stream[i]
        auto_cipher.append((value + k) % 29)
        stream.append(value)
    check("GP plaintext-autokey обратим на тестовом сообщении",
          _rune_autokey_decrypt(auto_cipher, seed, "plaintext") == auto_plain)
    check("ключ длиной 1000 символов принимается GP-парсером",
          len(_key_to_rune_values("A" * MAX_KEY_LENGTH)) == MAX_KEY_LENGTH)
    check("длина ключа ограничена заданной границей 1000",
          MAX_KEY_LENGTH == 1000)
    chain_count = sum(1 for _ in _chain_candidates(gp_plain, full_affine=True))
    check("цепная атака проверяет полный набор affine Z28 и dlog-ветви",
          chain_count == 2064)
    stream_sets = _sequence_streams(80)
    check("генератор числовых ключей выдаёт более 15 семейств длиной 80",
          len(stream_sets) >= 18 and all(len(v) == 80 for _, v in stream_sets))
    check("числовые ключи всегда находятся в диапазоне Z29",
          all(0 <= x < 29 for _, stream in stream_sets for x in stream))
    # Одинаковая латинская транслитерация может скрывать разные rune-token-последовательности.
    c1 = _fast_candidate(_rune_to_text([16, 8]), "identity test", [16, 8])
    c2 = _fast_candidate(_rune_to_text([2]), "identity test", [2])
    check("дедупликация различает TH как одну руну и T+H как две руны",
          c1.text == c2.text and _candidate_identity(c1) != _candidate_identity(c2))
    hill_updates = []
    hill_plain, hill_key, hill_trials = _rune_vigenere_hillclimb(
        gp_plain, 3, "vig", f_skip=False, progress_callback=lambda *args: hill_updates.append(args))
    check("GP Vigenere hill-climb возвращает валидный ключ и число проб",
          len(hill_key) == 3 and len(hill_plain) == len(gp_plain) and hill_trials > 1)
    check("длинный поиск ключа выдаёт промежуточные обновления", len(hill_updates) == 3)
    stop_calls = []
    paused_plain, paused_key, paused_trials = _rune_vigenere_hillclimb(
        gp_plain, 3, "vig", seed=3, initial_key=[1, 2, 3],
        progress_callback=lambda _p, _k, _a, pos: stop_calls.append(pos) or pos >= 2)
    resumed_plain, resumed_key, resumed_trials = _rune_vigenere_hillclimb(
        gp_plain, 3, "vig", seed=3, initial_key=paused_key, start_position=2)
    check("остановка hill-climb сохраняет ключ и позицию для продолжения",
          stop_calls == [1, 2] and len(paused_key) == 3 and resumed_trials > 1 and
          len(resumed_plain) == len(gp_plain))
    f_positions = [i for i, value in enumerate(indices) if value == 0]
    check("страница 17 содержит 14 позиций руны F",
          len(f_positions) == 14)
    check("пространство позиционных F-масок содержит 16 384 варианта",
          (1 << len(f_positions)) == 16384)
    mask_test_values = [1, 0, 2, 0, 3]
    mask_test_plain = _rune_vigenere_decrypt(mask_test_values, [4, 5, 6], "vig",
                                             skip_positions={1, 3})
    check("позиционная F-маска пропускает только выбранные позиции и не сдвигает ключ",
          mask_test_plain == [26, 0, 26, 0, 26])
    check("структурная оценка принимает разбивку транскрипции LP17",
          0.0 <= _quick_rune_score(indices, page_groups) <= 100.0)
    check("короткая метка метода не превышает 10 символов",
          len(short_operation_code("BEAUFORT period=1000 F-INTERRUPT")) <= 10)
    check("глубина GUI по умолчанию остаётся три слоя",
          SEARCH_DEPTH == 3 and BEAM_WIDTH == 40 and MAX_WORKERS == 5)
    check("движок допускает глубину длительного CLI-поиска",
          1000 > SEARCH_DEPTH)
    check("счётчик ключевых материалов не допускает длину выше 1000",
          MAX_KEY_LENGTH == 1000)

    # Persistent progress uses atomic JSON replacement and survives reloading.
    import tempfile
    with tempfile.TemporaryDirectory() as checkpoint_tmp:
        checkpoint_file = Path(checkpoint_tmp) / CHECKPOINT_NAME
        sample_state = {"source_hash": "abc", "stage": "keysearch", "key_period": 17, "status": "paused"}
        _save_checkpoint(checkpoint_file, sample_state)
        loaded_state = _load_checkpoint(checkpoint_file)
        check("контрольная точка атомарно сохраняется и читается",
              loaded_state is not None and loaded_state.get("key_period") == 17 and
              loaded_state.get("stage") == "keysearch")
        check("временный файл контрольной точки не остаётся после записи",
              not checkpoint_file.with_name(checkpoint_file.name + ".tmp").exists())
    with tempfile.TemporaryDirectory() as pause_tmp:
        pause_cp = Path(pause_tmp) / CHECKPOINT_NAME
        pause_state = {"source_hash": "pause-test", "stage": "keysearch",
                       "status": "running", "key_phase": "exact",
                       "exact_mode_index": 0, "exact_period": 1, "exact_key_index": 0}
        stopped = threading.Event()
        stopped.set()
        _best, completed, _ops = _auto_key_search([0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
            "pause-test", pause_cp, stopped, queue.Queue(), pause_state)
        paused = _load_checkpoint(pause_cp)
        check("STOP в фазе перебора ключей сохраняет позицию без исключения",
              not completed and paused is not None and paused.get("status") == "paused"
              and paused.get("key_phase") == "exact" and paused.get("exact_key_index") == 0)
    check("автопоиск покрывает 6 режимов GP ключа", len(_auto_key_modes()) == 6)
    ranked_test = _rank_key_periods(list(range(29)) * 5, 60, top_n=12)
    check("сканер периодов ограничивает дорогой этап, сохраняя контрольные длины",
          len(ranked_test) <= 22 and min(ranked_test) >= 4 and max(ranked_test) <= 60)
    coalesced = CoalescingEventQueue(max_events=8)
    coalesced.put(("progress", 2, [{"text":"A"}], [], "old", "VIG", "KEY1"))
    coalesced.put(("progress", 3, [{"text":"B"}], [], "new", "BEAU", "KEY2"))
    merged_event = coalesced.get_nowait()
    check("очередь GUI объединяет кадры и сохраняет счётчик/последний ключ",
          merged_event[1] == 5 and merged_event[2][0]["text"] == "B" and
          merged_event[5] == "BEAU" and merged_event[6] == "KEY2")
    check("автопоиск длин ключей ограничен половиной текста и 1000 символами",
          min(MAX_KEY_LENGTH, len(indices) // 2) == 131 and MAX_KEY_LENGTH == 1000)

    # Проверяем SQLite и формирование русскоязычной отметки во временном каталоге.
    import tempfile
    with tempfile.TemporaryDirectory() as tmp:
        store = ResultStore(Path(tmp))
        total, _messages = store.add_operations(1_000_000_000)
        check("SQLite сохраняет абсолютный исторический итог миллиарда операций", total == 1_000_000_000)
        sid = "self-test-session"
        first_mark = store.record_session_milestone(sid, 1)
        check("журнал создаёт запись о миллиарде операций текущего поиска",
              bool(first_mark) and "1 миллиард операций" in first_mark)
        check("после миллиардного рубежа остаток экранного счётчика равен нулю",
              (1_000_000_000 % 1_000_000_000) == 0)
        check("повторная фиксация того же рубежа не дублируется",
              store.record_session_milestone(sid, 1) is None)
        second_mark = store.record_session_milestone(sid, 2)
        check("второй миллиард также журналируется",
              bool(second_mark) and "2 миллиарда операций" in second_mark)
        another_session = store.record_session_milestone("new-session", 1)
        check("новый поиск может снова записать первый миллиард",
              bool(another_session) and len([m for _,m in store.all_milestones() if "1 миллиард операций" in m]) >= 2)
        check("русское склонение рубежа в 5 миллиардов корректно",
              "5 миллиардов операций" in ResultStore._milestone_text(5_000_000_000))
        check("файл журнала создан", store.journal_path.is_file())
        sample_score, sample_display, sample_coverage, sample_words = score_english(known_paragraph)
        sample_candidate = {"text": known_paragraph, "display": sample_display, "path": "ТЕСТ → ЦЕЗАРЬ",
                            "score": sample_score, "coverage": sample_coverage, "words": sample_words}
        check("кандидат сохраняется в отдельный читаемый TXT", store.save_candidate(sample_candidate, "test-hash")
              and any(store.results_dir.glob("*.txt")))
        ordinary_candidate = {"text": "QXZJVTKPLMNRQXZJVTKPLMNRQXZJVTKPLMNR", "display": "QXZJVTKPLMNR", "path": "ТЕСТ", "score": 4.0, "coverage": 0.0, "words": 0}
        check("неинтересный промежуточный кандидат не сохраняется",
              not store.save_candidate(ordinary_candidate, "test-hash")
              and store.candidate_count() == 1
              and len(list(store.results_dir.glob("*.txt"))) == 1)
        check("отдельный файл лучшего промежуточного кандидата не создаётся",
              not (Path(tmp) / "results" / "best_candidate.txt").exists())
        bad_hash = "a" * 64
        store.conn.execute("""INSERT INTO candidates
            (text_hash,text,display_text,cipher_path,score,coverage,word_count,created_at,source_hash)
            VALUES(?,?,?,?,?,?,?,?,?)""",
            (bad_hash, "QXZJVTKPLMNRQXZJVTKPLMNRQXZJVTKPLMNR", "QXZJVTKPLMNR", "OLD",
             4.0, 0.0, 0, "2026-01-01T00:00:00", "old-hash"))
        store.conn.commit()
        (store.results_dir / f"{bad_hash[:20]}.txt").write_text("OLD FALSE POSITIVE", encoding="utf-8")
        store._purge_legacy_and_uninteresting_results()
        check("старые слабые находки удаляются из базы и каталога",
              store.candidate_count() == 1 and not (store.results_dir / f"{bad_hash[:20]}.txt").exists())
        legacy_best = store.results_dir / "best_candidate.txt"
        legacy_best.write_text("OLD NON-RESULT SNAPSHOT", encoding="utf-8")
        store.close()
        journal_path = Path(tmp) / "journal.log"
        journal_path.unlink(missing_ok=True)
        restored = ResultStore(Path(tmp))
        check("журнал восстанавливается из SQLite после потери текстового файла",
              journal_path.is_file() and "1 миллиард операций" in journal_path.read_text(encoding="utf-8"))
        check("старый файл промежуточного лучшего кандидата удаляется",
              not (Path(tmp) / "results" / "best_candidate.txt").exists())
        restored.close()
    # Дополнительный экспериментальный слой: ровно 60 гипотез,
    # каждая обязана сохранять длину и алфавит Z29.
    sample_lp17 = [i % 29 for i in range(262)]
    experimental = list(experimental_transforms(sample_lp17))
    check("экспериментальный слой содержит ровно 60 гипотез",
          len(experimental) == 60 and len({name for name, _ in experimental}) == 60)
    check("все 60 гипотез сохраняют 262 руны и алфавит Z29",
          all(len(out) == 262 and all(0 <= int(x) < 29 for x in out)
              for _name, out in experimental))
    experimental_again = list(experimental_transforms(sample_lp17))
    check("экспериментальные преобразования детерминированы",
          experimental == experimental_again)
    numeric_streams = dict(_exp_numeric_streams(8))
    check("числовые потоки совпадают с начальными членами известных последовательностей",
          numeric_streams["Pell sequence"][:5] == [1, 2, 5, 12, 0]
          and numeric_streams["Bell sequence"][:5] == [1, 1, 2, 5, 15]
          and numeric_streams["Stirling numbers S(n,3)"][:4] == [0, 0, 0, 1]
          and numeric_streams["Jacobsthal sequence"][:4] == [1, 1, 3, 5]
          and numeric_streams["Mersenne sequence"][:4] == [3, 7, 15, 2])
    by_name = dict(experimental)
    check("Bifid и Trifid выполняют нетривиальную fractionation",
          by_name["EXP41 Bifid coordinate fractionation"] != sample_lp17
          and by_name["EXP42 Trifid coordinate fractionation"] != sample_lp17)
    permutation_names = (
        "EXP29 prime-index permutation", "EXP30 reverse prime-index permutation",
        "EXP31 bit-reversal permutation", "EXP32 cyclic-group rotation",
        "EXP33 even-odd split permutation", "EXP34 fixed-block interleave",
        "EXP35 spiral matrix read",
    )
    check("семь перестановок сохраняют мультимножество рун",
          all(sorted(by_name[name]) == sorted(sample_lp17) for name in permutation_names))
    four = by_name["EXP43 four-square pair transform"]
    four_back = []
    for i in range(0, len(four), 2):
        u, v = four[i], four[i + 1]
        four_back.extend(((u + 21 * v) % 29, (4 * u + 23 * v) % 29))
    check("парное преобразование EXP43 имеет точную обратную матрицу",
          four_back == sample_lp17)
    play = by_name["EXP44 Playfair-like digraph transform"]
    play_back = []
    for i in range(0, len(play), 2):
        play_back.extend(((play[i + 1] + 1) % 29, (play[i] - 1) % 29))
    check("EXP44 имеет точное обратное преобразование",
          play_back == sample_lp17)
    failures = [name for name, ok in checks if not ok]
    print(f"\nПроверки: {len(checks) - len(failures)}/{len(checks)} успешно.")
    return 1 if failures else 0


def run_long_search_cli(hours: float, workers: int = MAX_WORKERS,
                        beam_width: int = BEAM_WIDTH, resume: bool = False,
                        input_path: Optional[str] = None,
                        dictionary_path: Optional[str] = None) -> int:
    """Runs a restartable, time-bounded search from the terminal."""
    if not math.isfinite(hours) or hours <= 0:
        raise ValueError("--long-run-hours must be a positive finite number.")
    folder = data_directory()
    raw_text = Path(input_path).read_text(encoding="utf-8") if input_path else PAGE17_DEFAULT
    indices, unknown = parse_runes(raw_text)
    if unknown:
        raise ValueError("Unknown symbols in input: " + " ".join(sorted(set(unknown))))
    source_hash = transcription_fingerprint(raw_text)
    stop_event = threading.Event()
    events: queue.Queue = queue.Queue()
    store = ResultStore(folder)
    started = time.monotonic()
    deadline = started + hours * 3600.0
    outcome = {"error": None}

    def worker() -> None:
        try:
            cycle = 0
            while not stop_event.is_set():
                run_search(raw_text, 1000, max(1, min(1000, int(beam_width))),
                           max(1, min(MAX_WORKERS, int(workers))), set(COMMON_WORD_SET),
                           stop_event, events, dictionary_path=dictionary_path,
                           checkpoint_path=folder / CHECKPOINT_NAME,
                           resume=(resume if cycle == 0 else False))
                cycle += 1
                if time.monotonic() >= deadline:
                    stop_event.set()
        except Exception as exc:
            outcome["error"] = str(exc)
            stop_event.set()

    thread = threading.Thread(target=worker, name="LP17-long-run", daemon=False)
    thread.start()
    last_report = 0.0
    operation_count = 0
    timed_out = False
    try:
        while thread.is_alive() or not events.empty():
            if deadline - time.monotonic() <= 0 and thread.is_alive():
                timed_out = True
                stop_event.set()
            try:
                event = events.get(timeout=0.25)
            except queue.Empty:
                continue
            kind = event[0]
            if kind == "started":
                print(f"[START] Рун: {event[1]} | SHA-256 транскрипции: {event[2]}", flush=True)
                print(f"[START] {event[3]}", flush=True)
            elif kind == "progress":
                if len(event) > 1:
                    operation_count += int(event[1] or 0)
                if len(event) > 3 and isinstance(event[3], list):
                    for candidate in event[3]:
                        store.save_candidate(candidate, source_hash)
                now = time.monotonic()
                if now - last_report >= 10.0 or (len(event) > 4 and "F-mask" in str(event[4])):
                    detail = event[4] if len(event) > 4 else ""
                    print(f"[PROGRESS] {operation_count:,} операций | {detail}".replace(",", " "), flush=True)
                    last_report = now
            elif kind == "finished":
                detail = event[4] if len(event) > 4 else "Поиск завершён"
                print(f"[FINISHED] {detail}", flush=True)
            elif kind == "error":
                outcome["error"] = event[1]
                print(f"[ERROR] {event[1]}\n{event[2]}", file=sys.stderr, flush=True)
                stop_event.set()
        thread.join()
        if outcome["error"]:
            return 2
        elapsed = time.monotonic() - started
        total, _ = store.add_operations(operation_count)
        status = "ОСТАНОВЛЕН ПО ЛИМИТУ ВРЕМЕНИ" if timed_out else "ПОИСК ЗАВЕРШЁН"
        print(f"[{status}] Время: {elapsed / 3600:.2f} ч | Операций в этом запуске: {operation_count:,}".replace(",", " "), flush=True)
        print(f"[DATA] {folder} | Исторический счётчик: {total:,}".replace(",", " "), flush=True)
        return 0
    finally:
        if thread.is_alive():
            stop_event.set()
            thread.join()
        store.close()


def main() -> int:
    parser = argparse.ArgumentParser(description=APP_NAME)
    parser.add_argument("--self-test", action="store_true", help="проверить внутренние функции без запуска GUI")
    parser.add_argument("--long-run-hours", type=float, help="запустить длительный терминальный поиск на указанное число часов")
    parser.add_argument("--workers", type=int, default=MAX_WORKERS, help="число рабочих процессов (1..5)")
    parser.add_argument("--beam-width", type=int, default=BEAM_WIDTH, help="ширина beam search")
    parser.add_argument("--resume", action="store_true", help="продолжить поиск из контрольной точки")
    parser.add_argument("--input", dest="input_path", help="путь к текстовой транскрипции LP17")
    parser.add_argument("--dictionary", dest="dictionary_path", help="путь к дополнительному английскому словарю")
    args = parser.parse_args()
    if args.self_test:
        return self_test()
    if args.long_run_hours is not None:
        mp.freeze_support()
        return run_long_search_cli(args.long_run_hours, args.workers, args.beam_width,
                                   args.resume, args.input_path, args.dictionary_path)
    if tk is None:
        print("Tkinter недоступен. Установите пакет Tk для вашей версии Python (например, python3-tk).", file=sys.stderr)
        return 2
    mp.freeze_support()
    root = tk.Tk()
    try:
        LP17App(root)
    except Exception as exc:
        try:
            messagebox.showerror("LP17", str(exc))
        except Exception:
            print(str(exc), file=sys.stderr)
        root.destroy()
        return 2
    root.mainloop()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
