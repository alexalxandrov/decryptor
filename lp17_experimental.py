# -*- coding: utf-8 -*-
"""
Experimental LP17 transforms.
All transforms preserve token count and return values in Z29.
These are testable hypotheses, not claims about the actual cipher.
"""
from __future__ import annotations

import math
from decimal import Decimal, localcontext
from functools import lru_cache
from typing import Iterable, List, Sequence, Tuple

MOD = 29
RUNE_COUNT = 29
RUNNING_KEY = "LIBERPRIMUSCICADAPRIMUS"
PORTA_KEY = "PORTA"
FOUR_SQUARE_KEY = (2, 7, 11, 19)


def _norm(values: Sequence[int]) -> List[int]:
    return [int(x) % MOD for x in values]


def _prime_stream(n: int) -> List[int]:
    out, x = [], 2
    while len(out) < n:
        if all(x % p for p in range(2, int(x ** .5) + 1)):
            out.append(x)
        x += 1
    return out


def _digits_constant(kind: str, n: int) -> List[int]:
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
    return [int(ch) % MOD for ch in digits.ljust(n, "0")[:n]]


@lru_cache(maxsize=8)
def _numeric_streams(n: int) -> List[Tuple[str, List[int]]]:
    primes = _prime_stream(n + 1)
    pell, jacob, mersenne = [0, 1], [0, 1], []
    for i in range(n + 2):
        pell.append((2 * pell[-1] + pell[-2]) % MOD)
        jacob.append((jacob[-1] + 2 * jacob[-2]) % MOD)
    m = 1
    for i in range(n):
        m = (2 * m + 1) % MOD
        mersenne.append(m)
    bell_rows = [[1]]
    bell = [1]
    for row in range(1, n + 1):
        # Bell triangle: first element is previous row's last element.
        prev_row = bell_rows[-1]
        new = [prev_row[-1]]
        for j in range(1, row + 1):
            new.append((new[-1] + prev_row[j - 1]) % MOD)
        bell_rows.append(new)
        bell.append(new[0])
    stirling = []
    prev = [1]
    for row in range(n):
        stirling.append(prev[min(row, 3)] if len(prev) > min(row, 3) else 0)
        cur = [0] * (len(prev) + 1)
        for k in range(1, len(cur)):
            left = prev[k - 1] if k - 1 < len(prev) else 0
            same = prev[k] if k < len(prev) else 0
            cur[k] = (left + k * same) % MOD
        prev = cur
    return [
        ("e digits", _digits_constant("e", n)),
        ("sqrt2 digits", _digits_constant("sqrt2", n)),
        ("sqrt3 digits", _digits_constant("sqrt3", n)),
        ("golden-ratio digits", _digits_constant("phi", n)),
        ("Pell sequence", [pell[i + 1] for i in range(n)]),
        ("Bell sequence", bell[:n]),
        ("Stirling numbers S(n,3)", stirling[:n]),
        ("Jacobsthal sequence", [jacob[i + 1] for i in range(n)]),
        ("Mersenne sequence", mersenne[:n]),
        ("periodic prime residues", [primes[i] % MOD for i in range(n)]),
    ]


def _columnar(values: Sequence[int], width: int, reverse: bool = False) -> List[int]:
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


def _rail_fence(values: Sequence[int], rails: int) -> List[int]:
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


def _affine(values: Sequence[int], a: int, b: int) -> List[int]:
    return [(a * int(v) + b) % MOD for v in values]


def _vigenere(values: Sequence[int], key: Sequence[int], mode: str = "vig") -> List[int]:
    if not key:
        return list(values)
    out = []
    for i, v in enumerate(values):
        k = int(key[i % len(key)]) % MOD
        if mode == "beaufort":
            out.append((k - int(v)) % MOD)
        elif mode == "variant":
            out.append((int(v) + k) % MOD)
        else:
            out.append((int(v) - k) % MOD)
    return out


def _bifid(values: Sequence[int]) -> List[int]:
    # Bifid-like coordinate fractionation on a 5x6 square (cell 29 is unused).
    coords = [(int(v) // 6, int(v) % 6) for v in values]
    flat = [x for pair in coords for x in pair]
    return [((flat[i] * 6 + flat[i + 1]) % 29) for i in range(0, len(flat), 2)]


def _trifid(values: Sequence[int]) -> List[int]:
    # 3x3x4 coordinate regrouping; reversible only under the stated fixed block convention.
    coords = [(int(v) // 12, (int(v) // 4) % 3, int(v) % 4) for v in values]
    flat = [x for triple in coords for x in triple]
    out = []
    for i in range(0, len(flat) - 2, 3):
        a, b, c = flat[i:i + 3]
        out.append((a * 12 + b * 4 + c) % 29)
    if len(out) < len(values):
        out.extend(_norm(values[len(out):]))
    return out[:len(values)]


def _four_square(values: Sequence[int]) -> List[int]:
    # A pairwise affine bijection over Z29; an experimental four-square analogue.
    out = []
    a, b, c, d = FOUR_SQUARE_KEY
    for i in range(0, len(values), 2):
        x = int(values[i]) % MOD
        y = int(values[i + 1]) % MOD if i + 1 < len(values) else 0
        u = (a * x + b * y) % MOD
        v = (c * x + d * y) % MOD
        out.append(u)
        if i + 1 < len(values):
            out.append(v)
    return out


def _playfair_like(values: Sequence[int]) -> List[int]:
    out = []
    for i in range(0, len(values), 2):
        x = int(values[i]) % MOD
        y = int(values[i + 1]) % MOD if i + 1 < len(values) else 0
        out.append((y + 1) % MOD)
        if i + 1 < len(values):
            out.append((x - 1) % MOD)
    return out


def experimental_transforms(values: Sequence[int]) -> Iterable[Tuple[str, List[int]]]:
    """Yield 60 additional experimental hypothesis families."""
    v = _norm(values)
    n = len(v)
    if n < 3:
        return

    # A. GP arithmetic (10)
    yield "EXP01 inverse elements Z29", [0 if x == 0 else pow(x, -1, MOD) for x in v]
    yield "EXP02 square map Z29", [pow(x, 2, MOD) for x in v]
    yield "EXP03 cumulative inverse product Z29", _cum_inverse_product(v)
    yield "EXP04 quadratic-residue indicator", [1 if x == 0 or pow(x, 14, MOD) == 1 else 0 for x in v]
    yield "EXP05 Legendre-symbol map", [0 if x == 0 else (1 if pow(x, 14, MOD) == 1 else 28) for x in v]
    logs = {pow(2, k, MOD): k for k in range(28)}
    yield "EXP06 discrete logarithm base 2", [logs.get(x, 0) for x in v]
    yield "EXP07 quadratic map x2+x+1", [(x*x + x + 1) % MOD for x in v]
    yield "EXP08 piecewise affine Z29", [((3*x+1) if x < 14 else (5*x+7)) % MOD for x in v]
    yield "EXP09 reversed GP ordering", [28 - x for x in v]
    yield "EXP10 Z29 to Z28 step map", [((x - 1) % 28) for x in v]

    # B. Mathematical streams (10)
    for name, stream in _numeric_streams(n):
        yield "EXP-SEQ " + name, [(x - stream[i]) % MOD for i, x in enumerate(v)]

    # C. Position and history (8)
    yield "EXP21 xor-like Z29 bit map", [((x ^ (i % 29)) % MOD) for i, x in enumerate(v)]
    yield "EXP22 dependency on two previous runes", _history(v, 2)
    yield "EXP23 dependency on three previous runes", _history(v, 3)
    acc = 0
    ssum = []
    for x in v:
        ssum.append((x - acc) % MOD)
        acc = (acc + x) % MOD
    yield "EXP24 cumulative-sum feedback", ssum
    acc = 1
    prod = []
    for x in v:
        prod.append((x * pow(acc, -1, MOD)) % MOD if acc else x)
        acc = (acc * (x or 1)) % MOD
    yield "EXP25 cumulative-product feedback", prod
    yield "EXP26 two-seed recurrence", _seed_recurrence(v, (0, 1))
    yield "EXP27 three-seed recurrence", _seed_recurrence(v, (0, 1, 1))
    yield "EXP28 position plus previous rune", [((x - i - (v[i-1] if i else 0)) % MOD) for i, x in enumerate(v)]

    # D. Permutations (8)
    primes = _prime_stream(n)
    order = sorted(range(n), key=lambda i: (primes[i] % n, i))
    yield "EXP29 prime-index permutation", [v[i] for i in order]
    yield "EXP30 reverse prime-index permutation", [v[i] for i in reversed(order)]
    width = max(2, 1 << max(1, (n - 1).bit_length() - 1))
    yield "EXP31 bit-reversal permutation", _bit_reverse(v)
    yield "EXP32 cyclic-group rotation", v[(n // 3):] + v[:(n // 3)]
    yield "EXP33 even-odd split permutation", v[::2] + v[1::2]
    yield "EXP34 fixed-block interleave", _block_interleave(v, 7)
    yield "EXP35 spiral matrix read", _spiral(v)
    yield "EXP36 sort by GP prime-value key", [x for _, x in sorted(enumerate(v), key=lambda p: (PRIMES[p[1]], p[0]))]

    # E. Classical cipher analogues (8)
    yield "EXP37 Porta-like keyed transform", _vigenere(v, _key("PORTA"), "variant")
    yield "EXP38 Gronsfeld numeric key", _vigenere(v, [p % 10 for p in _prime_stream(11)], "vig")
    yield "EXP39 running-key transform", _vigenere(v, _key(RUNNING_KEY), "vig")
    yield "EXP40 feedback autokey", _feedback_autokey(v)
    yield "EXP41 Bifid coordinate fractionation", _bifid(v)
    yield "EXP42 Trifid coordinate fractionation", _trifid(v)
    yield "EXP43 four-square pair transform", _four_square(v)
    yield "EXP44 Playfair-like digraph transform", _playfair_like(v)

    # F. Combined pipelines (8)
    col = _columnar(v, 7)
    yield "EXP45 transposition then affine", _affine(col, 5, 8)
    yield "EXP46 affine then transposition", _columnar(_affine(v, 5, 8), 7)
    chain = _history(v, 1)
    yield "EXP47 chain then Vigenere", _vigenere(chain, _key("CICADA"), "vig")
    vig = _vigenere(v, _key("PRIMUS"), "vig")
    yield "EXP48 Vigenere then chain", _history(vig, 1)
    yield "EXP49 double Vigenere", _vigenere(_vigenere(v, _key("LIBER")), _key("PRIMUS"))
    yield "EXP50 alternating two modes", [((x - _key("LIBER")[i % 5]) if i % 2 == 0 else (x + _key("PRIMUS")[i % 6])) % MOD for i, x in enumerate(v)]
    even_key, odd_key = _key("NORTH"), _key("SOUTH")
    yield "EXP51 separate even-odd keys", [((x - (even_key[(i//2) % len(even_key)] if i % 2 == 0 else odd_key[(i//2) % len(odd_key)])) % MOD) for i, x in enumerate(v)]
    yield "EXP52 block-specific keys", _block_keys(v)

    # G. Structural models (8)
    yield "EXP53 split streams independent shifts", _split_streams(v)
    yield "EXP54 split and merge three streams", _three_stream_merge(v, (1, 2, 3))
    yield "EXP55 zero-rune control skip", _zero_control(v)
    yield "EXP56 frequency-rank-derived key", _frequency_key(v)
    yield "EXP57 digraph encoding analogue", _digraph_mix(v)
    yield "EXP58 variable-length position encoding analogue", [((x - (i % (x + 1))) % MOD) for i, x in enumerate(v)]
    yield "EXP59 marker removal and zero padding", [x for x in v if x != 0][:n] + [0] * max(0, n - sum(x != 0 for x in v))
    yield "EXP60 multiple independent messages", _three_stream_merge(v, (4, 7, 11))


PRIMES = _prime_stream(29)


def _cum_inverse_product(v: Sequence[int]) -> List[int]:
    out, acc = [], 1
    for x in v:
        inv = 0 if x == 0 else pow(x, -1, MOD)
        out.append((inv * acc) % MOD)
        acc = (acc * (x or 1)) % MOD
    return out


def _history(v: Sequence[int], lag: int) -> List[int]:
    out = []
    for i, x in enumerate(v):
        prev = sum(v[max(0, i-lag):i]) % MOD
        out.append((x - prev) % MOD)
    return out


def _seed_recurrence(v: Sequence[int], seed: Sequence[int]) -> List[int]:
    state = list(seed)
    out = []
    for x in v:
        k = sum(state[-2:]) % MOD
        out.append((x - k) % MOD)
        state.append(x)
    return out


def _key(text: str) -> List[int]:
    return [ord(c) - 65 for c in text if "A" <= c <= "Z"]


def _feedback_autokey(v: Sequence[int]) -> List[int]:
    out, prev = [], 0
    for x in v:
        p = (x - prev) % MOD
        out.append(p)
        prev = p
    return out


def _bit_reverse(v: Sequence[int]) -> List[int]:
    n = len(v)
    bits = max(1, (n - 1).bit_length())
    order = []
    for i in range(1 << bits):
        rev = int(format(i, f"0{bits}b")[::-1], 2)
        if rev < n:
            order.append(rev)
    return [v[i] for i in order[:n]]


def _block_interleave(v: Sequence[int], block: int) -> List[int]:
    chunks = [list(v[i:i+block]) for i in range(0, len(v), block)]
    out = []
    for col in range(block):
        for chunk in chunks:
            if col < len(chunk):
                out.append(chunk[col])
    return out


def _spiral(v: Sequence[int]) -> List[int]:
    n = len(v)
    width = max(2, int(math.ceil(math.sqrt(n))))
    height = int(math.ceil(n / width))
    grid = [list(v[r*width:(r+1)*width]) for r in range(height)]
    out = []
    top, bottom, left, right = 0, height-1, 0, width-1
    while top <= bottom and left <= right:
        for c in range(left, right+1):
            if c < len(grid[top]):
                out.append(grid[top][c])
        top += 1
        for r in range(top, bottom+1):
            if right < len(grid[r]):
                out.append(grid[r][right])
        right -= 1
        if top <= bottom:
            for c in range(right, left-1, -1):
                if c < len(grid[bottom]):
                    out.append(grid[bottom][c])
            bottom -= 1
        if left <= right:
            for r in range(bottom, top-1, -1):
                if left < len(grid[r]):
                    out.append(grid[r][left])
            left += 1
    return (out + list(v))[:n]


def _block_keys(v: Sequence[int]) -> List[int]:
    keys = [_key("LIBER"), _key("PRIMUS"), _key("CICADA"), _key("GEMATRIA")]
    out = []
    for i, x in enumerate(v):
        block = (i // 16) % len(keys)
        key = keys[block]
        out.append((x - key[i % len(key)]) % MOD)
    return out


def _split_streams(v: Sequence[int]) -> List[int]:
    even, odd = v[::2], v[1::2]
    even = [(x - 3) % MOD for x in even]
    odd = [(x + 5) % MOD for x in odd]
    out = []
    for i in range(max(len(even), len(odd))):
        if i < len(even): out.append(even[i])
        if i < len(odd): out.append(odd[i])
    return out


def _three_stream_merge(v: Sequence[int], shifts: Sequence[int] = (1, 2, 3)) -> List[int]:
    streams = [v[i::3] for i in range(3)]
    streams = [[(x - (j + shifts[k])) % MOD for j, x in enumerate(s)] for k, s in enumerate(streams)]
    out = []
    for i in range(max(map(len, streams))):
        for s in streams:
            if i < len(s): out.append(s[i])
    return out


def _zero_control(v: Sequence[int]) -> List[int]:
    out, key_index = [], 0
    key = _key("CICADA")
    for x in v:
        if x == 0:
            out.append(0)
            continue
        out.append((x - key[key_index % len(key)]) % MOD)
        key_index += 1
    return out


def _frequency_key(v: Sequence[int]) -> List[int]:
    counts = {x: v.count(x) for x in set(v)}
    rank = {x: i for i, x in enumerate(sorted(counts, key=lambda z: (-counts[z], z)))}
    return [(x - rank.get(x, 0)) % MOD for x in v]


def _digraph_mix(v: Sequence[int]) -> List[int]:
    out = []
    for i in range(0, len(v), 2):
        a = v[i]
        b = v[i+1] if i+1 < len(v) else 0
        out.append((a + 5*b) % MOD)
        if i+1 < len(v):
            out.append((b + 7*a) % MOD)
    return out
