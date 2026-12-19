# LP17 2.7 — single-file implementation

All application code and all 60 additional experimental hypotheses are contained in `start.py`. No auxiliary Python module is required.

The existing methods remain in the same file: GP/Z29 arithmetic, GPCHAIN, Vigenere/Beaufort, Autokey, Hill, substitution, crib-drag, numerical sequences, Rail Fence, and columnar transposition.

The additional hypotheses are grouped as follows:

- EXP01–EXP10: arithmetic maps over Z29 and Z28.
- EXP-SEQ: decimal-constant and integer-sequence streams.
- EXP21–EXP28: position-dependent and history-dependent transforms.
- EXP29–EXP36: index and block permutations.
- EXP37–EXP44: classical-cipher analogues over the 29-symbol alphabet.
- EXP45–EXP52: composed transform pipelines.
- EXP53–EXP60: stream splitting, control-symbol, frequency, and encoding hypotheses.

Bifid and Trifid are implemented as coordinate-fractionation analogues over fixed 5x6 and 3x3x4 coordinate spaces. Porta, Four-square, and Playfair are explicitly labelled analogues rather than textbook implementations. The hypotheses are not validated descriptions of Liber Primus.

Search defaults: depth 3, beam width 40, at most 5 worker processes. These settings are a starting point for the previously discussed 6-core / 12-thread host, not a claim that five workers are optimal for every system.

Run checks:

```bash
python -m py_compile start.py
python start.py --self-test
```

The self-test checks the 60 transforms on a 262-rune input, output alphabet and length, deterministic output, permutation preservation, and inverse mappings for the pairwise EXP43 and EXP44 transforms.
