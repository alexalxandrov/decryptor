# LP17 2.7 — experimental method layer

The application retains the existing GP/Z29, GPCHAIN, Vigenere/Beaufort,
Autokey, Hill, substitution, crib-drag, sequence, and transposition methods
in `start.py`.

The new `lp17_experimental.py` module adds 60 explicitly labelled
experimental hypotheses. They are invoked from the rune-transform worker and
are grouped as follows:

- EXP01–EXP10: arithmetic maps over Z29 and Z28.
- EXP-SEQ: decimal-constant and integer-sequence streams.
- EXP21–EXP28: position-dependent and history-dependent transforms.
- EXP29–EXP36: index and block permutations.
- EXP37–EXP44: classical-cipher analogues over the 29-symbol alphabet.
- EXP45–EXP52: composed transform pipelines.
- EXP53–EXP60: stream splitting, control-symbol, frequency, and encoding
  hypotheses.

These are research hypotheses, not validated descriptions of Liber Primus.
Some are analogues of classical methods adapted to a 29-symbol alphabet rather
than textbook implementations (notably the Porta-, Bifid-, Trifid-,
Four-square-, and Playfair-like transforms). Every emitted candidate preserves
the rune count and remains in Z29, but that does not establish reversibility or
a correct plaintext.

Search defaults are tuned for a 6-core / 12-thread host: depth 3, beam width
40, and at most 5 worker processes. The initial beam reserves slots for both
exact short-key and heuristic AUTO KEY candidates.

Run checks with:

```bash
python -m py_compile start.py lp17_experimental.py
python start.py --self-test
```
