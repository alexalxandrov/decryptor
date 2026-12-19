# LP17 2.8 — structure-aware long-run search

## What changed

- Source hashes now include the exact normalized transcription, including word-group separators and line breaks. A checkpoint created for a different layout will not be resumed accidentally.
- The key optimizer receives the original rune group lengths and adds a modest word-boundary signal to its language score. This treats source boundaries as evidence, not as an unquestionable rule.
- Each selected long key period uses three independent initializations and two coordinate-descent sweeps.
- For the 12 strongest key candidates, the program exhaustively tests every positional F-interrupter mask. LP17 contains 14 F-runes, so each seed key is tested against 2^14 = 16,384 masks. The scan is checkpointed every 256 masks and can resume.
- The terminal long-run mode repeats fresh search cycles with new seed salts until the requested time limit. Each cycle uses the same transcription and persistent result/checkpoint store.

## Basic validation

```bash
python3 -m py_compile start.py
python3 start.py --self-test
```

The self-test includes transcription layout/hash checks, the 65-group / 262-rune page-17 input check, F-mask cardinality, positional key-stream skip semantics, and the pre-existing algorithm/storage checks.

## Long-run command

Start with a short validation run:

```bash
python3 start.py --long-run-hours 0.25 --workers 4 --beam-width 40
```

Then run a longer experiment:

```bash
python3 start.py --long-run-hours 24 --workers 4 --beam-width 40
```

Resume a run that was stopped at its time limit:

```bash
python3 start.py --long-run-hours 24 --workers 4 --beam-width 40 --resume
```

Optional input and dictionary:

```bash
python3 start.py --long-run-hours 6 --workers 4 --beam-width 40 \
  --input ./lp17.txt --dictionary ./english_words.txt
```

The search writes lp17_checkpoint.json, the key-candidate JSONL ledger, lp17_checkpoint_roots.json.gz, lp17_results.sqlite3, and readable candidates under results/ beside start.py.

## Suggested test sequence

1. Run the self-test and compile check.
2. Run a 15-minute search with four workers. Confirm that the F-mask stage reports 16,384 masks per seed key, checkpoint timestamps advance, and results are written.
3. Stop at the time limit and rerun with --resume. Confirm that the key/mask cursor continues rather than returning to the first mask.
4. Run a 1-hour test with four workers and compare operations per hour against a five-worker run. Keep the faster stable setting.
5. Only after these checks, start a multi-hour/day run. Monitor CPU temperature, RAM, disk usage, and the checkpoint/result files.

## Important scientific limitation

Version 2.8 does not claim a Liber Primus decryption. It improves search control, structure retention, and F-interrupter coverage, but the scoring function remains heuristic. The repository still does not include a verified ciphertext/plaintext fixture set for the solved LP pages. Therefore the CI self-test is a software regression test, not an end-to-end cryptographic validation against DIVINITY or FIRFUMFERENFE. Add trusted source transcriptions and exact plaintexts as independent fixtures before treating those known solutions as a formal acceptance test.

A candidate should be accepted only when it produces coherent language, respects plausible page structure, uses a reproducible mechanism, and survives independent verification on material not used to tune the candidate.
