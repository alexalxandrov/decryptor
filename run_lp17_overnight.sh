#!/usr/bin/env bash
# Reproducible LP17 overnight null-model experiment.
# Run with: bash run_lp17_overnight.sh
set -Eeuo pipefail

ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT"

PYTHON="${PYTHON:-python3}"
OUTPUT="${LP17_OUTPUT:-lp17_overnight_9h}"
CONTROLS="${LP17_CONTROLS:-20}"
HOURS_PER_RUN="${LP17_HOURS_PER_RUN:-0.40}"
WORKERS="${LP17_WORKERS:-4}"
BEAM_WIDTH="${LP17_BEAM_WIDTH:-40}"
SEED="${LP17_SEED:-17029}"

echo "[LP17] Repository: $ROOT"
echo "[LP17] Output: $OUTPUT"
echo "[LP17] Budget: $CONTROLS controls + 1 real run, $HOURS_PER_RUN h each"
echo "[LP17] Workers: $WORKERS | Beam width: $BEAM_WIDTH | Seed: $SEED"

echo "[1/3] Python syntax check"
"$PYTHON" -m py_compile start.py validate_results.py null_search.py visualize_lp17.py

echo "[2/3] Unit tests and application self-test"
"$PYTHON" -m unittest discover -s tests -v
"$PYTHON" start.py --self-test

ARGS=(
  --controls "$CONTROLS"
  --hours-per-run "$HOURS_PER_RUN"
  --workers "$WORKERS"
  --beam-width "$BEAM_WIDTH"
  --seed "$SEED"
  --output "$OUTPUT"
)

# On restart, continue after the last completed trial. An interrupted trial is
# archived by null_search.py and rerun from scratch to keep equal time budgets.
if [[ -f "$OUTPUT/manifest.json" ]]; then
  ARGS+=(--resume)
fi

echo "[3/3] Starting complete randomized-control experiment"
if command -v systemd-inhibit >/dev/null 2>&1; then
  systemd-inhibit \
    --what=sleep \
    --why="LP17 overnight cryptanalysis experiment" \
    "$PYTHON" null_search.py "${ARGS[@]}"
else
  echo "[LP17] systemd-inhibit unavailable; prevent system sleep manually."
  "$PYTHON" null_search.py "${ARGS[@]}"
fi
