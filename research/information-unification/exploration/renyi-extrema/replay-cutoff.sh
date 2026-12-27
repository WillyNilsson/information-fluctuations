#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh replay-all-d.sh
sh cutoff-bands/replay.sh
sh cutoff-roots/replay.sh
python3 -B cutoff/pressure.py
python3 -B cutoff/outlier.py
python3 -B cutoff/blocks.py
sh columns-lean/verify.sh
sh rigidity-lean/verify.sh
echo 'PASS: cumulative numerical and Lean replay through the cutoff review.'
