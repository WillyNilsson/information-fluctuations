#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
sh replay-extreme.sh
sh low/replay.sh
python3 -B low/neighbors.py
echo 'PASS: cumulative numerical and Lean checks through d=429.'
