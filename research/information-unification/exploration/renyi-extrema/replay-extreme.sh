#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh replay-unequal.sh
sh slack-lean/verify.sh
sh clip-lean/verify.sh
sh extreme/replay.sh
echo 'PASS: cumulative numerical and Lean replay through the signed comparison.'

python3 extreme/constants.py
python3 extreme/stability.py
python3 extreme/continuation.py
echo "PASS: localization and continuation through d=552."
