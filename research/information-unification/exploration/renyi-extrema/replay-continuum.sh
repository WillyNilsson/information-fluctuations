#!/bin/sh
# The new steps after the binary support, slope and phase calculations.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
echo "BEGIN edge"
sh uniform-edge/replay.sh
python3 -B uniform-edge/direct.py
echo "PASS edge"
echo "BEGIN origin"
sh uniform-origin/replay.sh
echo "PASS origin"
echo "BEGIN tail"
python3 -B uniform-tail/constants.py
echo "PASS tail"
echo "BEGIN interior"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/run"; rmdir "$tmp"' EXIT
sh uniform-continuum/replay.sh > "$tmp/run"
cat "$tmp/run"
python3 -B - "$tmp/run" <<'PY'
from pathlib import Path
import sys
a = Path(sys.argv[1]).read_text().splitlines()
if a[:2] != ["Arithmetic FULL_MPFR", "degree 4 lower w 1"]:
    raise SystemExit("Unexpected mode")
tiles = [(s[1],int(s[2]),int(s[3])) for s in map(str.split,a[2:]) if s and s[0]=="PASS"]
expected = [("direct",i,j) for i in range(1,14) for j in range(min(i,9))]
expected += [("central",i,0) for i in range(1,10)]
if sorted(tiles) != sorted(expected):
    raise SystemExit("Missing or duplicated starting tile")
print("Confirmed all 81 separated and 9 centered starting tiles")
PY
echo "PASS interior"
