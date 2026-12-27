#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
flag=
if [ "${1-}" = --mpfr ]; then flag=-DFULL_MPFR; shift; fi
c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
   $flag ordinary.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
if [ "$#" -eq 0 ]; then
  "$tmp/check" knots.txt ../uniform-small/all.log
else
  for d do
    python3 -B - "$d" > "$tmp/tab" <<'PY'
from pathlib import Path
import sys
n = int(sys.argv[1])
if not 3 <= n <= 424:
    raise ValueError(n)
lines = iter(Path('knots.txt').read_text().splitlines())
for index in range(3, n+1):
    head = next(lines)
    data = [head] + [next(lines) for _ in range(int(head.split()[2]))]
print(*data, sep='\n')
PY
    "$tmp/check" "$tmp/tab" ../uniform-small/all.log "$d"
  done
fi
