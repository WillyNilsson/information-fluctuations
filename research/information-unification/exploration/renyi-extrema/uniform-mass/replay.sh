#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -f "$d/check" "$d/table"; rmdir "$d"' EXIT
mode=
if [ "$#" -gt 0 ] && [ "$1" = --mpfr ]; then
    mode=-DFULL_MPFR
    shift
fi
python3 -B ../uniform-high/build-finite.py > "$d/table"
c++ -std=c++17 -Wall -Wextra -pedantic -O3 -ffp-contract=off -fno-fast-math $mode \
    floors.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$d/check"
"$d/check" "$d/table" ../uniform-small/all.log
