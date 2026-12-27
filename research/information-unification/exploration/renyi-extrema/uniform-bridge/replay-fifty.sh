#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
extra=''
if [ "${1-}" = '--mpfr' ]; then extra='-DFULL_MPFR'; shift; fi
for f in fifty-pair fifty-extra fifty-mass; do
    c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math $extra \
        "$f.cpp" $(pkg-config --cflags --libs mpfr gmp) -o "$build/$f"
done
python3 -B ../uniform-high/build-finite.py > "$build/table"
"$build/fifty-mass" "$build/table" ../uniform-small/all.log
"$build/fifty-extra"
"$build/fifty-pair" > "$build/fifty-pair.log"
cat "$build/fifty-pair.log"
python3 -B fifty.py "$build/fifty-pair.log"
