#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
extra=''
if [ "${1-}" = '--mpfr' ]; then extra='-DFULL_MPFR'; shift; fi
for f in small-pair small-extra; do
    c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math $extra \
        "$f.cpp" $(pkg-config --cflags --libs mpfr gmp) -o "$build/$f"
done
"$build/small-extra"
"$build/small-pair" > "$build/small-pair.log"
cat "$build/small-pair.log"
python3 -B small.py "$build/small-pair.log"
