#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check"; rmdir "$tmp"' EXIT
for script in short extended signed-low; do
    python3 -B "$script.py"
done
for source in additional extended middle; do
    c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
        "$source.cpp" $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
    "$tmp/check"
done
