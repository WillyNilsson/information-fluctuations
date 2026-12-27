#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
for item in extend ends smallprice signed ../support-check; do
    echo "$item"
    c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math "$item.cpp" $(pkg-config --cflags --libs mpfr gmp) -o "$build/test"
    "$build/test"
done
echo 'PASS: extended comparisons, signed coefficients and supporting low-row checks.'
