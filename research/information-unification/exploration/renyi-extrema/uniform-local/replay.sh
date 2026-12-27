#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -f "$d/verify" "$d/relaxed-root.hpp"; rmdir "$d"' EXIT
awk '/^I scaledz,scaledg;/{exit}{print}' ../uniform-small/centered.cpp > "$d/relaxed-root.hpp"
c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
    -DFULL_MPFR -I"$d" -I../uniform-small quartic.cpp $(pkg-config --cflags --libs mpfr gmp) \
    -o "$d/verify"
"$d/verify"
