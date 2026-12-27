#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -f "$d/curvature" "$d/relaxed-root.hpp"; rmdir "$d"' EXIT
# Reuse just the verified root code through root(), excluding the other program's main.
awk '/^I scaledz,scaledg;/{exit}{print}' ../uniform-small/centered.cpp > "$d/relaxed-root.hpp"
c++ -O2 -std=c++17 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math -DFULL_MPFR \
    -I"$d" -I../uniform-small curvature.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$d/curvature"
"$d/curvature"
