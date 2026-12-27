#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
awk '/^I scaledz,scaledg;/{exit}{print}' ../uniform-small/centered.cpp > "$d/relaxed-root.hpp"
for name in default mpfr; do
    flag=
    if [ "$name" = mpfr ]; then flag=-DFULL_MPFR; fi
    c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math $flag \
        -I"$d" -I../uniform-small hull.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$d/show"
    "$d/show" > "$d/$name"
done
python3 -B witness.py "$d/default" "$d/mpfr"
