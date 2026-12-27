#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B curvature.py
c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
   curvature.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/curvature"
"$tmp/curvature"
