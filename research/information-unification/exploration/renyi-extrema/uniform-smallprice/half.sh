#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B half.py "$tmp/half.cpp"
c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
   -DFULL_MPFR -I. "$tmp/half.cpp" $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
"$tmp/check"
