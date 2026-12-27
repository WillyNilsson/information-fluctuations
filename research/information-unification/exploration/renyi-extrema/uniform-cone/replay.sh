#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/scalar" "$tmp/weak"; rmdir "$tmp"' EXIT
flags='-std=c++17 -Wall -Wextra -O2 -ffp-contract=off -fno-fast-math'
c++ $flags -DFULL_MPFR scalar.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/scalar"
"$tmp/scalar"
c++ $flags weak.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/weak"
"$tmp/weak"
