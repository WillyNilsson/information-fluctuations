#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check"; rmdir "$tmp"' EXIT
python3 -B low.py
flag=
if [ "${1-}" = --mpfr ]; then flag=-DFULL_MPFR; shift; fi
c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
   $flag low.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
"$tmp/check" "$@"
