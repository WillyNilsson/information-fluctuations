#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check"; rmdir "$tmp"' EXIT
extra=''
if [ "${1-}" = '--mpfr' ]; then extra='-DFULL_MPFR'; shift; fi
if [ "$#" -ne 0 ]; then exit 2; fi
python3 -B local.py
c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math $extra \
    outer.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
"$tmp/check"
