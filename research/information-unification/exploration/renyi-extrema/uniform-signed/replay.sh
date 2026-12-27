#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -f "$d/check"; rmdir "$d"' EXIT
mode=
if [ "${1-}" = --mpfr ]; then
    mode=-DFULL_MPFR
    shift
fi
c++ -std=c++17 -Wall -Wextra -pedantic -O2 -ffp-contract=off -fno-fast-math $mode \
    signed.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$d/check"
"$d/check" "$@"
