#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
flag=
if [ "${1-}" = --mpfr ]; then flag=-DFULL_MPFR; shift; fi
python3 -B pairs.py > "$tmp/pairs.cpp"
c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
   $flag -I. "$tmp/pairs.cpp" $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
for s in 1 2 3 4
do
  "$tmp/check" "$s" "$@"
done
