#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check"; rmdir "$tmp"' EXIT
flag=-DFULL_MPFR
case "$#" in
0) ;;
1) if [ "$1" = --quick ]; then flag=; else exit 2; fi ;;
*) exit 2 ;;
esac
c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
   $flag small.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
"$tmp/check"
