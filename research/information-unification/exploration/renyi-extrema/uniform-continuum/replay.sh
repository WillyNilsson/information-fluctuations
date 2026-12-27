#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check"; rmdir "$tmp"' EXIT
flag=-DFULL_MPFR
case "${1-}" in
  --quick) flag=''; shift ;;
esac
test "$#" = 0
c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
   $flag interior.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
"$tmp/check"
