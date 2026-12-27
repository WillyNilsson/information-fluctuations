#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check"; rmdir "$tmp"' EXIT
c++ -std=c++17 -Wall -Wextra -pedantic -O3 -ffp-contract=off -fno-fast-math separate.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
"$tmp/check" "${1:-2}" "${2:-423}"
