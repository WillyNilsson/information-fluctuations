#!/bin/sh
set -eu
cd "$(dirname "$0")"
dir=$(mktemp -d)
trap 'rm -f "$dir/wide"; rmdir "$dir"' EXIT
c++ -std=c++17 -Wall -Wextra -pedantic -O2 -ffp-contract=off -fno-fast-math wide.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$dir/wide"
"$dir/wide"
