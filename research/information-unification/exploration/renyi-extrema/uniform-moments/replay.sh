#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
   terminal.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/terminal"
"$tmp/terminal"
python3 -B ../uniform-largeorder/constants.py
