#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
flag=
if [ "${1-}" = --mpfr ]; then flag=-DFULL_MPFR; shift; fi
if [ "$#" -eq 0 ]; then set -- A B C; fi
groups=$*
for group in $groups; do
    echo "BEGIN comparison $group"
    python3 -B windows.py "$group" > "$tmp/window.cpp"
    c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
       $flag -I. "$tmp/window.cpp" $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
    "$tmp/check"
done
