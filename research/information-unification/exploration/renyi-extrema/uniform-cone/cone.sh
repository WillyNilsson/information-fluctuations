#!/bin/sh
set -eu
cd "$(dirname "$0")"
scratch=$(mktemp -d)
trap 'rm -f "$scratch/check" "$scratch/rerun.cpp"; rmdir "$scratch"' EXIT
build(){
    c++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math -I. "$1" \
      $(pkg-config --cflags --libs mpfr gmp) -o "$scratch/check"
}
if [ "${1-}" != --pressure-only ]; then
    build singleton.cpp
    "$scratch/check"
    build secants.cpp
    "$scratch/check"
    python3 -B rerun.py > "$scratch/rerun.cpp"
    build "$scratch/rerun.cpp"
    "$scratch/check"
fi
if [ "${1-}" != --short-only ]; then
    build pressure.cpp
    "$scratch/check" "${2:-2}" "${3:-423}"
fi
