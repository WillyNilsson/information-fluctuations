#!/bin/sh
# Usage: sh higher/replay.sh [--sanitize]
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
cxx=${CXX:-c++}
flags='-O3'
case "${1:-}" in
  '') ;;
  --sanitize) flags='-O2 -fsanitize=undefined -fno-sanitize-recover=all' ;;
  *) exit 2 ;;
esac
cppflags=$(pkg-config --cflags mpfr gmp)
libraries=$(pkg-config --libs mpfr gmp)
"$cxx" --version | head -n 1
pkg-config --modversion mpfr gmp
python3 -B inputs.py
python3 -B transfer.py
for src in bands stationary; do
    "$cxx" -std=c++17 $flags -Wall -Wextra -pedantic -ffp-contract=off $cppflags "$src.cpp" $libraries -o "$out/$src"
    "$out/$src"
done
printf 'PASS: four- and five-symbol calculations. Binaries in %s\n' "$out"
