#!/bin/sh
# Use SANITIZE=1 for a checked undefined-behavior run.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cxx=${CXX:-c++}
flags='-O3'
if [ "${SANITIZE:-0}" = 1 ]; then
    flags='-O2 -fsanitize=undefined -fno-sanitize-recover=all'
fi
cflags=$(pkg-config --cflags mpfr gmp)
libraries=$(pkg-config --libs mpfr gmp)
"$cxx" --version | head -n 1
"$cxx" -std=c++17 $flags -Wall -Wextra -pedantic -ffp-contract=off $cflags \
  roots.cpp $libraries -o "$out/roots"
"$out/roots"
