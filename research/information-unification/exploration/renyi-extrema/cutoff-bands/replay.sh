#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B transfer.py
cxx=${CXX:-c++}
build="$(mktemp -d)"
if [ -d /opt/homebrew/opt/mpfr/include ] && [ -d /opt/homebrew/opt/gmp/include ]; then
    set -- -I/opt/homebrew/opt/mpfr/include -I/opt/homebrew/opt/gmp/include \
      -L/opt/homebrew/opt/mpfr/lib -L/opt/homebrew/opt/gmp/lib
else
    set --
fi
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=undefined -fno-sanitize-recover=all
fi
"$cxx" -std=c++17 -O3 -Wall -Wextra -pedantic "$@" bands.cpp -lmpfr -lgmp -o "$build/bands"
"$build/bands"
