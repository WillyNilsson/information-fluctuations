#!/bin/sh
# Additional tests for a bound on either alphabet. First replay-uniform.sh
# regenerates the first three columns of uniform-small/all.log.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
unset PYTHONOPTIMIZE
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
if [ "$#" -eq 0 ]; then
    set -- input quadratic unsigned separate nearby noowner owner conditional formal
fi
for stage in "$@"; do
    echo "BEGIN $stage"
    case "$stage" in
      input)
        (
          cd uniform-input
          python3 -B low-check.py
          python3 -B clips.py
          python3 -B twolow.py
          c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
              repeat.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$build/repeat"
          "$build/repeat"
        )
        ;;
      quadratic)
        sh uniform-cone/replay.sh
        sh uniform-cone/cone.sh
        ;;
      unsigned)
        sh uniform-ordinary/low.sh
        sh uniform-ordinary/ordinary.sh
        ;;
      separate)
        sh uniform-separate/replay.sh
        ;;
      nearby)
        for test in half domain window windows extra; do
          sh "uniform-smallprice/$test.sh"
        done
        ;;
      noowner)
        sh uniform-noowner/replay.sh
        python3 -B uniform-noowner/audit.py
        ;;
      owner)
        sh uniform-owner/replay.sh
        ;;
      conditional)
        sh uniform-conditional/replay.sh
        ;;
      formal)
        sh uniform-smallprice/lean.sh
        ;;
      *)
        echo "unknown proof group $stage" >&2
        exit 2
        ;;
    esac
    echo "PASS $stage"
done
