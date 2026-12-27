#!/bin/sh
# Run offline, sequentially. Groups can also be requested individually.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
unset PYTHONOPTIMIZE
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
compile_proof() {
    c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
        "$1.cpp" $(pkg-config --cflags --libs mpfr gmp) -o "$build/$1"
}
verify_slopes() {
    python3 -B - "$build/slopes" <<'PY'
import sys
from pathlib import Path
def data(path):
    rows = []
    for line in Path(path).read_text().splitlines():
        if line and line[0].isdigit():
            k,lo,hi = map(int,line.split()[:3])
            assert 0 < hi-lo <= 2
            rows.append((k,lo,hi))
    assert [r[0] for r in rows] == list(range(1,424))
    return rows
# The downstream certificates read exactly these three integer columns.
assert data(sys.argv[1]) == data("uniform-small/all.log")
print("PASS regenerated all 423 slope enclosures.")
PY
}
if [ "$#" -eq 0 ]; then
    set -- baseline algebra relaxed high mass bridge lower large signed sub finite binary
fi
for stage in "$@"; do
    echo "BEGIN $stage"
    case "$stage" in
      baseline)
        sh replay-endpoint.sh
        ;;
      algebra)
        sh aggregate-lean/verify.sh
        sh uniform-lean/verify.sh
        sh uniform-close-lean/verify.sh
        sh uniform-check-lean/verify.sh
        ;;
      relaxed)
        sh uniform-small/replay.sh > "$build/slopes"
        cat "$build/slopes"
        verify_slopes
        python3 -B uniform/compare.py "$build/slopes"
        sh uniform/replay.sh
        python3 -B uniform/bands.py
        python3 -B uniform-audit/nodes.py
        ;;
      high)
        (
          cd uniform-high
          for job in finite lowmix moderate; do
            proposal=$job
            if [ "$job" = lowmix ]; then proposal=low; fi
            python3 -B "build-$proposal.py" > "$build/table"
            compile_proof "$job"
            "$build/$job" "$build/table" ../uniform-small/all.log
          done
        )
        python3 -B uniform-high-audit/parameters.py
        ;;
      large)
        (
          cd uniform-high
          python3 -B guard.py
          python3 -B fifteen.py
          for job in ten-small ten-guard regular skew-small; do
            compile_proof "$job"
            "$build/$job"
          done
        )
        sh uniform-low/replay.sh
        python3 -B uniform-low/signed-review.py
        ;;
      mass)
        sh uniform-mass/replay.sh
        python3 -B uniform-mass/consequences.py
        ;;
      bridge)
        for script in replay-fifty replay-seventy replay-hundred replay-small replay; do
          sh "uniform-bridge/$script.sh"
        done
        python3 -B uniform-low/bridge-check.py
        ;;
      lower)
        (
          cd uniform-low
          for job in strict-charge compression retained; do
            compile_proof "$job"
            "$build/$job"
          done
        )
        ;;
      signed)
        sh uniform-signed/replay.sh
        ;;
      sub)
        python3 -B uniform-sub/replay.py
        ;;
      finite)
        sh uniform-finite/replay.sh
        sh uniform-finite/blocks.sh
        sh uniform-check-lean/crosscheck.sh
        ;;
      binary)
        sh uniform-binary/replay.sh
        sh uniform-erasure/replay.sh
        sh uniform-erasure/curvature.sh
        sh uniform-binary-lean/verify.sh
        ;;
      *)
        echo "unknown proof group $stage" >&2
        exit 2
        ;;
    esac
    echo "PASS $stage"
done
