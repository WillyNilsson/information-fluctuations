#!/bin/sh
# Offline supplementary checks, sequential by default. See replay-uniform.sh
# and replay-cone.sh for the underlying dimension and coefficient proofs.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
unset PYTHONOPTIMIZE
if [ "$#" -eq 0 ]; then
  set -- local arc stability lower cardinality cubic fourth transitions
fi
for stage in "$@"; do
  echo "BEGIN $stage"
  case "$stage" in
    local)
      sh uniform-local/replay.sh
      python3 -B uniform-local/crosscheck.py
      ;;
    arc)
      python3 -B uniform-highcap/constants.py
      python3 -B uniform-highcap/window.py
      python3 -B uniform-transition/constants.py
      python3 -B uniform-prior/budget.py
      python3 -B uniform-partner/constants.py
      ;;
    stability)
      python3 -B uniform-prior/prior_slope.py
      python3 -B uniform-prior/posterior.py
      ;;
    lower)
      sh uniform-moments/replay.sh
      ;;
    cardinality)
      python3 -B uniform-third/quartic.py
      sh uniform-order/replay.sh
      ;;
    cubic)
      sh uniform-cubic/replay.sh
      ;;
    fourth)
      sh uniform-fourth/replay.sh
      python3 -B uniform-fourth/edge.py
      ;;
    transitions)
      sh uniform-third/local4.sh
      ;;
    *)
      echo "unknown proof group $stage" >&2
      exit 2
      ;;
  esac
  echo "PASS $stage"
done
