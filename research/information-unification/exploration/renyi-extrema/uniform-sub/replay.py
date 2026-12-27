"""Replay the signed count with downward-rounded attainable slopes."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--mpfr", action="store_true")
parser.add_argument("cases", type=int, nargs="*")
args = parser.parse_args()
domain = list(range(220, 423))
targets = {}
for row in (here.parent / "uniform-small" / "all.log").read_text().splitlines():
    cols = row.split()
    if cols and cols[0].isdigit():
        i, lo, hi = map(int, cols[:3])
        if i in targets or not 1 <= hi - lo <= 2:
            raise ValueError(f"bad relaxation data at {i}")
        targets[i] = lo
if sorted(targets) != list(range(1, 424)):
    raise ValueError("the complete relaxation log is required")
data = {}
for row in (here / "settings.tsv").read_text().splitlines()[1:]:
    first, last, *coeff = map(int, row.split())
    if len(coeff) != 11 or first > last:
        raise ValueError(row)
    for k in range(first, last+1):
        if k in data:
            raise ValueError(f"repeated integer {k}")
        data[k] = " ".join(map(str, [k, last, *coeff, targets[k]])) + "\n"
if sorted(data) != domain:
    raise ValueError("wrong coverage")
keys = sorted(set(args.cases or domain))
source = "".join(data[k] for k in keys)
with tempfile.TemporaryDirectory() as tmp:
    binfile = str(Path(tmp) / "check")
    deps = subprocess.check_output(
        ["pkg-config", "--cflags", "--libs", "mpfr", "gmp"], text=True)
    subprocess.run(["c++", "-std=c++17", "-Wall", "-Wextra", "-pedantic", "-O2",
                    "-ffp-contract=off", "-fno-fast-math",
                    *(["-DFULL_MPFR"] if args.mpfr else []),
                    str(here / "sub.cpp"), *shlex.split(deps), "-o", binfile],
                   check=True)
    subprocess.run([binfile], input=source, text=True, check=True)
print(f"Verified {len(keys)} integers, first {keys[0]}, last {keys[-1]}.")
