#!/usr/bin/env python3
"""Run directed estimates and endpoint diagnostics. Add --inputs for upstream checks."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

directory = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--inputs", action="store_true", help="also check the cited scalar estimates")
args = parser.parse_args()
flags = shlex.split(subprocess.check_output(
    ["pkg-config", "--cflags", "--libs", "mpfr", "gmp"], text=True
))

def run(command):
    print("$", shlex.join(command), flush=True)
    subprocess.run(command, cwd=directory, check=True)

sources = ["root-shift", "fifty", "hundred", "check-low"]
if args.inputs:
    sources.extend("../../"+s for s in ["uniform/wide", "support-check", "uniform-low/middle",
                                       "uniform-high/ten-small", "uniform-high/ten-guard"])

with tempfile.TemporaryDirectory(dir=directory, prefix="verification-") as temp:
    for source in sources:
        target = str(Path(temp).relative_to(directory) / Path(source).name)
        run(["c++", "-O2", "-std=c++17", "-ffp-contract=off", "-fno-fast-math",
             source + ".cpp", *flags, "-o", target])
        run([target])
run([sys.executable, "-B", "endpoints.py"])
if args.inputs:
    for check in ["uniform-high/guard.py", "uniform-high/fifteen.py", "uniform-low/signed-low.py"]:
        run([sys.executable, "-B", "../../"+check])
