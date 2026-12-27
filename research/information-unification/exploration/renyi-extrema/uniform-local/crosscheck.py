"""Recompute the three inequalities from independent fixed-point witnesses."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root.parent / "uniform-check-lean"))
from witness import ONE, check, decay, proofbox

rows = (root / "quartic.log").read_text().splitlines()[1:-1]
check(len(rows) == 71, "missing dimensions")
for k, row in enumerate(rows, 1):
    d, q, r, gap = map(int, row.split())
    check(d == k + 2, "wrong dimension")
    check(q > 270000000 and r > 500000000 and gap > 160000000, "threshold")
    _, (H, s, price, v, w) = proofbox(k)
    u, ell = decay(v), decay(w)
    p = (1-ell) / (H+(k-1)*u-k*ell)
    M = k*p
    rho = 1-M
    fourth = rho - 3*M/(s-2)
    rare = 1/(2-s/H) - (k-1)*u/(s-2*u) - rho*ell/(p*(2-2*ell))
    for lower, value in [(q, fourth), (r, rare), (gap, rho/2-p)]:
        check(value.lo * 10**9 >= lower * ONE, ("lower bound", d))
print("PASS independent integer bounds for 71 quartic signs, rare Hessians, prior separations")
