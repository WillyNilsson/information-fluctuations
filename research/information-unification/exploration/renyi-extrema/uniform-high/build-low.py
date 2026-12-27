"""Produce proof proposals by interpolation. The C++ replay checks every number."""
from bisect import bisect_left
from math import log
from pathlib import Path

here = Path(__file__).resolve().parent
scale = 10**9
targets = {}
for line in (here.parent / 'uniform-small' / 'all.log').read_text().splitlines():
    v = line.split()
    if v and v[0].isdigit():
        targets[int(v[0])] = int(v[1])
nodes = {}
with (here / 'low-nodes.txt').open() as f:
    for line in f:
        k, q, n, slope = map(int, line.split())
        knots = [tuple(map(int, next(f).split())) for _ in range(n)]
        nodes[k] = (q, slope, knots)


def transfer(t, k0, k1):
    if t <= 2:
        return t
    if t < k0:
        return 2 + (t - 2) * (k1 - 2) / (k0 - 2)
    return t * k1 / k0


def lookup(t, knots):
    j = bisect_left(knots, (t * scale,))
    if j == 0:
        return knots[0][1:]
    if j == len(knots):
        return knots[-1][1:]
    lo, hi = knots[j - 1], knots[j]
    h = (t * scale - lo[0]) / (hi[0] - lo[0])
    return tuple((1 - h) * lo[i] + h * hi[i] for i in (1, 2))


def profile(k):
    if k in nodes:
        return nodes[k]
    q = targets[k]
    K = q / scale
    left = max(i for i in nodes if i < k)
    right = min(i for i in nodes if i > k)
    a, _, lower = nodes[left]
    b, _, upper = nodes[right]
    h = (q - a) / (b - a)
    M = 32 * K
    c = K / (k + 1)
    v = log(M)
    for _ in range(20):
        v = log(M * v) - 1
    slope = c * v - 1.205
    grid = {2 * scale, q, 32 * q}
    for ref, knots in ((a, lower), (b, upper)):
        for t, _, _ in knots:
            if 0 < t < 31 * ref:
                s = transfer(t / scale, ref / scale, K)
                grid.add(1000 * round(10**6 * s))
    rows = []
    for t in sorted(grid):
        p0, b0 = lookup(transfer(t / scale, K, a / scale), lower)
        p1, b1 = lookup(transfer(t / scale, K, b / scale), upper)
        p = (1-h)*p0+h*p1
        if 20<k<35:
            p-=.06*scale*4*h*(1-h)*min(3.,max(0.,t/q-2))
        p=min(slope*M*scale,p)
        rows.append((t, round(p), round((1 - h) * b0 + h * b1)))
    return q, round(slope * scale), rows


for k in range(7,70):
    q, slope, rows = profile(k)
    print(k, q, len(rows), slope)
    for row in rows:
        print(*row)
