"""Adversarial diagnostics only. Tests the *row* bound, without assuming
that a particular row extends to a channel. Groups equal entries exactly
by multiplicity so that very large dimensions can also be probed.
"""
from collections import Counter
from math import exp, fsum, log
from random import Random

rand = Random(95417)
counts = Counter()
worst = {}


def phi(x):
    return x * log(x) - x + 1 if x else 1.


def row(d, regime, q0, w0, first, second, contact=False):
    # Given the first two informative (q,W) entries, distribute remaining mass
    # uniformly. Recompute C from this row, independent of all price arguments.
    k = d - 2
    n = k + 1
    L = log(k)
    l = 1 / k
    b = phi(l)
    D = phi(k) - b
    u = 1 - q0
    q1, w1 = first
    q2, w2 = second
    q3 = (u - q1 - q2) / (n - 2)
    w3 = fsum((1., -w0, -w1, -w2)) / (n - 2)
    if w3 < 0 and abs(w3) * n < 2e-15:
        w3 = 0.
    if min(q1, q2, q3) <= 0 or min(w0, w1, w2, w3) < 0:
        return
    groups = [(1, q1, w1), (1, q2, w2), (n - 2, q3, w3)]
    C = fsum(t * w * log(w / q) for t, q, w in groups + [(1, q0, w0)] if w)
    if C <= u * b:
        return
    if not (0 <= log(d) - C <= 1 and max(q1, q2, q3) <= exp(-C) and d*q0>=7):
        return
    def d0(a):
        e = max(0., a - 1)
        return .32 * e * e / (1 + .475 * e)
    lo = 0.
    hi = D / (C - u * b)
    for _ in range(53):
        mid = (lo + hi) / 2
        value = mid * (C - u*b) - D + fsum(t*d0(q*mid) for t,q,w in groups)
        if value > 0: hi = mid
        else: lo = mid
    norm = (lo + hi) / 2
    m = q0 * norm
    assert norm*max(q1,q2,q3) <=3.5 and u*norm/k <=1.25 and m >=6.5
    V = w0 / q0
    B = (k - l) / L
    K = k + l - B
    terms = [m * ((V - 1) ** 2 - B * phi(V))]
    high = False
    for t, q, w in groups:
        a = norm * q
        r = w / q
        c = a * (phi(r) - b) + d0(a)
        high |= (r > 1 and c > .78 * D)
        e = a-1
        P = K - B*(.06*e**2 if e <=0 else .17*e**2/(1+.25*e))
        # Direct F, not a surrogate or a Taylor bound.
        g = r * r - 1 - (B * r * log(r) if r else 0)
        terms.append(t * (a * g - P * (r - 1)))
    residual = fsum(terms) / (k * k)
    name = regime + ('-contact' if contact else
                     '-high-v-large' if high and m * (V - 1) > .50 * k else
                     '-high' if high else '-low-V>1' if V > 1 else '-low-V<=1')
    counts[name] += 1
    worst[name] = max(worst.get(name, -float('inf')), residual)
    if contact:
        assert abs(residual) < 3e-13, (name, d, residual)
    else:
        assert residual <= 3e-13, (name, d, residual, q0, w0, groups)


for d in (425, 426, 499, 500, 1019, 10000, 10**8):
    k = d - 2
    n = k + 1
    for regime in ('band',):
        for _ in range(500):
            q0 = rand.uniform(7 / d, .94 / log(d))
            u = 1 - q0
            unit = u / n
            row(d, regime, q0, q0, (unit, k * unit), (unit, unit / k), True)
            # Distort likelihoods and masses close to both scalar contacts.
            amp = 10 ** rand.uniform(-3., -.02)
            q1 = unit * (1 + amp * rand.uniform(-1., 1.))
            q2 = unit * (1 + amp * rand.uniform(-1., 1.))
            w0 = q0 * (1 + amp * u * rand.uniform(-1., 1.))
            w2 = q2 / k * (1 + amp * rand.uniform(-1., 2.))
            w1 = 1 - w0 - w2 - (u - q1 - q2) / k * (1 + amp * rand.uniform(-1., 2.))
            row(d, regime, q0, w0, (q1, w1), (q2, w2))
            # Deliberately force common-coordinate and no-high branches.
            C = log(d) - rand.uniform(.03, .99999)
            w0 = rand.uniform(0., .82)
            w1 = 1 - w0
            q1 = w1 * exp((w0 * log(w0 / q0) - C) / w1)
            row(d, regime, q0, w0, (q1, w1), ((u - q1) / (n - 1), 0.))
            w1 = u / 2
            q1 = w1 * exp(-C / u)
            row(d, regime, q0, q0, (q1, w1), (q1, w1))

for name in sorted(counts):
    print(name, counts[name], 'max normalized LHS =', format(worst[name], '.6g'))
for name in ('band-low-V>1', 'band-low-V<=1', 'band-high', 'band-contact'):
    assert counts[name] > 0
print('sampled admissible rows', sum(counts.values()))
