"""Deterministic high-precision diagnostic of the proved saturation map.

This is a numerical cross-check, not a proof or a global optimization
certificate. The source of the theorem is FRONTIER_SATURATION.md.
Run with the package's pinned mpmath dependency.
"""
import json
import random
from collections import Counter

import mpmath as mp

mp.mp.dps = 70
RNG = random.Random(20261213)


def trace(matrix):
    return sum(matrix[i, i] for i in range(matrix.rows))


def quotient(b, t, a, c):
    r = mp.tanh(b)
    q = mp.sqrt(max(mp.mpf(0), b*b+a*a-2*b*a*c))
    n = t*t+a*a+2*t*r*a*c
    g = t+r*a*c+mp.exp(-t)*mp.cosh(q)/mp.cosh(b)-1
    assert g > 0
    return n/g


def matrix_quotient(b, t, a, c):
    h = mp.matrix([[b, 0], [0, -b]])-mp.log(2*mp.cosh(b))*mp.eye(2)
    omega = mp.expm(h)
    off = a*mp.sqrt(max(mp.mpf(0), 1-c*c))
    ell = mp.matrix([[t+a*c, off], [off, t-a*c]])
    return trace(omega*ell*ell)/(trace(omega*ell)+trace(mp.expm(h-ell))-1)


def saturate(b, delta, t, a, c):
    r = mp.tanh(b)
    q = mp.sqrt(max(mp.mpf(0), b*b+a*a-2*b*a*c))
    m = min(delta/2, delta-abs(t))
    candidates = []
    for v in [r*(b-q), min(r*(b+q), r*(m*m-q*q+b*b)/(2*b))]:
        av = mp.sqrt(max(mp.mpf(0), q*q-b*b+2*b*v/r))
        if abs(t)+av < mp.mpf('1e-50'):
            continue  # Sole excluded endpoint; the other endpoint suffices.
        cv = max(mp.mpf(-1), min(mp.mpf(1), v/(r*av))) if av else mp.mpf(1)
        value = quotient(b, t, av, cv)
        candidates.append((value, t, av, cv))
    _, tv, av, cv = max(candidates)
    if av < mp.mpf('1e-45') or abs(1-abs(cv)) < mp.mpf('1e-45'):
        return delta/2, delta/2, mp.mpf(1), 'commuting'
    if abs(av-delta/2) < mp.mpf('1e-45'):
        return tv, delta/2, cv, 'full_width'
    return delta/2, delta/2, cv if tv > 0 else -cv, 'semidefinite'


def main():
    counts = Counter()
    smallest_gain = mp.inf
    largest_matrix_error = mp.mpf(0)
    cases = []
    for _ in range(600):
        b = mp.mpf(RNG.randint(1, 1200))/100
        delta = mp.mpf(RNG.randint(1, 1600))/100
        a = delta*mp.mpf(RNG.randint(1, 999))/2000
        t = (delta-a)*mp.mpf(RNG.randint(-1000, 1000))/1000
        c = mp.mpf(RNG.randint(-1000, 1000))/1000
        cases.append((b, delta, t, a, c))
    # Exact puncture slices, scalar blocks, and definite endpoint faces.
    for b in map(mp.mpf, ['0.1', '1', '4', '12']):
        delta = mp.mpf('0.2')
        a = min(delta/4, b/2)
        cases.extend([(b, delta, 0, a, a/(2*b)),
                      (b, delta, delta/3, 0, 1),
                      (b, delta, -3*delta/4, delta/4, mp.mpf('0.3'))])
    for i, (b, delta, t, a, c) in enumerate(cases):
        tv, av, cv, kind = saturate(b, delta, t, a, c)
        before, after = quotient(b, t, a, c), quotient(b, tv, av, cv)
        gain = after-before
        assert gain >= -mp.mpf('1e-45'), (b, delta, t, a, c, gain)
        assert abs(av-delta/2) < mp.mpf('1e-45')
        assert abs(tv) <= delta/2+mp.mpf('1e-45')
        counts[kind] += 1
        smallest_gain = min(smallest_gain, gain)
        if i % 12 == 0:
            error = max(abs(before-matrix_quotient(b, t, a, c)),
                        abs(after-matrix_quotient(b, tv, av, cv)))
            largest_matrix_error = max(largest_matrix_error, error)
            assert error < mp.mpf('1e-45')
    print(json.dumps({
        'status': 'passed',
        'scope': 'numerical diagnostic only; not a global optimization certificate',
        'seed': 20261213, 'decimal_precision': mp.mp.dps,
        'cases': len(cases), 'endpoint_types': dict(sorted(counts.items())),
        'minimum_quotient_gain': mp.nstr(smallest_gain, 20),
        'maximum_direct_matrix_formula_error': mp.nstr(largest_matrix_error, 20)
    }, indent=2))


if __name__ == '__main__':
    main()
