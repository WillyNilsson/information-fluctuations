"""Numerical diagnostics, not proofs, for RENYI_RESOURCE_ENVELOPE.md.

Run with Python 3, numpy, scipy, and mpmath. The analytic proofs in the note
do not depend on these numerical routines. Fixed seed; no network or writes
except an optional JSON output specified on the command line.
"""

import json
import math
import sys
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.optimize import brentq
from scipy.special import xlogy


def phi(r):
    return xlogy(r, r) - r + 1


def scalar_g(r, t):
    r = mp.mpf(r)
    t = mp.mpf(t)
    if r == 0:
        return t
    if r == 1:
        return t * (1 + t)
    return (r ** (1 + t) - (1 + t) * r + t) / (r * mp.log(r) - r + 1)


def classical_data(W, p):
    q = p @ W
    r = W / q
    rows = np.sum(xlogy(W, r), axis=1)
    C = float(p @ rows)
    nu = p[:, None] * q[None, :] * phi(r) / C
    return q, r, rows, C, nu


def symmetric(m, C):
    def entropy_deficit(a):
        row = np.full(m, (1 - a) / m)
        row[0] += a
        return float(np.sum(xlogy(row, m * row)))

    a = brentq(lambda a: entropy_deficit(a) - C, 0, 1, xtol=1e-14)
    return (1 - a) / m * np.ones((m, m)) + a * np.eye(m)


def rare_row_channel(m, C, epsilon):
    # Solve for u=-log eta. This keeps the exponentially small prior stable.
    def residual(u):
        eta = math.exp(-u)
        return (1 - epsilon) * (math.log1p(-epsilon) - math.log1p(-eta * epsilon)) + epsilon * u - C

    u = brentq(residual, 0, (C + 1) / epsilon)
    eta = math.exp(-u)
    c0 = C + math.log1p(-eta * epsilon)
    base = symmetric(m, c0)
    W = np.zeros((m + 1, m + 1))
    W[:m, :m] = base
    W[m, :m] = (1 - epsilon) / m
    W[m, m] = epsilon
    p = np.full(m + 1, (1 - eta) / m)
    p[m] = eta
    return W, p, u


def pure_fourier(d, C):
    def info(p):
        return -xlogy(p, p) - xlogy(1 - p, 1 - p) + p * math.log(d - 1)

    p = brentq(lambda p: info(p) - C, 1e-15, 1 - 1 / d, xtol=1e-14)
    q = np.full(d, p / (d - 1))
    q[0] = 1 - p
    phases = np.exp(2j * np.pi * np.outer(np.arange(d), np.arange(d)) / d)
    vectors = phases * np.sqrt(q)[None, :]
    rho = np.einsum('xi,xj->xij', vectors, vectors.conj())
    return p, q, rho


def main():
    mp.mp.dps = 60
    rng = np.random.default_rng(20261213)
    scalar_checks = 0
    max_second_derivative = -float('inf')
    for t in (mp.mpf('.1'), mp.mpf('.25'), mp.mpf('.5'), mp.mpf('.75'), mp.mpf(1)):
        for r in np.logspace(-7, 7, 71):
            if abs(r - 1) < 1e-10:
                continue
            dd = mp.diff(lambda z: scalar_g(z, t), mp.mpf(float(r)), 2)
            assert dd < 0, (t, r, dd)
            max_second_derivative = max(max_second_derivative, float(dd))
            scalar_checks += 1

    # Exact balanced examples: cyclic row permutations give a uniform optimum.
    balanced_checks = 0
    max_classical_ratio = 0.0
    max_tilted_ratio = 0.0
    for d in (2, 3, 5, 9, 17):
        for _ in range(12):
            row = rng.dirichlet(np.full(d, .4))
            W = np.array([np.roll(row, j) for j in range(d)])
            p = np.full(d, 1 / d)
            q, r, rows, C, nu = classical_data(W, p)
            assert np.max(np.abs(rows - C)) < 1e-12
            assert abs(float(nu.sum()) - 1) < 1e-10
            tilted = float(np.sum(nu * r))
            assert tilted <= d + 1e-10
            max_tilted_ratio = max(max_tilted_ratio, tilted / d)
            for t in (.1, .25, .5, .75, 1):
                M = float(np.sum(p[:, None] * W * r ** t))
                upper = 1 + C * float(scalar_g(d, t))
                assert M <= upper + 1e-10
                identity = 1 + C * sum(float(nu[i, j]) * float(scalar_g(r[i, j], t))
                                       for i in range(d) for j in range(d))
                assert abs(M - identity) < 2e-10
                max_classical_ratio = max(max_classical_ratio, M / upper)
                balanced_checks += 1

    matrix_checks = []
    for d in (3, 5, 9, 17):
        C = .5
        small_p, q, rho = pure_fourier(d, C)
        sigma = rho.mean(axis=0)
        assert np.max(np.abs(sigma - np.diag(q))) < 1e-14
        rowD = np.array([-np.trace(r @ np.diag(np.log(q))).real for r in rho])
        assert np.max(np.abs(rowD - C)) < 1e-12
        for t in (.25, .5, 1):
            direct = float(np.mean([np.trace(r @ np.diag(q ** (-t))).real for r in rho]))
            law = float(np.sum(q ** (1 - t)))
            assert abs(direct - law) < 1e-10
            matrix_checks.append({'dimension': d, 'order_shift': t, 'M': direct})

    rare_examples = []
    for epsilon in (.1, .05, .02, .01):
        C = .5
        W, p, u = rare_row_channel(2, C, epsilon)
        q, r, rows, actualC, nu = classical_data(W, p)
        assert np.max(np.abs(rows - C)) < 1e-11
        assert abs(actualC - C) < 1e-11
        tilted = float(np.sum(nu * r))
        assert tilted <= 3 + 1e-9
        M1 = float(np.sum(p[:, None] * W * r))
        M15 = float(np.sum(p[:, None] * W * r ** 1.5))
        assert M1 <= 1 + C * float(scalar_g(3, 1)) + 1e-10
        rare_examples.append({'epsilon': epsilon, 'negative_log_rare_prior': u,
                              'M_1': M1, 'M_1_5': M15,
                              'capacity_row_residual': float(np.max(np.abs(rows - C)))})

    asymptotic = []
    C = mp.mpf('.5')
    for L in (10, 30, 100, 300, 1000):
        d = mp.exp(L)
        # Integral dimensions can be rounded here without affecting the printed digits.
        n = d - 1
        def entropy(p):
            return -p * mp.log(p) - (1 - p) * mp.log(1 - p) + p * mp.log(n)
        lo, hi = mp.mpf(0), C / mp.log(n)
        for _ in range(240):
            mid = (lo + hi) / 2
            if entropy(mid) < C:
                lo = mid
            else:
                hi = mid
        p = (lo + hi) / 2
        for t in (mp.mpf('.5'), mp.mpf(1)):
            classical = 1 + C * (n ** t - 1) / mp.log(n)
            classical_scale = C * d ** t / L
            quantum = (1 - p) ** (1 - t) + n ** t * p ** (1 - t)
            quantum_scale = C ** (1 - t) * d ** t / mp.mpf(L) ** (1 - t)
            asymptotic.append({'log_dimension': L, 'order_shift': float(t),
                               'classical_over_scale': float(classical / classical_scale),
                               'quantum_over_scale': float(quantum / quantum_scale)})

    small_capacity = []
    for d in (2, 5):
        for L in (10, 30, 100, 300):
            c = mp.exp(-L)
            lo, hi = mp.mpf(0), c
            for _ in range(240):
                mid = (lo + hi) / 2
                entropy = -mid * mp.log(mid) - (1 - mid) * mp.log1p(-mid) + mid * mp.log(d - 1)
                if entropy < c:
                    lo = mid
                else:
                    hi = mid
            p = (lo + hi) / 2
            t = mp.mpf('.5')
            excess = mp.expm1((1 - t) * mp.log1p(-p)) + (d - 1) ** t * p ** (1 - t)
            target = (d - 1) ** t * (c / L) ** (1 - t)
            small_capacity.append({'dimension': d, 'negative_log_capacity': L,
                                   'order_shift': float(t),
                                   'quantum_excess_over_scale': float(excess / target)})

    result = {'status': 'numerical checks passed; these are not proofs',
              'scalar_concavity_checks': scalar_checks,
              'largest_sampled_scalar_second_derivative': max_second_derivative,
              'balanced_channel_moment_checks': balanced_checks,
              'largest_sampled_classical_M_over_bound': max_classical_ratio,
              'largest_sampled_tilted_moment_over_dimension': max_tilted_ratio,
              'direct_quantum_matrix_checks': matrix_checks,
              'fixed_three_symbol_unbounded_family': rare_examples,
              'asymptotic_checks': asymptotic,
              'fixed_dimension_small_capacity_checks': small_capacity}
    output = json.dumps(result, indent=2)
    print(output)
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(output + '\n')


if __name__ == '__main__':
    main()
