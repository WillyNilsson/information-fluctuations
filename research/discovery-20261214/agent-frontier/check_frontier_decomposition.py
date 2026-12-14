#!/usr/bin/env python3
"""High-precision diagnostics for the written frontier decomposition.

No numerical output is a proof of global optimality. The exact identities
and global asymptotic theorem are proved in FRONTIER_DECOMPOSITION.md.
Run with Python 3 and mpmath; prints JSON to standard output.
"""

import json
import random

import mpmath as mp

mp.mp.dps = 90
RNG = random.Random(2026121401)


def g(x):
    return x + mp.expm1(-x)


def quotient(b, a, t, u):
    eps = mp.exp(-2 * b)
    h = (a * a - u * u) / (2 * b)
    H = (1 - eps) * h
    d, e = t - u, t + u
    K = 2 * b / mp.tanh(b) + 2 * t
    den = H + g(d) + eps * g(e)
    num = K * H + d * d + eps * e * e
    return num / den, den / (1 + eps)


def check_identities():
    max_scalar_rel = mp.mpf(0)
    max_matrix_rel = mp.mpf(0)
    min_additive_gap = mp.inf
    cases = []
    for _ in range(240):
        b = mp.mpf(10) ** mp.mpf(RNG.uniform(-2.0, 1.4))
        a = mp.mpf(10) ** mp.mpf(RNG.uniform(-2.0, 1.0))
        t = a * mp.mpf(RNG.uniform(-1, 1))
        c = mp.mpf(RNG.uniform(-1, 1))
        cases.append((b, a, t, c))
    for b in map(mp.mpf, [".1", "1", "5", "20"]):
        for a in map(mp.mpf, [".1", "1", "5"]):
            for t_sign in [-1, 0, 1]:
                for c in map(mp.mpf, [-1, 0, 1]):
                    cases.append((b, a, t_sign * a, c))

    for index, (b, a, t, c) in enumerate(cases):
        r, eps = mp.tanh(b), mp.exp(-2 * b)
        q = mp.sqrt(b * b + a * a - 2 * b * a * c)
        h, d, e = q - b + a * c, t + b - q, t + q - b
        N = t * t + a * a + 2 * t * r * a * c
        G = t + r * a * c + mp.exp(-t) * mp.cosh(q) / mp.cosh(b) - 1
        decomp_G = ((1 - eps) * h + g(d) + eps * g(e)) / (1 + eps)
        decomp_N = (2 * ((1 + eps) * b + (1 - eps) * t) * h
                    + d * d + eps * e * e) / (1 + eps)
        assert G > 0 and h > -mp.mpf("1e-80")
        rel = max(abs(N - decomp_N) / N, abs(G - decomp_G) / G)
        max_scalar_rel = max(max_scalar_rel, rel)
        gap = 2 * b / r + 2 * a - N / G
        assert gap > 0
        min_additive_gap = min(min_additive_gap, gap)

        # A separate direct-matrix evaluation on a deterministic subset.
        if index % 4 == 0:
            p = (1 + r) / 2
            omega = mp.matrix([[p, 0], [0, 1 - p]])
            logomega = mp.matrix([[mp.log(p), 0], [0, mp.log(1 - p)]])
            s = mp.sqrt(1 - c * c)
            L = mp.matrix([[t + a * c, a * s], [a * s, t - a * c]])
            LL = L * L
            tau = mp.expm(logomega - L)
            matN = p * LL[0, 0] + (1 - p) * LL[1, 1]
            matG = p * L[0, 0] + (1 - p) * L[1, 1] + tau[0, 0] + tau[1, 1] - 1
            rel = max(abs(matN - decomp_N) / matN,
                      abs(matG - decomp_G) / matG)
            max_matrix_rel = max(max_matrix_rel, rel)

    assert max_scalar_rel < mp.mpf("1e-65")
    assert max_matrix_rel < mp.mpf("1e-65")
    return {
        "case_count": len(cases),
        "direct_matrix_cases": (len(cases) + 3) // 4,
        "max_scalar_relative_error": mp.nstr(max_scalar_rel, 12),
        "max_direct_matrix_relative_error": mp.nstr(max_matrix_rel, 12),
        "minimum_additive_upper_gap": mp.nstr(min_additive_gap, 12),
    }


def asymptotic_witnesses():
    rows = []
    for delta in map(mp.mpf, ["0.1", "0.5", "2", "8"]):
        a = delta / 2
        A = mp.sqrt(g(delta) / a)
        for B in map(mp.mpf, ["12", "20", "40", "80", "120"]):
            b, eta = B / 2, mp.exp(-B / 2)
            shift = b * A * eta
            t = u = a - shift
            assert 0 < t < a and b > a
            R, G = quotient(b, a, t, u)
            target_scale = 2 * B * A * eta
            gap_ratio = (B + delta - R) / target_scale

            # Normalize the second state exactly; its variance quotient is R-D.
            t_norm = u + mp.log1p(mp.exp(-2 * b - 2 * u)) - mp.log1p(mp.exp(-2 * b))
            R_norm, D_norm = quotient(b, a, t_norm, u)
            normalized_ratio = R_norm - D_norm
            normalized_gap_ratio = (B + delta - normalized_ratio) / target_scale
            rows.append({
                "B": str(B), "Delta": str(delta),
                "explicit_block_ratio": mp.nstr(R, 20),
                "normalized_qubit_ratio": mp.nstr(normalized_ratio, 20),
                "block_gap_over_predicted_leading_gap": mp.nstr(gap_ratio, 18),
                "qubit_gap_over_predicted_leading_gap": mp.nstr(normalized_gap_ratio, 18),
                "block_G": mp.nstr(G, 12),
                "normalized_D": mp.nstr(D_norm, 12),
            })
    return rows


if __name__ == "__main__":
    print(json.dumps({
        "status": "passed",
        "scope": "high-precision diagnostic only; not a numerical global certificate",
        "seed": 2026121401,
        "decimal_precision": mp.mp.dps,
        "identities": check_identities(),
        "asymptotic_witnesses": asymptotic_witnesses(),
    }, indent=2))
