"""Independent matrix diagnostics for MAIN_RESULT.md; not a proof.

Only NumPy and Python standard library. Run with python3 check_physical.py.
No writes, network, clipping of eigenvalues, or fitting to the desired bounds.
"""

import json
import math
import numpy as np


def spectral_function(a, f):
    w, u = np.linalg.eigh(a)
    return (u * f(w)) @ u.conj().T


def logm(a):
    if np.linalg.eigvalsh(a)[0] <= 0:
        raise ValueError("nonpositive matrix")
    return spectral_function(a, np.log)


def exp_state(h):
    w, u = np.linalg.eigh(h)
    p = np.exp(w - w.max())
    p /= p.sum()
    return (u * p) @ u.conj().T


def kappa(x):
    if abs(x) < 1e-4:
        # Integral/Taylor denominator, not cancellation of x + exp(-x) - 1.
        den = sum((-1) ** j * x ** j / math.factorial(j + 2)
                  for j in range(15))
        return 1 / den
    return x * x / (x + math.expm1(-x))


def canonical_ratio(b):
    return 1.0 if b == 0 else 2 * math.tanh(b / 2) / b


def moment_coefficient(r, t):
    return t + (math.expm1(t * r) - t * r) * kappa(r) / (r * r)


def metrics(rho, sigma):
    n = len(rho)
    lp, lq = logm(rho), logm(sigma)
    ell = lp - lq
    d = float(np.trace(rho @ ell).real)
    u = ell - d * np.eye(n)
    v = float(np.trace(rho @ u @ u).real)
    p, e = np.linalg.eigh(rho)
    ue = e.conj().T @ u @ e
    w = 0.0
    for i in range(n):
        for j in range(n):
            if abs(math.log(p[i] / p[j])) < 1e-10:
                m = (p[i] + p[j]) / 2
            else:
                m = (p[i] - p[j]) / math.log(p[i] / p[j])
            w += m * abs(ue[i, j]) ** 2
    lv = np.linalg.eigvalsh(ell)
    b = math.log(p[-1] / p[0])
    delta, upper = float(lv[-1] - lv[0]), float(lv[-1])
    return dict(d=d, v=v, w=float(w), b=b, delta=delta, upper=upper)


def petz(rho, sigma, s):
    return float(np.trace(spectral_function(rho, lambda x: x ** s)
                         @ spectral_function(sigma, lambda x: x ** (1 - s))).real)


def entropy_binary(e):
    if e == 0 or e == 1:
        return 0.0
    return -e * math.log(e) - (1 - e) * math.log1p(-e)


def family(a, b):
    theta_sin = a / b
    theta_cos = math.sqrt(1 - theta_sin ** 2)
    r = math.tanh(b / 2)
    x = np.array([[0., 1.], [1., 0.]])
    z = np.diag([1., -1.])
    rho = (np.eye(2) + r * (theta_cos * z + theta_sin * x)) / 2
    sigma = (np.eye(2) + r * (theta_cos * z - theta_sin * x)) / 2
    return rho, sigma, r, theta_sin, theta_cos


def main():
    rng = np.random.default_rng(20261213)
    maximum_residual = 0.0
    cases = 0
    minimum_margins = {"canonical_classical": math.inf,
                       "canonical_comparison": math.inf,
                       "repaired": math.inf,
                       "modular_repaired": math.inf,
                       "petz_moment": math.inf}
    for n in range(2, 9):
        for _ in range(80):
            hs = []
            for _ in range(2):
                a = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
                hs.append((a + a.conj().T) * rng.uniform(.03, 1.5) / math.sqrt(n))
            rho, sigma = map(exp_state, hs)
            m = metrics(rho, sigma)
            c = canonical_ratio(m["b"])
            scalar_cap = kappa(m["upper"]) * m["d"] - m["d"] ** 2
            margins = {"canonical_classical": scalar_cap - m["w"],
                       "canonical_comparison": m["w"] - c * m["v"],
                       "repaired": scalar_cap / c - m["v"],
                       "modular_repaired": kappa(m["b"] + m["upper"]) * m["d"]
                       - m["d"] ** 2 - m["v"]}
            for t in [.1, .5, 1., 1.5, 2.]:
                actual = petz(rho, sigma, 1 + t)
                cap = 1 + moment_coefficient(m["b"] + m["upper"], t) * m["d"]
                margin = (cap - actual) / max(1., cap)
                minimum_margins["petz_moment"] = min(minimum_margins["petz_moment"], margin)
                assert margin >= -1e-8, ("moment", t, m, cap, actual)
            for key, margin in margins.items():
                minimum_margins[key] = min(minimum_margins[key], margin)
                assert margin >= -1e-8, (key, m, margin)
            cases += 1

    channel_cases = 0
    minimum_channel_margin = math.inf
    for n in [2, 3, 4, 8]:
        for _ in range(20):
            states = []
            for _ in range(3):
                a = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
                states.append(exp_state((a + a.conj().T) / math.sqrt(n)))
            p = rng.random(3)
            p /= p.sum()
            mean = sum(weight * state for weight, state in zip(p, states))
            m = [metrics(state, mean) for state in states]
            info = sum(weight * stat["d"] for weight, stat in zip(p, m))
            var = sum(weight * (stat["v"] + (stat["d"] - info) ** 2)
                      for weight, stat in zip(p, m))
            background = max(stat["b"] for stat in m)
            logs = list(map(logm, states))
            contrast = max(float(np.ptp(np.linalg.eigvalsh(x - y))) for x in logs for y in logs)
            cap1 = (kappa(contrast) * info - info ** 2) / canonical_ratio(background)
            cap2 = kappa(background + contrast) * info - info ** 2
            margin = min(cap1, cap2) - var
            minimum_channel_margin = min(minimum_channel_margin, margin)
            assert margin >= -1e-8
            for stat in m:
                assert stat["upper"] <= contrast + 1e-8
            channel_cases += 1

    # Reconstruct both matrices independently and compare scalar identities.
    # B <= 20 keeps the small positive eigenvalue safely above double precision.
    for a in [.05, .2, .5, 1., 2.]:
        for b in [max(a * 1.1, .2), max(a * 2, 2.), 5., 10., 20.]:
            if b <= a:
                continue
            rho, sigma, r, s, c = family(a, b)
            m = metrics(rho, sigma)
            d = r * a * a / b
            v = a * a - d * d
            w = a * a * ((1 - r * r) * s * s + 2 * r / b * c * c)
            for actual, expected in [(m["d"], d), (m["v"], v), (m["w"], w),
                                     (m["delta"], 2 * a)]:
                err = abs(actual - expected) / max(1., abs(expected))
                maximum_residual = max(maximum_residual, err)
                assert err < 2e-7, (a, b, actual, expected, err)
            for order in [.0, .1, .25, .5, .75, .9, 1.]:
                expected = 1 - s * s * (1 - math.cosh((2 * order - 1) * b / 2)
                                        / math.cosh(b / 2))
                actual = petz(rho, sigma, order)
                assert abs(actual - expected) < 2e-8, (a, b, order, actual, expected)
            mean = (rho + sigma) / 2
            cm = metrics(rho, mean)
            epsilon = 1 / (1 + math.exp(b))
            delta = epsilon + r * s * s / (2 * (1 + c))
            zeta = .5 * math.log((1 - delta) / delta)
            capacity = entropy_binary(delta) - entropy_binary(epsilon)
            dispersion = (1 - r * r) * (b / 2 - zeta * c) ** 2 + zeta ** 2 * s ** 2
            assert abs(cm["d"] - capacity) < 2e-8
            assert abs(cm["v"] - dispersion) < 2e-7

    table = []
    for b in [10., 30., 100., 300., 1000., 10000.]:
        a = 1.
        s = a / b
        c = math.sqrt(1 - s * s)
        epsilon = math.exp(-b) / (1 + math.exp(-b))
        r = 1 - 2 * epsilon
        delta = epsilon + r * s * s / (2 * (1 + c))
        zeta = .5 * math.log((1 - delta) / delta)
        d = r * a * a / b
        v = a * a - d * d
        capacity = entropy_binary(delta) - entropy_binary(epsilon)
        dispersion = 4 * epsilon * (1 - epsilon) * (b / 2 - zeta * c) ** 2 + zeta ** 2 * s ** 2
        q = 1 - s * s * (1 - 2 * math.exp(-b / 2) / (1 + math.exp(-b)))
        table.append({"B": b, "physical_width": 2 * a, "D_pair": d, "V_pair": v,
                      "pair_V_over_D": v / d, "chernoff_exponent": -math.log(q),
                      "capacity": capacity, "dispersion": dispersion,
                      "channel_V_over_C": dispersion / capacity,
                      "classical_V_over_C_upper": kappa(2 * a)})
    print(json.dumps({"random_matrix_pairs": cases,
                      "random_cq_ensembles": channel_cases,
                      "minimum_channel_inequality_margin": minimum_channel_margin,
                      "minimum_inequality_margins": minimum_margins,
                      "maximum_family_identity_relative_residual": maximum_residual,
                      "family_table": table}, indent=2))


if __name__ == "__main__":
    main()
