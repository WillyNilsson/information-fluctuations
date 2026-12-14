#!/usr/bin/env python3
"""Diagnostics for the third-moment proof; not a universal proof certificate."""

import json
import random

import mpmath as mp

mp.mp.dps = 90
RNG = random.Random(2026121402)


def trace(mat):
    return sum(mat[i, i] for i in range(mat.rows))


def comm(A, B):
    return A * B - B * A


def kappa(x):
    if not x:
        return mp.mpf(2)
    return x * x / (x + mp.expm1(-x))


def rnd():
    return mp.mpf(RNG.uniform(-1, 1))


def direct_checks():
    max_moment_error = mp.mpf(0)
    max_J_error = mp.mpf(0)
    min_jensen_slack = mp.inf
    min_implicit_slack = mp.inf
    min_quadratic_slack = mp.inf
    negative_third_moments = 0
    dimensions = [2, 3, 4, 6]
    count = 0
    for dim in dimensions:
        for sample in range(24):
            span = mp.mpf(10) ** mp.mpf(RNG.uniform(-1, 1.6))
            rawlog = [span * rnd() for _ in range(dim)]
            z = mp.fsum(mp.exp(x) for x in rawlog)
            logs = [x - mp.log(z) for x in rawlog]
            p = [mp.exp(x) for x in logs]
            H, rho = mp.diag(logs), mp.diag(p)
            A = mp.matrix(dim)
            for i in range(dim):
                A[i, i] = rnd()
                for j in range(i):
                    A[i, j] = A[j, i] = 0 if sample % 6 == 0 else rnd()
            eigA, _ = mp.eigsy(A)
            width = eigA[dim - 1] - eigA[0]
            scale = mp.mpf(10) ** mp.mpf(RNG.uniform(-3, .7)) / width
            A *= scale
            Kraw = H - A
            eigK, U = mp.eigsy(Kraw)
            logT = mp.log(mp.fsum(mp.exp(eigK[j]) for j in range(dim)))
            K = Kraw - logT * mp.eye(dim)
            L = H - K
            qlogs = [eigK[j] - logT for j in range(dim)]
            D = trace(rho * L)
            N = trace(rho * L * L)
            C3 = trace(rho * L * L * L)
            J = trace(rho * comm(L, comm(-H, L)))
            J_spectral = mp.fsum(
                (p[i] - p[k]) * (logs[i] - logs[k]) * L[i, k] ** 2
                for i in range(dim) for k in range(dim)
            )
            moments = [mp.mpf(0) for _ in range(4)]
            normalization = mp.mpf(0)
            for i in range(dim):
                for j in range(dim):
                    mass = p[i] * U[i, j] ** 2
                    x = logs[i] - qlogs[j]
                    normalization += mass * mp.exp(-x)
                    for power in range(4):
                        moments[power] += mass * x ** power
            M = mp.eigsy(L, eigvals_only=True)[dim - 1]
            assert D > 0 and N > 0 and M > 0
            assert J > -mp.mpf("1e-70")
            assert abs(normalization - 1) < mp.mpf("1e-70")
            targets = [mp.mpf(1), D, N, C3 + J / 2]
            for observed, target in zip(moments, targets):
                max_moment_error = max(max_moment_error,
                                       abs(observed - target) / (1 + abs(target)))
            max_J_error = max(max_J_error, abs(J - J_spectral) / (1 + abs(J)))
            m3 = moments[3]
            negative_third_moments += int(m3 < 0)
            jensen = D * kappa(m3 / N) - N
            implicit = D * kappa(M + J / (2 * N)) - N
            quadratic = (M + 2) * D * N + J * D / 2 - N * N
            assert jensen > -mp.mpf("1e-65")
            assert implicit > -mp.mpf("1e-65")
            assert quadratic > -mp.mpf("1e-65")
            min_jensen_slack = min(min_jensen_slack, jensen / N)
            min_implicit_slack = min(min_implicit_slack, implicit / N)
            min_quadratic_slack = min(min_quadratic_slack, quadratic / N ** 2)
            count += 1
    assert max_moment_error < mp.mpf("1e-65")
    assert max_J_error < mp.mpf("1e-65")
    return {
        "case_count": count,
        "dimensions": dimensions,
        "commuting_cases": count // 6,
        "negative_modular_third_moment_cases": negative_third_moments,
        "max_scaled_raw_moment_identity_error": mp.nstr(max_moment_error, 12),
        "max_scaled_double_commutator_identity_error": mp.nstr(max_J_error, 12),
        "minimum_relative_jensen_slack": mp.nstr(min_jensen_slack, 12),
        "minimum_relative_implicit_bound_slack": mp.nstr(min_implicit_slack, 12),
        "minimum_relative_quadratic_bound_slack": mp.nstr(min_quadratic_slack, 12),
    }


def witnesses():
    rows = []
    Delta = mp.mpf(2)
    for j in map(mp.mpf, [".1", "1", "4"]):
        target = mp.sqrt(j / 2)
        for B in map(mp.mpf, ["10", "20", "50", "100", "1000", "10000"]):
            tiny = 1 / (1 + mp.exp(B))
            r = 1 - 2 * tiny
            a2 = j / (2 * B)
            a = mp.sqrt(a2)
            D = r * a2 / B
            V = a2 - D * D
            J = 2 * B * r * a2 * (1 - a2 / (B * B))
            assert J < j and 2 * a < Delta
            # Source NS law is supported at 0,+B,-B.
            mass = a2 / (B * B)
            ns_m3 = mass * B ** 3 * r
            ordinary_m3 = a2 * D
            assert abs(ns_m3 - ordinary_m3 - J / 2) < mp.mpf("1e-70")
            # Three-level exact-contrast tag.
            ell, w = Delta - a, D * D
            logT = mp.log1p(w * mp.expm1(-ell))
            Dhat = (1 - w) * D + w * ell + logT
            Vhat = (1 - w) * V + w * (1 - w) * (ell - D) ** 2
            Jhat = (1 - w) * J
            assert abs(ell + a - Delta) < mp.mpf("1e-80")
            assert Jhat < j and Dhat > 0
            rows.append({
                "j": str(j), "B": str(B),
                "qubit_contrast": mp.nstr(2 * a, 16),
                "qubit_D": mp.nstr(D, 16),
                "qubit_V": mp.nstr(V, 16),
                "qubit_J_over_j": mp.nstr(J / j, 16),
                "qubit_ratio_over_sharp_coefficient": mp.nstr(V / mp.sqrt(D) / target, 18),
                "tagged_dimension": 3, "tagged_contrast": str(Delta),
                "tagged_D": mp.nstr(Dhat, 16),
                "tagged_J_over_j": mp.nstr(Jhat / j, 16),
                "tagged_ratio_over_sharp_coefficient": mp.nstr(Vhat / mp.sqrt(Dhat) / target, 18),
            })
    return rows


if __name__ == "__main__":
    print(json.dumps({
        "status": "passed",
        "scope": "finite high-precision diagnostics, not a universal proof certificate",
        "decimal_precision": mp.mp.dps,
        "seed": 2026121402,
        "direct_matrix_checks": direct_checks(),
        "asymptotic_witnesses": witnesses(),
    }, indent=2))
