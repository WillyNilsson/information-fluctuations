#!/usr/bin/env python3
"""Independent finite-matrix checks of FINITE_SAMPLE.md.

Run without arguments for a read-only check and a JSON report. --output writes
the same report to a requested path. Floating-point checks are diagnostics,
not proof certificates. All information quantities use natural logarithms.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

import numpy as np


def spectral_function(a: np.ndarray, function) -> np.ndarray:
    values, vectors = np.linalg.eigh(a)
    assert values.min() > 0, "A matrix logarithm requires positive eigenvalues"
    return (vectors * function(values)) @ vectors.conj().T


def state_pair(a: float, b: float):
    assert 0 < a < b
    s = a / b
    c = math.sqrt(1 - s * s)
    eps = 1 / (1 + math.exp(b))
    r = 1 - 2 * eps
    plus = np.array([[1 + r * c, r * s], [r * s, 1 - r * c]]) / 2
    minus = np.array([[1 + r * c, -r * s], [-r * s, 1 - r * c]]) / 2
    return plus, minus


def tensor_power(a: np.ndarray, n: int) -> np.ndarray:
    result = np.ones((1, 1))
    for _ in range(n):
        result = np.kron(result, a)
    return result


def helstrom(rho: np.ndarray, sigma: np.ndarray) -> float:
    return float(0.5 - np.abs(np.linalg.eigvalsh(rho - sigma)).sum() / 4)


def pure_error(a: float, b: float, n: int) -> float:
    overlap = math.exp(n * math.log1p(-(a / b) ** 2))
    # This equivalent expression retains precision when the error is tiny.
    return overlap / (2 * (1 + math.sqrt(1 - overlap)))


def moments_direct(rho: np.ndarray, sigma: np.ndarray, k: int) -> float:
    """Use independently diagonalized states and eigenvector overlaps."""
    wr, ur = np.linalg.eigh(rho)
    ws, us = np.linalg.eigh(sigma)
    assert min(wr.min(), ws.min()) > 0
    overlap = np.abs(ur.conj().T @ us) ** 2
    values = np.log(wr)[:, None] - np.log(ws)[None, :]
    return float((wr[:, None] * overlap * values**k).sum())


def run() -> dict:
    identities = 0
    tensor_checks = 0
    largest_identity_error = 0.0
    largest_tensor_bound_violation = 0.0
    finite_examples = []

    for a in (0.25, 0.75, 1.0, 2.0):
        for b in (max(2.5, 1.5 * a), 4.0, 7.0, 11.0):
            rho, sigma = state_pair(a, b)
            contrast = spectral_function(rho, np.log) - spectral_function(sigma, np.log)
            target_contrast = np.array([[0.0, a], [a, 0.0]])
            relative_error = float(np.linalg.norm(contrast - target_contrast) / (1 + a))
            largest_identity_error = max(largest_identity_error, relative_error)
            assert relative_error < 2e-10
            d = float(np.trace(rho @ contrast))
            v = float(np.trace(rho @ contrast @ contrast) - d * d)
            expected_d = a * a / b * math.tanh(b / 2)
            expected_v = a * a - expected_d * expected_d
            for got, expected in ((d, expected_d), (v, expected_v)):
                err = abs(got - expected) / (1 + abs(expected))
                largest_identity_error = max(largest_identity_error, err)
                assert err < 2e-10
                identities += 1
            for k in range(1, 7):
                expected = a * a * b ** (k - 2)
                if k % 2:
                    expected *= math.tanh(b / 2)
                got = moments_direct(rho, sigma, k)
                err = abs(got - expected) / (1 + abs(expected))
                largest_identity_error = max(largest_identity_error, err)
                assert err < 3e-10
                identities += 1
            eps = 1 / (1 + math.exp(b))
            for n in (1, 2, 3, 5, 7):
                actual = helstrom(tensor_power(rho, n), tensor_power(sigma, n))
                pure = pure_error(a, b, n)
                allowance = -math.expm1(n * math.log1p(-eps))
                violation = max(pure - actual, actual - pure - allowance, 0.0)
                largest_tensor_bound_violation = max(largest_tensor_bound_violation, violation)
                assert violation < 3e-13
                tensor_checks += 1
                if a == 1 and n in (1, 7):
                    finite_examples.append({
                        "a": a, "B": b, "n": n, "helstrom_error": actual,
                        "pure_error": pure, "allowed_difference": allowance,
                    })

    scaling_examples = []
    for b in (8, 16, 32, 64, 128):
        a = 1.0
        n = b * b
        eps = 1 / (1 + math.exp(b))
        d = a * a / b * math.tanh(b / 2)
        v = a * a - d * d
        pe = pure_error(a, b, n)
        allowance = -math.expm1(n * math.log1p(-eps))
        scaling_examples.append({
            "B": b, "n": n, "contrast_width": 2 * a,
            "relative_entropy": d, "relative_entropy_variance": v,
            "n_times_relative_entropy": n * d,
            "error_lower": pe, "error_upper": min(0.5, pe + allowance),
            "mixing_error_allowance": allowance,
        })

    return {
        "status": "all checks passed",
        "scope": "floating-point diagnostics, not formal proofs",
        "matrix_moment_identity_checks": identities,
        "tensor_helstrom_checks": tensor_checks,
        "maximum_identity_relative_error": largest_identity_error,
        "maximum_tensor_bound_violation": largest_tensor_bound_violation,
        "critical_limit_a_1_tau_1": (1 - math.sqrt(1 - math.exp(-1))) / 2,
        "finite_examples": finite_examples,
        "critical_scaling_examples": scaling_examples,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = json.dumps(run(), indent=2, allow_nan=False) + "\n"
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(report)
    print(report, end="")
