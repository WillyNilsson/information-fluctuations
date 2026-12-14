#!/usr/bin/env python3
"""Reproducible checks for BATH_ASSISTED_LOCAL_FLUCTUATIONS.md.

The finite four-level certificate uses exact fractions, integer square roots,
and positive Taylor-series tail bounds. mpmath is used only for the separate
asymptotic illustrations; numpy is used only for independent matrix checks.
All outputs are written beside this script.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt
import json
from pathlib import Path

import mpmath as mp
import numpy as np


@dataclass(frozen=True)
class Interval:
    lo: Fraction
    hi: Fraction

    def __post_init__(self):
        assert self.lo <= self.hi

    @staticmethod
    def point(x):
        x = Fraction(x)
        return Interval(x, x)

    @staticmethod
    def cast(x):
        return x if isinstance(x, Interval) else Interval.point(x)

    def __add__(self, other):
        b = self.cast(other)
        return Interval(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-self.cast(other))

    def __rsub__(self, other):
        return self.cast(other) - self

    def __mul__(self, other):
        b = self.cast(other)
        vals = [self.lo * b.lo, self.lo * b.hi,
                self.hi * b.lo, self.hi * b.hi]
        return Interval(min(vals), max(vals))

    __rmul__ = __mul__

    def reciprocal(self):
        assert not self.lo <= 0 <= self.hi
        return Interval(1 / self.hi, 1 / self.lo)

    def __truediv__(self, other):
        return self * self.cast(other).reciprocal()

    def __rtruediv__(self, other):
        return self.cast(other) / self

    def square(self):
        if self.lo <= 0 <= self.hi:
            return Interval(Fraction(0), max(self.lo**2, self.hi**2))
        return Interval(min(self.lo**2, self.hi**2),
                        max(self.lo**2, self.hi**2))

    def sqrt(self, digits=45):
        assert self.lo >= 0
        scale = 10**digits

        def bracket(q):
            n = isqrt(q.numerator * scale**2 // q.denominator)
            lower = Fraction(n, scale)
            exact = n*n*q.denominator == q.numerator*scale**2
            upper = lower if exact else Fraction(n+1, scale)
            return lower, upper

        return Interval(bracket(self.lo)[0], bracket(self.hi)[1])

    def exp(self, terms=200):
        def bracket(x):
            if x < 0:
                v = bracket(-x)
                return Interval(1 / v.hi, 1 / v.lo)
            assert x < terms + 2
            term = Fraction(1)
            partial = term
            for k in range(1, terms + 1):
                term *= x / k
                partial += term
            first_omitted = term * x / (terms + 1)
            # Every subsequent ratio is <= x/(terms+2).
            tail_bound = first_omitted / (1 - x / (terms + 2))
            return Interval(partial, partial + tail_bound)

        return Interval(bracket(self.lo).lo, bracket(self.hi).hi)

    def decimal_bounds(self, digits=25):
        """Outward decimal rounding, still performed by exact integers."""
        scale = 10**digits
        lower = self.lo.numerator * scale // self.lo.denominator
        upper = -((-self.hi.numerator * scale) // self.hi.denominator)

        def fmt(n):
            sign = "-" if n < 0 else ""
            n = abs(n)
            return f"{sign}{n//scale}.{n%scale:0{digits}d}"

        return {"lower": fmt(lower), "upper": fmt(upper)}


def certify_four_level():
    h, g2, E = 7, Fraction(15, 4), 16
    r = Interval.point((E+h)**2 + 4*g2).sqrt()
    delta = 2*g2 / (r+E+h)
    lam = delta / r
    weights = [delta.exp(), (-E-h-delta).exp(),
               Interval.point(-h).exp(), Interval.point(-E).exp()]
    partition = sum(weights)
    p = [w/partition for w in weights]
    a = [lam, 1-lam, Interval.point(1), Interval.point(0)]
    diagonal = sum(p[i]*p[j]*(a[i]-a[j]).square()
                   for i in range(4) for j in range(i))
    ordinary_off = (p[0]+p[1])*g2/r.square()
    canonical_off = 2*(p[0]-p[1])*g2/(r.square()*r)
    ordinary = diagonal + ordinary_off
    canonical = diagonal + canonical_off
    ratio = ordinary/canonical
    exp8 = Interval.point(8).exp()
    isolated = 4*(exp8+1)/(exp8-1)
    assert ratio.lo > Fraction(5649, 1000)
    assert isolated.hi < Fraction(4003, 1000)
    assert ratio.lo > isolated.hi
    return {
        "method": "exact rational arithmetic; sqrt brackets from isqrt; "
                  "exp Taylor degree 200 with geometric positive-tail bound",
        "parameters": {"m": 1, "h": 7, "g_squared": "15/4", "E": 16,
                       "interaction_norm_exact": 4},
        "r": r.decimal_bounds(),
        "ordinary_variance": ordinary.decimal_bounds(),
        "canonical_variance": canonical.decimal_bounds(),
        "ratio": ratio.decimal_bounds(),
        "isolated_coefficient": isolated.decimal_bounds(),
        "gap": (ratio-isolated).decimal_bounds(),
        "strict_rational_checks": ["ratio > 5649/1000",
                                   "4*coth(4) < 4003/1000"],
    }


def formulas(m, h, g2, E):
    m, h, g2, E = map(mp.mpf, [m, h, g2, E])
    r = mp.sqrt((E+h)**2 + 4*g2)
    delta = 2*g2/(r+E+h)
    lam = delta/r
    weights = [m*mp.exp(delta), m*mp.exp(-E-h-delta),
               mp.exp(-h), m*m*mp.exp(-E)]
    p = [w/sum(weights) for w in weights]
    a = [lam, 1-lam, mp.mpf(1), mp.mpf(0)]
    diagonal = sum(p[i]*p[j]*(a[i]-a[j])**2
                   for i in range(4) for j in range(i))
    ordinary_off = (p[0]+p[1])*g2/r**2
    canonical_off = 2*(p[0]-p[1])*g2/r**3
    ordinary = diagonal + ordinary_off
    canonical = diagonal + canonical_off
    return {"V": ordinary, "W": canonical, "ratio": ordinary/canonical,
            "V_diag": diagonal, "V_off": ordinary_off,
            "W_off": canonical_off, "S": g2*(p[0]+p[1])}


def direct_matrix(m, h, g2, E):
    d = m+1
    p0 = np.zeros((d, d))
    p0[0, 0] = 1
    eye = np.eye(d)
    A = np.kron(p0, eye)
    H0 = E*np.kron(eye, eye-p0) + h*A
    T = np.zeros_like(H0)
    for j in range(1, d):
        i1, i2 = j, j*d  # |0,j>, |j,0> in lexicographic tensor basis
        T[i1, i2] = T[i2, i1] = 1
    interaction = h*(A-np.eye(d*d)/2) + np.sqrt(g2)*T
    H = H0 + np.sqrt(g2)*T
    energies, vectors = np.linalg.eigh(H)
    weights = np.exp(-(energies-energies.min()))
    p = weights/weights.sum()
    rotated = vectors.T @ A @ vectors
    centered = rotated - np.diag(np.full(d*d, p @ np.diag(rotated)))
    ordinary = np.sum(p[:, None]*centered**2)
    canonical = 0.0
    for i in range(d*d):
        for j in range(d*d):
            gap = energies[j]-energies[i]
            if abs(gap) < 1e-10:
                mean = (p[i]+p[j])/2
            else:
                mean = (p[i]-p[j])/gap
            canonical += mean*centered[i, j]**2
    commutator = np.diag(energies) @ rotated - rotated @ np.diag(energies)
    squared_commutator = np.sum(p[:, None]*commutator**2)
    return {"V": ordinary, "W": canonical, "ratio": ordinary/canonical,
            "S": squared_commutator,
            "interaction_norm": np.linalg.norm(interaction, ord=2)}


def dense_checks():
    results = []
    for m, h, g2, E in [(1, 7, 3.75, 16), (2, 0, 1, 8),
                         (3, 2, 2, 10), (7, 0.6, 0.4, 5),
                         (7, 0.6, 0.4, 0.1)]:
        exact = formulas(m, h, g2, E)
        direct = direct_matrix(m, h, g2, E)
        errors = {key: abs(direct[key]-float(exact[key]))
                  for key in ["V", "W", "ratio", "S"]}
        norm_error = abs(direct["interaction_norm"]-np.sqrt(h*h/4+g2))
        assert max(errors.values()) < 2e-11
        assert norm_error < 2e-12
        x = np.sqrt(h*h/4+g2)
        chi = (m+1)**2/(4*m)
        eta = (m+1)/(1+m*np.exp(-E))
        cubic_left = direct["ratio"]**3-direct["ratio"]
        commutator_ratio = direct["S"]/(4*direct["W"])
        resource_bound = x*x*np.exp(2*x)*min(chi, eta)
        assert cubic_left <= commutator_ratio + 2e-11
        assert commutator_ratio <= resource_bound + 2e-11
        results.append({"parameters": {"m": m, "h": h, "g2": g2, "E": E},
                        "absolute_errors": errors,
                        "interaction_norm_error": norm_error,
                        "cubic_bath_resource_check": {
                            "r_cubed_minus_r": cubic_left,
                            "S_over_4W": commutator_ratio,
                            "resource_bound": resource_bound,
                            "local_spectral_factor": chi,
                            "bath_spectral_factor": eta}})
    return results


def asymptotic_checks():
    dim_rows = []
    for m in [10**3, 10**6, 10**9, 10**12, 10**18]:
        E = mp.root(m, 3)
        values = formulas(m, 0, 1, E)
        dim_rows.append({"m": m, "E": mp.nstr(E, 16),
                         "ratio": mp.nstr(values["ratio"], 16),
                         "ratio_over_prediction": mp.nstr(values["ratio"]/(E/3), 16)})
    resource_rows = []
    for x in [4, 8, 12, 16, 24, 32]:
        h = mp.sqrt(4*x*x+1)-1
        g2 = h/2
        E = mp.root(g2*mp.exp(h), 3)
        values = formulas(1, h, g2, E)
        leading = mp.exp(-mp.mpf(1)/3)*mp.root(x, 3)*mp.exp(mp.mpf(2)*x/3)/3
        resource_rows.append({"x": x, "h": mp.nstr(h, 16),
                              "g_squared": mp.nstr(g2, 16),
                              "E": mp.nstr(E, 16),
                              "ratio": mp.nstr(values["ratio"], 16),
                              "ratio_over_E_div_3": mp.nstr(values["ratio"]/(E/3), 16),
                              "ratio_over_full_asymptotic": mp.nstr(values["ratio"]/leading, 16),
                              "isolated_coefficient": mp.nstr(x/mp.tanh(x), 16)})
    return {"fixed_resource_growing_dimension": dim_rows,
            "two_qubits_growing_resource": resource_rows}


def main():
    mp.mp.dps = 80
    certificate = certify_four_level()
    dense = dense_checks()
    asymptotics = asymptotic_checks()
    result = {"finite_certificate": certificate,
              "independent_dense_matrix_checks": dense,
              "asymptotic_illustrations": asymptotics}
    path = Path(__file__).with_name("locality_checks.json")
    path.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"finite_certificate": certificate,
                      "dense_checks_passed": len(dense),
                      "asymptotic_illustrations": asymptotics,
                      "output": str(path)}, indent=2))


if __name__ == "__main__":
    main()
