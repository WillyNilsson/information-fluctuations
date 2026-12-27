"""An exact rational check of the local power-series certificate.
No external packages are used. Polynomial keys are (power of X, power of y).
The power of m follows from homogeneity with X of weight two.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb

t = Q(5, 3)


@lru_cache(None)
def binq(x, k):
    return Q(1) if not k else binq(x, k - 1) * (x + 1 - k) / k


def ck(j):
    return Q(1, 2 * j * (2 * j - 1))


def fk(j):
    return binq(t + 1, 2 * j) / t / (1 + t)


def hk(j):
    return binq(t + 1, 2 * j + 1) / (t + 1) + 2 * t / ((2 * j + 1) * 2 * j)


def add(d, key, z):
    d[key] = d.get(key, Q(0)) + z
    if d[key] == 0:
        del d[key]


def coeff(n):  # keys X power i, y power l, m implicit
    d = {}
    for j in range(1, n + 1):
        i = n - j
        B = Q(1, 2 * i + 1)
        A = binq(t, 2 * i + 1) / t
        add(d, (n, 0), B * fk(j) - A * ck(j))
        add(d, (n - 1, 1), (B - A if j == 1 else B * hk(j - 1)))
        for l in range(2, 2 * j + 1):
            c = Q((-1) ** l, l * (l - 1))
            f = binq(t + 1, l) / t / (1 + t)
            E = (A * c - B * f) * comb(2 * j - 2, l - 2) + 2 * B * t * c * comb(
                2 * j - 2, l - 1
            )
            add(d, (i, l), E)
    return d


def ABC(n):  # A M^2 + B M m y + C m² y² where M=X-y(y-km)
    k = 6
    p = coeff(n)
    a, b, c = {}, {}, {}
    for (i, l), v in p.items():
        for j in range(i + 1):
            f = comb(i, j) * (-k) ** (i - j)
            add(c, (0, l + i + j), v * f)
        for j in range(i):
            f = i * comb(i - 1, j) * (-k) ** (i - 1 - j)
            add(b, (0, l + i - 1 + j), v * f)
        for u in range(i - 1):
            h = i - u - 2
            for j in range(h + 1):
                f = (h + 1) * comb(h, j) * (-k) ** (h - j)
                add(a, (u, l + h + j), v * f)
    assert all(2 <= l <= 2 * n - 2 for _, l in c)
    assert all(1 <= l <= 2 * n - 3 for _, l in b)
    c = {(i, l - 2): v for (i, l), v in c.items()}
    b = {(i, l - 1): v for (i, l), v in b.items()}
    return a, b, c


def cone_interval(poly, n, face, i):
    """Bound the form on face m=1 or |y|=1 after normalizing max(m, |y|)."""
    lo = hi = Q(0)
    for (j, p), v in poly.items():
        assert j == 0
        if face % 2:
            v *= (-1) ** p
        w = p if face < 2 else 2 * n - 4 - p
        assert w >= 0
        a, b = v * Q(i, 64) ** w, v * Q(i + 1, 64) ** w
        lo += min(a, b)
        hi += max(a, b)
    return lo, hi


def run():
    assert ABC(2) == ({(0, 0): Q(5, 54)}, {}, {})
    r = Q(4, 15)
    A = Q(5, 54) - r * r * Q(9, 1000)
    data = {}
    for n in range(3, 28):
        a, b, c = ABC(n)
        assert all(2 * i + j <= 2 * n - 4 for i, j in a)
        A += r ** (2 * n - 4) * sum(
            -abs(v) if j % 2 else min(v, 0) for (_, j), v in a.items()
        )
        data[n] = b, c
    assert A > Q(6, 100)
    print("A bound in millionths", A * 10**6 // 1)
    for face in range(4):
        margin = Q(10)
        for i in range(64):
            L, U, C = -Q(3, 1000), Q(3, 1000), -Q(5, 10000)
            for n, (b, c) in data.items():
                lo, hi = cone_interval(b, n, face, i)
                v, _ = cone_interval(c, n, face, i)
                if n > 3:
                    lo, hi, v = min(lo, 0), max(hi, 0), min(v, 0)
                scale = r ** (2 * n - 6)
                L += scale * lo
                U += scale * hi
                C += scale * v
            det = 4 * Q(6, 100) * C - r * r * max(abs(L), abs(U)) ** 2
            assert det > Q(9, 1000)
            margin = min(margin, det)
        print("Face", face, "lower margin in millionths", margin * 10**6 // 1)
    print("PASS local certificate")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    run()
