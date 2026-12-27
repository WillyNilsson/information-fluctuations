"""Exact polynomial signs for the upper moment proof from order three to four."""
from fractions import Fraction as F
from math import comb

N = F(27, 40)


def polynomial(r, y):
    beta = 2 - r
    a = beta * (beta - 1) / 2
    b = a * r / 3
    c = b * (1 + r) / 4
    d = c * (2 + r) / 5
    return (2 - F(19, 15) * r + 2 * (1 - a) * y / N**2
            - 3 * (beta + b) * y**2 + 4 * (a - c) * y**3
            + 5 * N**2 * (b - d) * y**4)


def bernstein(samples):
    """From values at i/n to Bernstein coefficients of degree n."""
    n = len(samples) - 1
    powers = [F(0)] * (n + 1)
    # Newton forward interpolation with basis binomial(n*x,k).
    basis = [F(1)]
    for k in range(n + 1):
        for j, coefficient in enumerate(basis):
            powers[j] += samples[0] * coefficient
        samples = [v - u for u, v in zip(samples, samples[1:])]
        basis = [(n * left - k * right) / (k + 1)
                 for left, right in zip([F(0)] + basis, basis + [F(0)])]
    return [sum(F(comb(i, j), comb(n, j)) * powers[j] for j in range(i + 1))
            for i in range(n + 1)]


def check(r0, r1, y0, y1):
    rows = []
    for j in range(5):
        y = y0 + (y1 - y0) * F(j, 4)
        rows.append(bernstein([polynomial(r0 + (r1 - r0) * F(i, 5), y)
                               for i in range(6)]))
    coefficients = [bernstein(column) for column in zip(*rows)]
    minimum = min(map(min, coefficients))
    if minimum < 0:
        raise ArithmeticError("negative Bernstein coefficient")
    print(f"r=[{r0},{r1}], y=[{y0},{y1}] minimum {minimum}")


for r0, r1 in [(0, F(1, 2)), (F(1, 2), 1)]:
    check(r0, r1, 0, 1)
    check(r0, r1, 1, 1 / N)
print("PASS 120 rational Bernstein coefficients")
