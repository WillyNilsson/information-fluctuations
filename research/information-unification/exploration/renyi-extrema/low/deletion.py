"""Directed rational checks for deletion.md. Standard library only."""
from fractions import Fraction as F
from functools import lru_cache


def require(condition):
    if not condition:
        raise ArithmeticError("failed rational comparison")


@lru_cache(maxsize=None)
def unit_log(x):
    require(1 <= x <= 2)
    w = (x - 1) / (x + 1)
    # Sum through w^59. Bound the positive remainder geometrically.
    p = sum(2 * w**j / j for j in range(1, 60, 2))
    return p, p + 2 * w**61 / (61 * (1 - w*w))


def log_bounds(x):
    require(x > 0)
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x > 2:
        x /= 2
        k += 1
    a, b = unit_log(x)
    c, d = unit_log(F(2))
    return a + min(k*c, k*d), b + max(k*c, k*d)


def coeff(x):
    return F('.35') + F('.027') * x*x


def r(x):
    return 1 / (1 + x * coeff(x))


def q(x):
    return x * r(x)


@lru_cache(maxsize=None)
def endpoints(x):
    # Return P upper, Q lower, N upper and R lower at x and q(x).
    if x == 0:
        return F(1, 3), F(1, 6), F(1, 3), F(1, 6)
    y = q(x)
    require(0 < y < 1)
    p = (x*x - 2*((1+x)*log_bounds(1+x)[0]-x)) / x**3
    lo, hi = log_bounds(1-y)
    n = (2*((1-y)*lo+y) - y*y) / y**3
    top = (2*((1-y)*hi+y) - y*y) / y**3
    return p, (F(1, 3)-p)/x, top, (n-F(1, 3))/y


def margins(a, b):
    low, high = r(b), r(a)
    cmin = coeff(a) * (low + low*low)
    cmax = coeff(b) * (high + high*high)
    p, _, _, R = endpoints(a)
    _, Q, n, _ = endpoints(b)
    require(p > 0 and n > 0 and Q > 0 and R > 0)
    return ((cmin - p - high**3 * n)/2 - F('.007'),
            low**2 - p,
            low**3 * (Q + low*R) - (high*cmax + F('.18'))*p)


def check():
    end = F('1.73')
    require(2 * F('.027') * end**3 < 1 and q(end) < 1)
    count = 100
    step = end / count
    boxes = [margins(i*step, (i+1)*step) for i in range(count)]
    least = list(map(min, zip(*boxes)))
    require(least[0] > F('.002'))
    require(least[1] > F('.14'))
    require(least[2] > F('.002'))
    print("PASS on", count, "closed intervals")
    print("Floors in units of 10^(-10), cost, derivative, deletion")
    print(*(v * 10**10 // 1 for v in least))


if __name__ == "__main__":
    check()
