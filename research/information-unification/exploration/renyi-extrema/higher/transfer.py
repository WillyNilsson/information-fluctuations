#!/usr/bin/env python3
"""Rational checks for the small-total-scale transfer in transfer.tex.

Python 3 standard library only. The logarithm enclosures and the quadratic
minimizations use exact fractions. The script is independent of working path.
"""
from fractions import Fraction as R
from functools import lru_cache


def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


def unit_log(x):
    """Enclose log x for 1 <= x <= 2 by 16 positive atanh terms."""
    check(1 <= x <= 2, "log range")
    w = (x - 1) / (x + 1)
    partial = sum(2 * w**i / i for i in range(1, 32, 2))
    tail = 2 * w**33 / (33 * (1 - w*w))
    return partial, partial + tail


LOG2 = unit_log(R(2))


@lru_cache(None)
def log_bounds(x):
    x = R(x)
    check(x >= 1, "argument below one")
    k = 0
    while x > 2:
        x /= 2
        k += 1
    lo, hi = unit_log(x)
    return lo + k*LOG2[0], hi + k*LOG2[1]


def scalar_checks():
    # A supported row with sum of ratios at most k <= 3 has slack.
    check(3 * log_bounds(3)[1] - 2 < R('1.3'), "simplex slack")
    # Second-coordinate range, cost ratio and integral in the remainder.
    r = R('3.1')
    lo, hi = log_bounds(r)
    phi = r*lo - r + 1
    check(phi > R(4, 3) and (r-1)**2 <= R('3.15')*phi, "positive y")
    check(3*(lo-1+1/r) > hi**2, "I(log 3.1)")
    # P'' >= 1/3 gives the global minimum estimate below.
    v = R(8, 5)
    p = 1 - R(67, 66)*v + v**2/6 + v**3/24 + v**4/120
    dp = -R(67, 66) + v/3 + v**2/8 + v**3/30
    check(p - 3*dp**2/2 > 0, "low gap constant")
    # All low ratios. Test both coefficient pairs at the universal endpoints.
    cap = R('.15')/4 + 3*R('.00425')
    check(cap == R('.05025'), "price sum")
    t = R(3, 4)
    for gamma, K, G in [(R(1, 6), R('.66'), R('3.15')), (R(2, 9), R(1), R(2))]:
        check(2*gamma*t > K*G/36, "monotonicity")
        check(gamma*t*t - K*G*t/36 >= cap + R(3, 16000), "all-low residual")
    # H > 4.9 and two monotone comparisons above 4.9.
    r = R('4.9')
    lo, hi = log_bounds(r)
    x = r-1
    check(r*hi-x < 4, "high ratio")
    check(lo > R('1.58') and hi < R('.41')*x, "log range")
    check((1+R('.4')*x)*lo > x and R('.4')*lo > R('.6'), "angle")
    check(lo-1 > 2*R('.41')**2, "B increasing")


def interval_check(j):
    """Check [j/20,(j+1)/20], using [25,infinity) at j=500."""
    h = R(j, 20)
    x = h-1
    if j == 500:
        s = R(0)
    else:
        right = h + R(1, 20)
        s = R(3, 4) / (right * (log_bounds(right)[1] - 1))
    b = (x-2) / log_bounds(h)[1] + 2/x
    check(s >= 0 and b > 0, ("lower bounds", j))
    n = (R('.15')*s + R('.00425'))*x - R(2, 9)/b
    w = R(2, 9)*(R('.75')+s)*(R(1, 3)+R(8, 3)*s)
    o = R('.046') - R('.15')*s
    check(n > 0 and w > 0, ("quadratic signs", j))
    z = max(R(0), 1 - n/(2*w))
    check(0 <= z <= 1, ("minimum location", j))
    margin = n*z + w*(1-z)**2 - o
    check(margin > R('.00075'), ("transfer margin", j))
    return margin


def main():
    scalar_checks()
    margins = [(interval_check(j), j) for j in range(98, 501)]
    margin, j = min(margins)
    check(margin > R('.000756943'), "reported lower bound")
    print("PASS: scalar comparisons and", len(margins), "closed ratio intervals.")
    print("Every high-row residual exceeds 0.00075. Smallest certified lower bound at j =", j)
    print("That bound, rounded down in units of 10^-9:", (margin * 10**9) // 1)


if __name__ == '__main__':
    main()
