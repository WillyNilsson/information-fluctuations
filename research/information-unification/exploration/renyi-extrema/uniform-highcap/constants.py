"""Exact endpoint checks for highcap.md. Run from Python 3."""
from fractions import Fraction as Q


def exp_pair(x):
    # Taylor polynomial through 40 with a geometric tail from degree 41.
    x = Q(x)
    if not 0 <= x <= 8:
        raise ValueError("outside exponential test range")
    term = total = Q(1)
    for n in range(1, 41):
        term *= x / n
        total += term
    return total, total + (term*x/41)/(1-x/42)


def check(test, name):
    if not test:
        raise ArithmeticError(name)
    print("PASS", name)


# The explicit interval and small multipliers.
check(exp_pair(8)[1] < 64*3*8*2, "capacity interval")
check(exp_pair(8)[0] > 8**3 * Q(9, 4)**2, "d l L^2 bound at L=8")
check(Q(1, 9) < Q("1.9")**2 / 32, "d l versus lambda squared")
check(1 / (1 - Q(9, 128*3)) < Q("1.05"), "exp(delta)-1")
check(Q("1.05") * Q(9, 8) < Q("1.2")
      and Q("1.2") / 16 < Q(1, 12)
      and Q("1.2") / 9 < Q("1.9") / 12, "prior bounds")

# Use ln 2 <= .70, ln 128 >= 4.8, ln 56 <= 4.1.
check(exp_pair(Q(".7"))[0] > 2 and exp_pair(Q("4.8"))[1] < 128
      and exp_pair(Q("4.1"))[0] > 56, "log enclosures")
check(Q(13, 12)*Q("1.7")-Q("4.8")/2 < -Q(1, 2),
      "far bracket at one half")
check(Q(13, 12)+4-Q("4.8")/2+Q(13, 12)*Q("4.1") < Q(15, 2),
      "far bracket at lambda/12, L=8")
check(Q(1, 2)-Q(1, 3)-Q(1, 128*12) > Q(1, 8),
      "far support margin")
check(Q(47, 48)-Q(13, 12)*(Q(4, 12)+Q(2, 128)) > Q(1, 2),
      "near quadratic margin")
check(Q(2, 12)/Q("1.9") < Q(1, 11)
      and Q(49, 47) < Q(11, 10), "near tilt and output mass")
check(Q(8**3) < (Q(".060")*4*Q("1.9")**2*exp_pair(Q(36, 11))[0])**2,
      "weighted remainder at L=8")
check(Q(6, 13)-Q(1, 11)-Q(3, 128)-Q(21, 160) > Q(1, 5),
      "final prior coefficient")

