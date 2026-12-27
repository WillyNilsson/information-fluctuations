"""Verify the elementary constants of budget.md by rational arithmetic."""
from fractions import Fraction as Q
from math import factorial


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)
    print("PASS", label)


def exp_bounds(x):
    x = Q(x)
    if not 0 <= x <= 8:
        raise ValueError("outside test range")
    total = term = Q(1)
    for j in range(1, 41):
        term *= x/j
        total += term
    return total, total + (term*x/41)/(1-x/42)


def above(x):
    return exp_bounds(x)[1]


def below(x):
    return exp_bounds(x)[0]


lo, hi = Q("4.29"), Q("4.2905")
S = hi*(Q(2,74) + Q(1,72))
delta = Q(1,73)-Q(1,2*73**2)+2*lo/74
a = Q(".23")
check(above(lo) < 73 < below(hi) and 74 < below("4.31"), "logarithms of 73 and 74")
check(2*Q("4.31")/73 < Q(".12") and (Q(72,73))**2*2 > Q(74,73),
      "parameter monotonicity")
check(Q(72,73)/lo < a and S < Q(".17555"), "maximum lambda and S")
check(delta > Q(".1295") and Q(1,73)+2*hi/74 < Q(".13"), "endpoint delta")
check(above(".13") < Q("1.14") and (74/Q("1.14")-1)/Q(".36") > 177 and
      below("5.2") > 177 and Q("5.2")/176 < Q(".03"), "conditional Jensen remainder")
check(a*(1+S+Q(3,8)) < Q(".36") and above("1.8") < Q(150,23),
      "trial error and derivative")
check(2*lo > 8 and below(Q(".6")*8-Q("1.10")) > 32
      and 3*(1-Q(74,73*8)) > Q("2.5")
      and 4*(Q(72,73)-Q(".12")) > 3, "increasing for every positive l")
check(Q(".8")*72 > hi*(hi+Q(".8")) and Q(".8")*73 > 2*hi+Q(".8") and
      Q(".8")*72 > hi, "decreasing in d at the upper endpoint")


def tangent(kappa, c, q, u, b, r):
    check(u >= kappa+S and r < delta-q and below(b+1-c) > 74/q, f"tangent q={q}")
    a1, a0 = 1-a*(1+u), r-a*b*(1+u)
    b2, b1, b0 = 2*a, -2+a*(1+2*u+2*b), -2*r+a*b*(1+2*u)
    check(a0+b0+r-a*b*u == 0 and
          a1+2*a0+b1+b0+1-a*(b+u) == 0, "vanishing constant and linear terms")
    check(min(a1, 7*a1+2*a0, b2, b1, b0) > 0, "all coefficients from degree seven")
    return [(2**(j-1)*(j*a1+2*a0)+j*(j-1)*b2+j*b1+b0-(2*a if j == 2 else 0))
            /factorial(j) for j in range(2,7)]


k = Q(".324")
check(Q(1,2)-S >= k, "old row estimate on x >= 1")
coeff = tangent(k,1,Q(".1"),Q(".5"),Q("6.61"),Q(".029"))
check(all(x >= y for x,y in zip(coeff, [Q(".029"),0,-Q(".024"),0,Q(".010")]))
      and Q(".024")**2 < 4*Q(".029")*Q(".010"), ".324 certificate")
u = Q(".551")
coeff = tangent(Q(3,8),Q(".03"),Q(".048"),u,Q("6.38"),Q(".0815"))
check(all(x >= y for x,y in zip(coeff, [Q(".0066"),0,-Q(".0172"),0,Q(".0115")]))
      and Q(".0172")**2 < 4*Q(".0066")*Q(".0115"), "3/8 for w >= 0")
q, b, r = Q(".04"), Q("6.56"), Q(".0895")
check(u > Q(3,8)+S and r < delta-q and below(b+Q(".97")) > 74/q and
      all(w+r-a*(u-Q(1,2)+2*w/3)*(w+b) > 0 for w in [-Q(".13"),Q(0)]),
      "3/8 for negative w")
