"""Rational endpoint bounds in the large-r chart. Python standard library only."""
from fractions import Fraction as Q


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)
    print("PASS", label)


def exp_bounds(x):
    x = Q(x)
    if not 0 <= x <= 14:
        raise ValueError(x)
    u = v = Q(1)
    for k in range(1, 61):
        u *= x/k
        v += u
    return v, v+(u*x/61)/(1-x/62)


e = Q("2.72")
e9 = Q(8104)
e13 = Q(442000)
e14 = Q(1200000)
check(2 < exp_bounds(1)[0] < exp_bounds(1)[1] < e
      and exp_bounds(9)[1] < e9 and exp_bounds(13)[0] > e13
      and exp_bounds(14)[0] > e14, "exponential endpoints")
T14 = 14/e14/(1-1/e14)**2
omega = Q(".0023")
check(14/(e14-1) < Q(".01") and 14**2*T14 < omega
      and 2500*T14 < Q(".03") and Q(1,2)+Q(1,14) < 1,
      "coordinate and tail speed bounds")
check(9/(e*(e9-1)) > Q(1,2500)
      and e*(e-1)/Q(".99")**2 < 31
      and e*e < 31 and e*e9/9**3 < 31,
      "lower bounds on g' and xi squared times g'")
check(omega/Q(".97") < Q(".0024"), "capacity displacement")
check(Q(1+3*13,13**2)+Q(9,2) < 5
      and 1/(1-1/e13)**2 < 5 and 5*13**2/e13 < Q(".002"),
      "asymptotic errors of both derivative factors")
check(1-omega/14**2 > Q(".99") and 1/Q(".99")**2 < 2
      and -Q(".99")*(Q(".25")-Q(".004"))+Q("8.5")*omega < -Q(".22"),
      "negative q derivative")
check(Q("4.5")*e+2*31 < 75 and Q(".22")-75*Q(".0024") == Q(".04"),
      "strict determinant margin")
