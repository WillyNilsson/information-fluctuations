"""Rational checks for partner.tex, requiring only Python 3."""
from fractions import Fraction as Q


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)
    print("PASS", label)


def exp_bounds(x):
    x = Q(x)
    if x < 0:
        lo, hi = exp_bounds(-x)
        return 1/hi, 1/lo
    if x > 8:
        raise ValueError("outside range")
    u = v = Q(1)
    for k in range(1, 49):
        u *= x/k
        v += u
    return v, v + (u*x/49)/(1-x/50)


def low(x):
    return exp_bounds(x)[0]


def high(x):
    return exp_bounds(x)[1]


def log_low(x, b):
    return high(b) < Q(x)


def log_high(x, b):
    return low(b) > Q(x)


U = Q(74, 73)
p = Q(".139")
alpha = Q(".06")
check(log_low(73, "4.29") and log_high(73, "4.291")
      and log_high(8*74, "6.384")
      and Q("6.384")/72 < Q(".09") and Q("4.291")/72 < alpha,
      "uniform k/n")
check(U*high(2*Q("4.291")/74) < 1+p
      and 64*U**3 < low("4.20") and log_high(8*U, "2.1"),
      "uniform P and A")
check(log_low(10, "2.30") and log_high(10, "2.303")
      and log_high(U*Q(".4"), "-.9")
      and log_low(".4", "-.92") and 1-Q(".92")-2*alpha*Q(".4") > 0,
      "slope signs")
check(log_low("1.5", ".405") and 3*Q(".405")-1-alpha/2 > Q(".18")
      and log_low(5, "1.60") and Q("1.60")-1-4*alpha > Q(".18")
      and Q("4.29")/2-1 > 1 and Q(".9")*Q("4.29")-Q("1.21") > 1
      and p/(1-p) < Q(".18"), "positive slope exclusion")
check(4*(1-alpha) > Q(7, 3) and U*Q(7, 12)/(1-p) < Q(".687")
      and U*Q(".4")*Q(".1")**2/(4*(1-p)*(Q(3, 7)-alpha)) < Q(".004"),
      "positive slope completion of the square")
check(2*Q("4.29") > U and 4*Q(".06") < Q(".1")*Q("4.29")
      and 8*Q(".06")/72 < Q(".007")
      and U*2*high(-3+Q(".007"))/((1-p)*(1-Q(".007"))) < Q(".119"),
      "all l for epsilon <= 4 eta")
t = Q(".0522")
h = Q(".18")*t
check(log_low(t, -1+h-2*(1-h)**2) and
      U*2*t*(1-h)**3/(1-p) < Q(".1195"),
      "negative slope and negative deviation")
for m, B, cap in [(5, ".009", ".11793"), (3, ".024", ".11894")]:
    b = Q(B)
    for y in (0, m):
        c = 1/(2+Q(2, 3)*y)
        f = c-b
        check(f > 0 and 2*c*c > b and
              U*high(-3+2*b-y*f)/f < Q(cap) < Q(".12"),
              "moderate positive deviation at " + str(y) + ", alpha <= " + B)
check(log_low(4, "1.38") and
      Q(4,3)*Q("1.38")-1-3*Q(".024") > Q(".75")
      and Q(".6")*Q("4.29")-1 > Q(".75")
      and Q("2.303")-1+2*Q(".024") < Q("1.5"),
      "large positive deviation at epsilon > .1")
check(log_low(6, "1.79") and log_high(6, "1.80")
      and -1+2*Q("1.80")/5+10*Q(".009") < 0
      and Q(6,5)*Q("1.79")-1-5*Q(".009") > Q("1.1")
      and 5*high("-2.2") < Q(".6")
      and high(Q("2.42")-Q(".8")*Q("4.29")) < Q(".6")
      and U*high("-1.982")*Q(".6") < Q(".084"),
      "large positive deviation at epsilon <= .1")
