"""Rational endpoint checks for the explicit extension in window.md."""
from fractions import Fraction as Q


def require(test, name):
    if not test:
        raise ArithmeticError(name)
    print("PASS", name)


def exponential(x):
    x = Q(x)
    if x < 0:
        low, high = exponential(-x)
        return 1/high, 1/low
    if x > 8:
        raise ValueError("outside test range")
    term = total = Q(1)
    for j in range(1, 49):
        term *= x/j
        total += term
    return total, total + (term*x/49)/(1-x/50)


def upper(x):
    return exponential(x)[1]


def lower(x):
    return exponential(x)[0]


alpha, mu = Q(3, 5), Q(1, 5)
h, g = Q("1.99"), Q(".027")
dl = upper(-4)/8
P = Q("1.03")*dl*9
DP = Q(".0182")
require(upper(8) * Q("1.61") < 32*5*8*4 and lower("1.61") > 5, "capacity at d=5")
require(2*(1-dl) > h and 1/(1-9*dl) < Q("1.03"), "lambda and prior exponent")
require(P < Q(".022") and P*8/h < Q(".086") and Q("1.03")*9/(8*64) < DP,
        "P, P/lambda, dP/L")
require(upper(8*g)*dl*8/h < Q(".0115"), "R d l / lambda")
require(Q(2, 64)+Q(2, 100)*Q("1.022")*DP < Q(".032"), "contender error")
require(upper("2.079") < 8 and lower("3.45")*Q(".032") > 1, "log bounds at row floor")
require(Q(32,968)*(Q(1,2)+(1-Q("2.079")+Q("3.45"))/8) < g, "row floor")
require(1-Q(".0023") > Q(".99") and dl < Q(".0023") and mu*Q(".99") > alpha/4
        and Q(".0115") < alpha, "low and high derivative bounds")
require(lower(".694") > 2 and lower("4.34") > 19*8/h, "far log bounds")
require(Q("2.079")-1-Q(".694")-Q(".086") > Q(".24") and
        Q(".473")*8+Q("2.079")-1-Q(".172")-Q(2,19)-Q("4.34") > Q(".24"),
        "far margin at both ends")
far = DP*8*upper(16*g)*(dl*64/(h*h)+8*alpha*upper(-1-Q(16,3))/h)
require(far < Q(".010") < Q(".24")/19, "far loss")
H = 1-alpha*Q(".022")
require(Q(4,19)+2*Q(".0115") < H/4, "near quadratic allowance")
require(upper(Q(".086")/(Q(".75")*H)) < Q("1.125"), "high tilt")
require(upper(mu*Q(182,818)*10/(Q(".75")*h)) < Q("1.36")
        and mu/(Q(".75")*h*alpha) < Q(".224"), "low tilt on both ranges")
require(Q("1.5")/(H*(1-Q(1,4*19))) < Q("1.56"), "near averaging")
for L, T in ((8,Q("1.36")), (10,upper("2.24"))):
    loss = Q(".75")*L*L*upper(-Q(".473")*L)/(8*h*h)*(Q(".2")*T+Q("1.56"))
    require(loss < Q(".073"), "near loss at L=%d" % L)
X = Q("1.022")
require(((1-alpha)*X-alpha)/(X*X) < -Q(".182"), "prior curvature")
require(Q(".091")-Q(".073")-mu*Q(".0115") > Q(".01"), "final penalty")
