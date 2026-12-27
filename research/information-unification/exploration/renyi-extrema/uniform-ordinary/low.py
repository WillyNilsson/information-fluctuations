"""Rational signs for a price up to 1/20. Run with Python 3."""
from fractions import Fraction as Q
from math import comb


class P(tuple):
    """Polynomial with rational coefficients in ascending order."""
    def __new__(cls, a):
        if isinstance(a, (int, Q)):
            a = (a,)
        return tuple.__new__(cls, map(Q, a))

    def __neg__(self):
        return P(-v for v in self)

    def __add__(self, other):
        y = P(other)
        a = list(self) + [Q(0)] * max(0, len(y) - len(self))
        for i, t in enumerate(y):
            a[i] += t
        return P(a)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-P(other))

    def __rsub__(self, other):
        return P(other) + (-self)

    def __mul__(self, other):
        y = P(other)
        z = [Q(0)] * (len(self) + len(y) - 1)
        for i, a in enumerate(self):
            for j, b in enumerate(y):
                z[i + j] += a * b
        return P(z)

    __rmul__ = __mul__

    def __pow__(self, n):
        return P(1) if n == 0 else self * self**(n - 1)


def check(b, name):
    if not b:
        raise ArithmeticError(name)


L = Q(28, 125)
check(L**2 > Q(1, 20), "price range")


def positive(p, name):
    # Evaluate a positive multiple of p(L*q/(1+q)).
    n = len(p) - 1
    v = [sum(comb(n-i, j-i) * L**i * p[i] for i in range(j+1))
         for j in range(n+1)]
    check(min(v) >= 0 and v[-1] > 0, name)


t = P([0, 1])
x = t + Q(1, 3)*t**2 + Q(1, 36)*t**3 - Q(1, 250)*t**4
y = t - Q(1, 3)*t**2 + Q(1, 32)*t**3
z = t - Q(5, 6)*t**2 + Q(29, 72)*t**3 - Q(1, 10)*t**4
for u in (x, y, z):
    positive(u, "positive candidate")
    positive(1-u, "below one")
positive(t*t - 2*sum(Q((-1)**i, i)*x**i for i in range(2, 15)), "high")
positive(2*sum(Q(1, i)*y**i for i in range(2, 9))-t*t, "low")
upper = (1-z)*sum(Q(1, i)*z**i for i in range(1, 13)) + Q(1, 13)*z**13
positive((t*t+2*z)*(1-z) - (2+t*t)*upper, "shifted low")
positive(x*z*(x+z+t*t) - (x+z)*t*t, "price comparison")
positive(x-y-Q(16, 25)*t*t, "integrated bound")
positive(z*z - Q(2, 3)*t*t, "cost bound")
positive(x-t, "high cost")
print("PASS rational tests on 0 < sqrt(price) <= 28/125")


# At price 2/5 the two lowest multipliers cannot both be <= 2.05
# if a third is <= 2.4. Use rational bisection and certified log signs.
def sign(a, s):
    v = (a-1)/(a+1)
    w = v*v
    check(w < Q(1, 4), "logarithm domain")
    f = 2*(a-1) - Q(2, 5) - 2*s*sum(v*w**i/(2*i+1) for i in range(17))
    check(abs(f) > 2*s*abs(v)*w**17/(35*(1-w)), "logarithm sign")
    return f > 0


def ratio(s):
    a, b = Q(2, 5), Q(1)
    c, d = Q(1), Q(5, 2)
    check(sign(a, s) and not sign(b, s), "low bracket")
    check(not sign(c, s) and sign(d, s), "high bracket")
    for _ in range(21):
        l = (a+b)/2
        if sign(l, s):
            a = l
        else:
            b = l
        h = (c+d)/2
        if sign(h, s):
            d = h
        else:
            c = h
    w = Q(2, 5) + (2-s)*(1-a) - (1-a)**2
    delta = (d-a)*(d+b-s)
    check(w > 0 and c+a > s, "ratio positive")
    return w/delta


check(2*ratio(Q(41, 20)) + ratio(Q(12, 5)) > Q(101, 100),
      "at most two small multipliers")
print("PASS the three ratios sum to more than 1.01")
