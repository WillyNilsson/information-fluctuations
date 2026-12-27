"""Independent rational endpoint checks for the high-capacity working proofs.

Run with ordinary Python 3. This script checks constants. Monotonicity and the
conditional entropy, assignment and deletion arguments remain written proofs.
"""
from fractions import Fraction


def f(x):
    return Fraction(str(x))


class Interval:
    """Closed interval with exact Fraction endpoints.

    Floats occur as short decimal literals only and are parsed from their
    displayed decimal forms. No binary floating arithmetic enters a bound.
    """
    def __init__(self, lo, hi=None):
        self.lo = f(lo)
        self.hi = self.lo if hi is None else f(hi)
        if self.hi < self.lo:
            raise ValueError('reversed interval')

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        y = I(other)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-I(other))

    def __rsub__(self, other):
        return -self + I(other)

    def __mul__(self, other):
        y = I(other)
        vals = [x * t for x in (self.lo, self.hi) for t in (y.lo, y.hi)]
        return Interval(min(vals), max(vals))

    __rmul__ = __mul__

    def inv(self):
        if self.lo <= 0 <= self.hi:
            raise ValueError('divide by zero')
        return Interval(1 / self.hi, 1 / self.lo)

    def __truediv__(self, other):
        return self * I(other).inv()

    def __rtruediv__(self, other):
        return I(other) * self.inv()

    def __pow__(self, n):
        if n < 0:
            return self.inv() ** (-n)
        out = I(1)
        for _ in range(n):
            out *= self
        return out

    def __repr__(self):
        return '[%.13g, %.13g]' % (float(self.lo), float(self.hi))


def I(x):
    return x if isinstance(x, Interval) else Interval(x)


def enclose(lo, hi):
    scale = 10 ** 19
    return Interval(Fraction((lo * scale) // 1, scale),
                    Fraction(-((-hi * scale) // 1), scale))


def logunit(x):
    if not 1 <= x <= 2:
        raise ValueError('log argument outside [1,2]')
    t = (x - 1) / (x + 1)
    term = 2 * t
    total = Fraction()
    for i in range(24):
        total += term / (2 * i + 1)
        term *= t * t
    return enclose(total, total + term / (49 * (1 - t * t)))


LOG2 = logunit(Fraction(2))


def logpoint(x):
    if x <= 0:
        raise ValueError('nonpositive logarithm argument')
    if x < 1:
        return -logpoint(1 / x)
    k = 0
    while x > 2:
        k += 1
        x /= 2
    return LOG2 * k + logunit(x)


def log(x):
    v = I(x)
    return Interval(logpoint(v.lo).lo, logpoint(v.hi).hi)


def exppoint(x):
    if x < 0:
        return exppoint(-x).inv()
    if x > 8:
        raise ValueError('positive exponential argument exceeds 8')
    term = total = Fraction(1)
    for k in range(1, 53):
        term = term * x / k
        total += term
    return enclose(total, total + term * x / 53 / (1 - x / 54))


def exp(x):
    v = I(x)
    return Interval(exppoint(v.lo).lo, exppoint(v.hi).hi)


checks = 0


def lt(a, b):
    global checks
    if not I(a).hi < I(b).lo:
        raise ArithmeticError('%s is not strictly below %s' % (I(a), I(b)))
    checks += 1


def j(x):
    return (1 + I(x)) * log(1 + I(x)) / x - 1


def prior(scale, delta, cost, qmin, options, target):
    """Use a positive exponential series and inversion, independent of four.py."""
    def q(w):
        return max(((w + delta - z) / (1 + (w + b) / qmin)).lo
                   for z, b in options)

    for t, b in options:
        lt(I(-.27 if scale == 50 else -.08) - log(t), b)

    lower = []
    for i in range(1, 4 * scale + 1):
        w = I(i) / scale
        t = 1 - exp(-w)
        H = w / t ** 2 - 1 / t - w
        lower.append((H + q(w - I(1) / scale) - cost).lo)
    tail = I(-1) + q(I(4)) - cost
    lt(target, min(lower))
    lt(target, tail)
    print('prior', len(lower), 'boxes, lower bound %.10f, tail %.10f' %
          (float(min(lower)), float(tail.lo)))


def four():
    d = I(425)
    n = d - 1
    L = log(d)
    R = 4 / d
    delta = R * (2 * L + 1 - log(4))
    lt(delta, .111)
    lt(exp(delta), 1.117)
    lt((exp(.111) - 1) / .111, 1.058)
    B = 1.012 * (L - log(4) / 2)
    lt(d / (d - 5), 1.012)
    lt(.5 * (log(4) - log((1 - 1 / d) * (1 - R))), .70)
    lt(1 / (L - .70), .189)
    lt(R * (B - 1), .043)
    lt(R * (B - 1) ** 2, .186)
    lt(R * B, .052)
    lt(1.058 * delta * (B - 1), .52)
    lt(d / (d - 2), 1.005)
    lt(n / (n - 1), 1.003)
    T = 1.005 * L
    lt((T - 1) * .117, .60)
    lt(T / d, .015)
    lt((T - 1) ** 2 / d, .062)
    lt((1 - 1 / n) / log(n), .166)
    lt(I(-.27) - log(.005), 5.03)
    lt(.513, I(5.30) / (I(5.30) + 5.03))
    lt(.395, I(.5) - .154 + I(.513) * .106)
    lt(.395, I(-1) - .154 + I(.36) * 5.30)
    prior(50, .111, .154, 5.30, [(.02, 3.65), (.1, 2.04)], .35)

    lt(I(.186) / (2 * (1 - 2 * I(.052))), .105)
    lt(.282, j(3) / 3)
    lt(I(.062) / (4 * I(.267)), .12)
    lt(.355, j(.75) / .75 - .052)
    for z in [I(.75), I(2)]:
        lt(.26, j(z) - .052 * z)
    z = I(.835)
    val = .52*z - (1+z)*log(1+z) + z + .052*z**2
    slope = I(.52) - log(1+z) + .104*z
    lt(val, .1916)
    lt(-.0003, slope)
    lt(slope, .0003)
    for endpoint in [.75, 2]:
        lt(val + slope * (endpoint - z), .1921)
    lt(.1921, I(.714) * I(.52)**2)
    lt(I(.714) * .186, .134)
    lt(.60, j(3) - I(.015) * 3)
    lt(.52, j(2) - I(.052) * 2)
    lt(.60, 6 - log(2) - 1 - I(.506) * 6 + .25)
    lt(.52, 6 - log(10) - 1 - .4048 * (6 - .5 * log(4)) + .20)
    p = I(.117)
    lt(.39, I(.4) - R)
    lt(.997, 1 - 1 / n)
    V = B * (1 - .997 * p) - .565 * (1 - p)
    for e in [I(.4), I(.65)]:
        lt(R * log(e/R) / e, .09)
        lt(p + (1 - .997*p) * e, .692)
        lt(.02, (1+R/e)*log(e/R) - 1 - p*(B-1) - V*(e-R))

    # Q <= (n/(n-1))L <= 1.003L by monotonicity in A.
    lt(I(.65) * 1.003 * L / n, .0095)
    lt(I(.65) * 1.003, .657)
    lt(I(.12) * 1.003, .121)
    lt(.5 * log(4) + 2 * I(.0095), .713)
    lt(log(1+1/n), .003)
    lt(1 + log(.65) + .003, .573)
    lt(.20, j(.5) - .5 * I(.0095))
    lt(1, log(n) - 1 - .657 * L)
    lt(I(.117) * .573, I(.883) * .20)
    lt(I(1.003)*.65*I(.573)**2/(4*I(.883)*(I(3)/7-.0095)), .15)
    lt(1.003*exp(I(-3)+.713)/(I(.883)*.49), .236)
    for y in [I(0), I(4)]:
        h = 1/(2+2*y/3)-.0095
        lt(1.003*exp(-3+I(.713)-y*h)/h, .223)
    lt(.95, j(4) - I(.0095)*4)
    lt(-log(.12)-1+.713, 1.9)
    gamma = .121*L/n
    lt(1, j(4)-4*gamma)
    lt(1, log(n)-1-.121*L)
    lt(-1+log(5)/2+8*gamma, 0)
    lt(4*exp(-2), .55)
    lt(exp(2+.242*L)/n, .55)
    lt(1.003*exp(I(-2)+.713)*.55, .223)
    lt((4*log(4)-3)/log(n)-I(.91)*9/d, .402)
    lt(.12+I(.68)*8.936/d, .135)
    lt(I(.12)*1.117/(1-4/d)+.135, .35)
    lt(1.117*I(.35), .391)
    lt(.41, I(.65)-I(.166)*(I(1)+.111+I(.65)*.391+.135*I(.609)**2)-1/n)
    lt(.48, 1-I(.166)*(I(2)+.222+.559+.27)-2/n)
    lt(I(.236)+I(.134)*1.117/(1-12/d), .391)
    lt(I(.223)+I(.105)/(1-12/d), .332)


def upper_budget():
    for d, loss, slope in [(I(425), .247, .712), (I(500), .230, .655)]:
        L = log(d)
        n = d - 1
        A = .955 * L
        r = A / d
        delta = r * (2 * L + 1 - log(A))
        P = exp(delta) - 1
        B = d * (L - .5 * log(A)) / (n - A)
        lt(delta, .155)
        lt(P, .168)
        lt(r, .01361)
        lt(I(5.16) / 6.05, 1 - .5 * log(A / ((1 - 1 / d) * (1 - r))) / L)
        lt(d / (n - A), 1.017)
        lt(B * r, .072)
        lt((B - .5) * r, .065)
        lt((B - 1) * r, .059)
        lt((B - 1) ** 2 * r, loss)
        lt((B - 1) * P, slope)
        lt((L / 6.052) ** 2 * (1 + P) * 2 * r, .032)
        lt(d * (L - .5 * log(4)) / (n - 4), 5.6)
    lt(I(-.08)-log(.005), 5.22)
    lt(.496, I(5.16) / (I(5.16)+5.22))
    lt(.360, I(.5) - .214 + I(.496)*.15)
    prior(250, .155, .214, 5.16, [(.02,3.833), (.05,2.916), (.1,2.223), (.2,1.530)], .334)

    # The table in the peaked estimate, with two endpoint tangent bounds per row.
    for K, h, U, x in [(.46,.065,.730,.745), (.712,.0586,.815,1.402),
                       (.655,.065,.815,1.271)]:
        K, h, U, x = map(I, (K, h, U, x))
        lt(K, j(4) - h * 4)
        val = K*x + x - (1+x)*log(1+x)+h*x**2
        derivative = K - log(1+x) + 2*h*x
        for edge in [0, 4]:
            lt(val + derivative * (edge-x), U*K**2)
    lt(I(.247)/(2*(1-2*I(.072))), .145)
    lt(I(.145)/(1-I(.01361)), .148)
    lt(1.168*I(.730)*.247, .211)
    lt(1.168*I(.815)*.247, .236)
    lt(1.168*I(.815)*.230, .220)
    lt(.236, .226+.17*log(1.1))
    lt(.712, j(4) - I(.065) * 4)
    L = I(6.052)
    A = .955 * L
    r = A / exp(L)
    p = I(.168)
    B = 1.017*(L-.5*log(A))
    V = B*(1-.997*p)-.5*(1-p)
    lt(.712, L+log(.2)-log(A)-1-.2*B+.1)
    for e in [I(.2),I(.5)]:
        lt(log(e/r)*r/e, .184)
        lt(.05, (1+r/e)*log(e/r)-1-p*(B-1)-V*(e-r))
    lt(log(A), 1.755)
    lt(B, 5.264)
    lt(exp(-1-I(.94)*5.16), .003)
    z = I(6.052)-1.387-1.755-1-p*(I(5.264)-1)
    t = I(1.387)-I(5.264)*(1-.997*p)+.416
    lt(z+t/2, 0)
    lt(t, 0)
    P = I(1.168)
    y = 1-P/2
    v = I(5.16)/2-1.4
    for coefficient in [y*y*v+P*(I(.5)*(z+t/2)-.004),
                        2*P*y*v+y*y*5.16+P*(z+t),
                        2*P*y*5.16+P*P*v+P*t, P*P*5.16]:
        lt(0, coefficient)
    for e, target in [(I(.8),0), (I(1),-.11)]:
        U = p+(1-.997*p)*e
        lt(target, 1-1.017*U-(1-.5085*U)/6.052)
    lt(.39, (1-P*.2)**2*(I(5.16)/6.05)*.8)


def multiple():
    d = I(425)
    L = log(d)
    n = d - 1
    A = .955 * L
    T = 1.005 * L
    P = 1.082 * A * (2*L+1-log(A)) / d
    lt((exp(.155)-1)/.155, 1.082)
    lt((T-1)*P, .86)
    lt(.205, j(.5)-.0075)
    lt(.95, j(4)-I(.015)*4)
    lt(.168, I(.832)*.205)
    lt(I(1.003)/(4*I(.832)*(I(3)/7-.015)), .74)
    lt(I(.062)/(2*(1-2*I(.015))), .032)
    lt(.23, j(5)/5)
    lt(I(.062)/(4*(I(.23)-.015)), .075)
    lt(.86, j(5)-I(.015)*5)
    lt(.86, L-log(2)-1-.5025*L+.25)
    lt(I(.168)/.832,.21)
    lt(.21,j(.6)-I(.015)*.6)
    lt(.4,j(.6)/.6-.015)
    lt(I(1)/(4*I(.832)*.4), I(.122)+2*(1-1.6/d))
    lt(I(.075)*1.168/(1-6/d)+.186, .334)
    lt(4*L/n, .058)
    lt(I(1.168)+4*(I(1)+.155+.186)+.058, 6.61)
    x = d-2
    lt(L/x**2 + (1+1/x**2)*2*L/(x*log(x)) + 1/x**2, .1)
    lt(6.61-I(.9), L)


def single():
    d = I(425)
    L = log(d)
    A = .955*L
    n = d-1
    lt(I(.145),.21)
    lt(I(.815)*.247,.21)
    lt(I(1.168)*.003,.004)
    lt(exp(-I(.832)*5.16/2), .118)
    lt(I(1.003)*1.168*L/n,.018)
    lt(.5*log(A/((1-1/d)*(1-A/d))),.886)
    lt(I(.886)+.118+.018+.004,1.04)
    lt(I(3.384)+I(1.6)*1.04,5.16)
    lt(I(1.168)*1.04,5.16)


if __name__ == '__main__':
    four()
    upper_budget()
    multiple()
    single()
    print(checks, 'strict interval comparisons passed')
