"""Exact endpoint and coefficient checks for the fourth-moment transition.
Run python3 -B edge.py in uniform-fourth. No external packages or floating
point are used. The global sign argument still needs fourth.cpp.
"""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

SCALE = 10**84


def require(test, name):
    if not test:
        raise ArithmeticError(name)


class I:
    """Closed interval [lo/SCALE,hi/SCALE]. All endpoints are integers."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        require(isinstance(lo, int) and isinstance(hi, int) and lo <= hi,
                "invalid interval")
        self.lo, self.hi = lo, hi

    def __add__(self, y):
        y = iv(y)
        return I(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self+(-iv(y))

    def __rsub__(self, y):
        return iv(y)+(-self)

    def __mul__(self, y):
        y = iv(y)
        a = [u*v for u in (self.lo, self.hi) for v in (y.lo, y.hi)]
        return I(min(a)//SCALE, -((-max(a))//SCALE))

    __rmul__ = __mul__

    def inverse(self):
        require(self.lo > 0, "positive divisor")
        return I(SCALE**2//self.hi, -((-SCALE**2)//self.lo))

    def __truediv__(self, y):
        return self*iv(y).inverse()

    def __rtruediv__(self, y):
        return iv(y)*self.inverse()

    def __pow__(self, n):
        require(isinstance(n, int) and n >= 0, "natural exponent")
        b = iv(1)
        for _ in range(n):
            b = b*self
        return b

    def exp(self):
        return I(exp_point(self.lo).lo, exp_point(self.hi).hi)

    def contains_zero(self):
        return self.lo <= 0 <= self.hi

    def enclose(self, label, digits=17):
        step = 10**digits

        def fmt(i):
            q, r = divmod(abs(i), step)
            return ("-" if i < 0 else "") + str(q) + "." + str(r).zfill(digits)

        l, h = self.lo*step//SCALE, -((-self.hi*step)//SCALE)
        require(h-l <= 2, "too wide at "+label)
        print(label, "["+fmt(l)+", "+fmt(h)+"]")


def iv(x):
    if isinstance(x, I):
        return x
    a = Q(x)*SCALE
    return I(a.__floor__(), a.__ceil__())


def between(lo, hi):
    return I(iv(lo).lo, iv(hi).hi)


def exp_point(k):
    if k < 0:
        return exp_point(-k).inverse()
    require(k <= 64*SCALE, "exp range")
    z = I(k, k)/64
    # For 0<=z<=1, sum_{i>100} z^i/i! <= 2/101! < 1/SCALE.
    require(2*SCALE < factorial(101), "Taylor tail")
    b = iv(1)
    for i in range(100, 0, -1):
        b = 1+z*b/i
    b = I(b.lo, b.hi+1)
    for _ in range(6):
        b = b*b
    return b


class Jet:
    """Value, first derivative, second derivative with respect to z."""
    def __init__(self, v, d=0, dd=0):
        self.v, self.d, self.dd = iv(v), iv(d), iv(dd)

    def __add__(self, other):
        y = jet(other)
        return Jet(self.v+y.v, self.d+y.d, self.dd+y.dd)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, -self.d, -self.dd)

    def __sub__(self, other):
        return self+(-jet(other))

    def __rsub__(self, other):
        return jet(other)+(-self)

    def __mul__(self, other):
        y = jet(other)
        return Jet(self.v*y.v, self.v*y.d+self.d*y.v,
                   self.dd*y.v+2*self.d*y.d+self.v*y.dd)

    __rmul__ = __mul__

    def inverse(self):
        r = 1/self.v
        return Jet(r, -self.d*r*r, (2*self.d*self.d*r-self.dd)*r*r)

    def __truediv__(self, y):
        return self*jet(y).inverse()

    def __rtruediv__(self, y):
        return jet(y)*self.inverse()

    def __pow__(self, n):
        require(isinstance(n, int) and n >= 0, "natural jet exponent")
        b = Jet(1)
        for _ in range(n):
            b = b*self
        return b

    def exp(self):
        b = self.v.exp()
        return Jet(b, b*self.d, b*(self.dd+self.d**2))


def jet(x):
    return x if isinstance(x, Jet) else Jet(x)


def edge(z):
    """Use row fourth moments directly, then compare with the derivative formula."""
    z = Jet(z, 1)
    a = z/(z.exp()-1)
    u = 1-(-z).exp()
    g = u*(-a).exp()
    E = 1+g
    y = g/E
    Y = y*(1-y)
    X = (u-y)/Y
    Z = 1/(1-y)
    p = y/u
    h, k = u/y, (1-u)/(1-y)
    # Row moment L(u,y), secant to 0 and partial derivatives.
    sec = (u*h**3+(1-u)*k**3-1/(1-y)**3)/u
    Lu = 4*(h**3-k**3)
    Ly = 3*(k**4-h**4)
    L0y = 3/(1-y)**4
    xi = z+a
    A = (Y*(sec+p*Ly+(1-p)*L0y)+p*(u-y)/xi*(Lu-sec))/(X*y)
    B = Y*(u**2/y**3+(6-4*u+u**2)/(1-y)**3)
    # Check the alternative expressions, treating b(rho)=1/2 at the edge.
    m = 1-2*y
    K = 1-3*Y
    d = X-Z
    b = Q(1,2)+1/(xi.exp()-1)-1/xi
    H = 6+4*m*d+K*(X**2+Z**2)
    B1 = H-(4*m+2*K*d)*Z
    A1 = H*(Q(1,2)-b)-2*d-m*(d**2+X*Z)-(4*m+2*K*d)*(X*b+Z/2)
    for r in (A-A1, B-B1):
        require(all(j.contains_zero() for j in (r.v, r.d, r.dd)), "equivalent edge formulas")
    return A, B, E, X, y, xi, a


def check_edge():
    zl = "2.18115105243296589733104457288125717631786"
    zh = "2.18115105243296589733104457288125717631787"
    require(edge(zl)[0].v.hi < 0 < edge(zh)[0].v.lo, "z0 signs")
    z = between(zl, zh)
    A, B, E, X, y, xi, a = edge(z)
    require(iv(".51404562607559947914841489788321").exp().hi < E.v.lo and
            E.v.hi < iv(".51404562607559947914841489788322").exp().lo,
            "C0 enclosure")
    print("PASS z0 and C0")
    Cz = E.d/E.v
    Czz = E.dd/E.v-Cz*Cz
    Ac = A.d/Cz
    Acc = (A.dd-Ac*Czz)/(Cz*Cz)
    Bc = B.d/Cz
    p = B.v/Ac
    q = Bc/Ac-p*Acc/(2*Ac)
    V = (E.v-1)*(-q).exp()
    gain = X.v*Ac*V
    dy = (1-y.v)*p*V
    du = X.v*dy/xi.v
    for name, val in (("A_z", A.d), ("C_z", Cz), ("A_C", Ac), ("A_CC", Acc),
                      ("B", B.v), ("B_C", Bc), ("a(z0)", a.v), ("X", X.v),
                      ("p", p), ("q", q), ("v-prefactor", V),
                      ("gain-prefactor", gain), ("y-prefactor", dy),
                      ("u-prefactor", du), ("t-linear", 1/p),
                      ("t-quadratic", -(q+a.v)/p**2)):
        val.enclose(name)
    require(min(A.d.lo, Cz.lo, Ac.lo, B.v.lo, p.lo, V.lo, gain.lo) > 0,
            "leading signs")


def check_interior(r, z):
    """Cross-check the derivative directly through the row moments."""
    r, z = iv(r), iv(z)
    a, d = r/(r.exp()-1), z/(z.exp()-1)
    g = (1-(-r).exp())*(-a).exp()
    h = (1-(-z).exp())*(-d).exp()
    u = (1-(-z).exp())/(1-(-r-z).exp())
    v = u*(-r).exp()
    y = h/(g+h)
    Y = y*(1-y)
    p = (y-v)/(u-v)
    xi, rho = z+d-a, r+a-d

    def row(x):
        c, k = x/y, (1-x)/(1-y)
        return x*c**3+(1-x)*k**3, 4*(c**3-k**3), 3*(k**4-c**4)

    Ru, Ruu, Ruy = row(u)
    Rv, Rvv, Rvy = row(v)
    sec = (Ru-Rv)/(u-v)
    raw = (Y*(sec+p*Ruy+(1-p)*Rvy) + p*(u-y)/xi*(Ruu-sec)
           + (1-p)*(y-v)/rho*(Rvv-sec))
    X, Z = (u-y)/Y, (y-v)/Y
    m, K, diff = 1-2*y, 1-3*Y, X-Z
    A = iv("0.5")+1/(rho.exp()-1)-1/rho
    B = iv("0.5")+1/(xi.exp()-1)-1/xi
    D = ((A-B)*(6+4*m*diff+K*(X**2+Z**2))-2*diff
         -m*(X**2-X*Z+Z**2)-(4*m+2*K*diff)*(X*B+Z*A))
    err = raw-Y*X*Z*D
    require(err.contains_zero() and (err.hi-err.lo)*10**50 < SCALE, "interior derivative")


def check_derivatives():
    for r, z in [(".01", ".003"), (".25", ".125"), (".7", ".5"),
                 (1, ".99"), ("3.1", "3"), ("5.063098", "5.063097"),
                 (6, ".1"), ("9.05", 9), (14, "2.18115105243"),
                 (25, 12), (30, ".001"), (50, "2.181151053")]:
        check_interior(r, z)
    print("PASS 12 independent interior derivative comparisons")


def diagonal(w):
    # Independent hyperbolic formula for the diagonal derivative and exp(C).
    t = iv(w)/2
    P = t.exp()
    S, U = (P-1/P)/2, (P+1/P)/2
    x = S/U
    R = (3*U**2+S**2)*(S**2-t**2)*(S*U-t)-2*t*S**2*(
        5*t**2*U**2-6*t*U*S+(1+t**2)*S**2)
    T = t/(2*S*S)
    b = 1/(2*x)-1/(2*t)
    F = ((12+4*x*x)*(1/(4*t*t)-1/(4*S*S))*(1/x-2*T)
         -T*(32*x*b+4*x*x+16*x*x*b*b))
    require((R-t**2*S**4*U**2*F).contains_zero(), "diagonal identity")
    return R, (t*x).exp()/U


def coeff(n):
    k = n*(n-1)
    return (6**n-2**n-4**n-6*n*4**(n-1)+12*n*2**(n-1)
            +8*k*4**(n-2)-28*k*2**(n-2)
            +24*k*(n-2)*2**(n-3)-12*k*(n-2)*4**(n-3)
            + (72 if n == 3 else 0))


def check_diag():
    require([coeff(i) for i in range(3, 16, 2)] ==
            [0, 0, -161280, -8515584, -253845504, -4638965760, 8296464384],
            "Taylor coefficients")
    require(6**17 > 4**14*(64+96*17+12*17*16*15), "tail induction")
    l = "5.06309771976215228893824958518920040336852"
    h = "5.06309771976215228893824958518920040336853"
    require(diagonal(l)[0].hi < 0 < diagonal(h)[0].lo, "ws signs")
    E = diagonal(between(l, h))[1]
    require(iv(".65501369286776998528896130201151").exp().hi < E.lo and
            E.hi < iv(".65501369286776998528896130201152").exp().lo,
            "Cs enclosure")
    print("PASS ws and Cs, diagonal sign sequence")


def check_code_bounds():
    require(42*Q(5, 8)**20/factorial(22) < Q(1, 2**62) and
            26*Q(1, 2)**12/factorial(26) < Q(1, 2**76), "Taylor tails")
    require(Q("2.05")*Q("1.01")**3 < Q("2.2") and
            (6+(Q("4.4")+Q("2.2")**2)/16)/18 < Q(".56"),
            "small diagonal")
    require(Q("4.2")+Q(".52")*Q("4.1")**2+(4*Q(".52")+Q("4.2"))*Q("2.05") < 26
            and iv("9").exp().lo > 8000*SCALE and
            Q(900, 8000) < Q(".12") and 26*Q(".12") < Q("5.82"),
            "large diagonal")
    print("PASS Taylor tails and sign-region constants")


def check_log():
    log = Path(__file__).with_name("mpfr.log").read_text().splitlines()
    require("Arithmetic FULL_MPFR" in log, "recorded arithmetic")
    require("PASS 4 derivative boxes meeting t=0" in log, "edge boxes")
    for key, counts in [("diagonal", [36, 22, 16119, 4]),
                        ("separated", [14, 80, 5666, 1137]),
                        ("infinite", [1, 21, 34, 104])]:
        rows = [r.split() for r in log if r.startswith("PASS "+key)]
        total = [len(rows)]+[sum(int(s[i]) for s in rows) for i in (-5, -3, -1)]
        require(total == counts, "log count "+key)
    print("PASS recorded FULL_MPFR counts")


if __name__ == "__main__":
    check_edge()
    check_diag()
    check_derivatives()
    check_code_bounds()
    check_log()
