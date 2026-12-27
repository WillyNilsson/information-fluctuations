"""Directed rational checks for the fixed-prior Hessian in prior-slope.md."""
from fractions import Fraction as R


def log_bounds(x):
    """Bound log x for x>=1 by a power-of-two split and 2 atanh(z)."""
    x = R(x)
    if x < 1:
        raise ValueError("outside range")
    if x > 2:
        a, b = log_bounds(x/2)
        c, d = log_bounds(2)
        return a+c, b+d
    z = (x-1)/(x+1)
    lo = 2*sum(z**j/j for j in range(1, 49, 2))
    return lo, lo+2*z**49/(49*(1-z*z))


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def curvature(n):
    n = R(n)
    c, a = 1+1/n, n-1/n
    l, u = log_bounds(n)
    b0, b1 = a/u, a/l
    require(b0>2, "uniform slope")
    # Positive denominators. Enclose J directly even if its numerator
    # were to change sign.
    j = [(b*b/n-c*c)/(c*(v-2)) for b in (b0,b1) for v in (b0,b1)]
    f0, f1 = min(j)-a/(b0*n-2), max(j)-a/(b1*n-2)
    k = [a*a*f/(2*(n-1)*v) for f in (f0,f1) for v in (l,u)]
    return min(k), max(k)


for n in range(2, 21):
    lo, hi = curvature(n)
    require(hi < 0 if n <= 9 else lo > 0, f"wrong sign at d={n+1}")
    print(f"PASS d={n+1} kappa {'negative' if hi<0 else 'positive'}")
l, u = log_bounds(21)
require(2<l<=u<R("3.05") and 20**2>2*21*R("3.05")**2, "analytic tail")
print("PASS tail from d=22")
lo, hi = curvature(73)
require(R("1.15634")<lo<=hi<R("1.15635"), "d=74 example")
print("PASS 1.15634 < kappa_74 < 1.15635")
