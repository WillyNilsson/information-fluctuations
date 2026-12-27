"""Directed integer interval certificate for the middle regime of the ternary slope.

Run python3 compact.py. See README.md for the two-variable inequality,
reduction, and details of the rounding bounds. No external dependencies.
"""
from functools import lru_cache
from math import isqrt

D = 2**32  # the integer x denotes x/D, except in log_series


def mul(x, y):
    return x*y//D


def div(x, y):
    return D*x//y


def mul_up(x, y):
    return -mul(-x, y)


def div_up(x, y):
    return -div(-x, y)


@lru_cache(None)
def log_series(v):
    """Lower bound for log(v/D), in units of 1/D^2, with error < 21 units."""
    if not D <= v <= 2*D:
        raise ArithmeticError("mantissa out of range")
    a, b = v-D, v+D
    return sum(2*D**2*a**i//(i*b**i) for i in range(1, 41, 2))


@lru_cache(None)
def cost(x):
    """Enclose phi(1+x/D) in units of 1/D. The integer -D gives phi(0)."""
    if not -D <= x <= 9*D:
        raise ArithmeticError("argument out of range")
    if x == -D:
        return D, D
    n = x + D
    k = n.bit_length() - 33
    v = n >> k if k >= 0 else n << (-k)
    w = log_series(v) + k*log_series(2*D)
    # Each series loses <21/D^2. The mantissa was rounded down by <1/D.
    # This interval covers signed k, including k<0, and the final truncation.
    lo, hi = w//D - 1, w//D + 6
    return max(0, mul(lo, n)-x), max(0, mul_up(hi, n)-x)


def quadratic(A, B, C):
    """Upper bound on A*u-B*u^2 for 0 <= u <= sqrt(C), with A>=0."""
    if B > 0 and A*A*D <= 4*B*B*C:
        return div_up(mul_up(A, A), 4*B)
    return mul_up(A, isqrt(C*D)+1) - mul(B, C)


def prove():
    # Rectangle [a,b] x [l,r] in (X,x). Never mix signs of x.
    stack = [(3*D//4, 9*D, -D, 0, 0), (3*D//4, 9*D, 0, 9*D, 0)]
    count, deepest = 0, 0
    while stack:
        a, b, l, r, depth = stack.pop()
        if l > b:
            continue
        r = min(r, b)  # x <= X
        p, q = cost(a)[0], cost(b)[1]
        if q < D//4 or p > 10*D:
            continue
        count += 1
        if l >= 0:
            g, h = cost(l)[0], cost(r)[1]
        else:
            g, h = cost(r)[0], cost(l)[1]
        c, e = div(g, q), min(D, div_up(h, p))  # enclose the first cost fraction
        if c > D:
            continue
        # u^2 <= min(phi, 2, phi/(phi-1) when phi>1).
        C = min(q, div_up(p, p-D) if p > D else 2*D, 2*D)
        if l >= 0:
            # Base = 2.3 x/X - 2c - x(X-x)/phi. Also enclose x/phi below.
            base = (div_up(mul_up(23*D//10+1, r), a) - 2*c
                    - mul(l, div(max(0, a-r), q)))
            sx = div(l, q)
        else:
            # (x^2-2phi(1+x)) is nonpositive on this branch.
            base = (div_up(min(0, mul_up(l, l)-2*g), q)
                    + div_up(mul_up(b, -l), p) + div_up(mul_up(23*D//10, r), b))
            sx = div(l, p)
        upper, lower = D-c, D-e  # bounds on the second cost fraction
        root = isqrt(D*upper)+1
        shift = mul(D*8//100 + (1 if sx < 0 else 0), sx)  # lower bound for .08 s x
        # Nonnegative second deviation
        A = mul_up(mul_up(124*D//100+1, max(0, 11*D//100+1-c)), root)
        B = mul(lower, lower)//6 + shift
        penalty = quadratic(A, B, C)
        # Nonpositive second deviation
        A = mul_up(mul_up(943*D//1000+1, max(0, e-11*D//100)), root)
        B = 2*mul(lower, lower)//9 + shift
        penalty = max(penalty, quadratic(A, B, C))
        if base + penalty <= 322*D//1000:
            continue
        deepest = max(deepest, depth)
        if depth > 40 or max(b-a, r-l) < 2:
            raise ArithmeticError(("unresolved rectangle", a, b, l, r, depth))
        if b-a > r-l:
            m = (a+b)//2
            stack.extend([(a, m, l, r, depth+1), (m, b, l, r, depth+1)])
        else:
            m = (l+r)//2
            stack.extend([(a, b, l, m, depth+1), (a, b, m, r, depth+1)])
    print("PASS: excess <= 322/1000 for 1/10 <= s <= 4")
    print(count, "rectangles evaluated, deepest split at depth", deepest)


if __name__ == "__main__":
    prove()
