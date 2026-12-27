"""Directed integer proof of the compact part of the ternary order theorem.
Run python3 verify.py in any directory. No nonstandard packages are needed.
See orders.tex for the mathematical reduction and interval conventions.
"""
from functools import lru_cache
from math import isqrt
from pathlib import Path

D = 1 << 32
Q = D**3


def up(a, b):
    return -((-a)//b)


@lru_cache(32768)
def scalar(x):
    """Return n=Q*(1+x/D), log bounds and cost bounds, in Q units."""
    if not -D <= x <= 16384*D:
        raise ArithmeticError(x)
    n = (D+x)*(Q//D)
    if n == 0:
        return 0, None, None, Q, Q
    k = n.bit_length()-Q.bit_length()
    w = (n >> k) if k >= 0 else (n << -k)
    if not Q <= w <= 2*Q or (k > 0 and w << k != n):
        raise ArithmeticError("mantissa")
    a, b = w-Q, w+Q
    z = a*Q//b
    z2 = z*z//Q
    power = z
    m = 0
    for i in range(1, 64, 2):
        m += 2*power//i
        power = power*z2//Q
    # atanh series error < 4096 units, also used for log(2).
    low = m + k*LOG2 + min(0, k)*4096
    high = m + k*LOG2 + (1+max(0, k))*4096
    return n, low, high, max(0, n*low//Q-n+Q), up(n*high, Q)-n+Q


LOG2 = sum(2*Q//(i*3**i) for i in range(1, 64, 2))


@lru_cache(32768)
def cost(x):
    a, b = scalar(x)[3:]
    return a//(Q//D), up(b, Q//D)


@lru_cache(65536)
def gain(x, t):
    """h_(t/256)(1+x/D) enclosed in D units."""
    n, l, u, a, b = scalar(x)
    if n == 0:
        return -(512*D)//(256+t), up(-512*D, 256+t)
    if t == 0:
        v = 0 if l <= 0 <= u else min(l*l, u*u)
        lo = n*v//Q**2 - 2*b
        hi = up(n*max(l*l, u*u), Q**2) - 2*a
    else:
        p = r = Q
        m = M = n
        for bit in range(8, -1, -1):
            if t & (1 << bit):
                p = p*m//Q
                r = up(r*M, Q)
            m = isqrt(m*Q)
            M = isqrt(M*Q)+1
        # f = n*(r^t-1) - (t/256)*(n-Q), in Q units.
        fl = n*(p-Q)//Q - t*((n-Q)//256)
        fu = up(n*(r-Q), Q) - t*((n-Q)//256)
        den = t*(256+t)
        lo = (65536*fl - den*b)*512//(den*t)
        hi = up((65536*fu - den*a)*512, den*t)
    return lo//(Q//D), up(hi, Q//D)


def quadratic(A, B, C):
    """Upper bound for A*v-B*v^2 on 0 <= v <= sqrt(C), A >= 0."""
    if B > 0 and A*A*D <= 4*B*B*C:
        return up(A*A, 4*B)
    return up(A*(isqrt(C*D)+1)-B*C, D)


def prove(a, b, t, T, price, level, shift):
    """Test one X slab. Return zero if a leaf could not be proved."""
    if not (0 < a < b and min(price, level, shift) >= 0):
        raise ArithmeticError("bad slab or price")
    p, q = cost(a)[0], cost(b)[1]
    C = min(q, up(D*p, p-D) if p > D else 2*D, 2*D)
    stack = [(-D, 0, 0), (0, b, 0)]
    count = 0
    while stack:
        l, r, depth = stack.pop()
        count += 1
        if l >= 0:
            g, h = cost(l)[0], cost(r)[1]
            # Convexity on the positive branch.
            w = max(D*gain(l, t)[1]-price*l, D*gain(r, t)[1]-price*r)
            extra = shift*l//q
        else:
            g, h = cost(r)[0], cost(l)[1]
            w = D*gain(r, t)[1]-price*l
            extra = shift*l//p
        c, e = D*g//q, min(D, up(D*h, p))
        if c > D:
            continue
        base = up(w, p if w >= 0 else q)
        upper, lower = D-c, D-e
        root = isqrt(D*upper)+1
        A = up(124*max(0, level-c)*root, 100*D)
        B = (512-t)*lower*lower//(1536*D) + extra
        penalty = quadratic(A, B, C)
        A = up(943*max(0, e-level)*root, 1000*D)
        B = (1280-3*t)*lower*lower//(2304*D) + extra
        penalty = max(penalty, quadratic(A, B, C))
        if base + penalty <= T:
            continue
        if depth >= 22 or r-l < 2:
            return 0
        m = (l+r)//2
        stack.extend([(l, m, depth+1), (m, r, depth+1)])
    return count


def verify():
    end = count = slabs = bands = 0
    for line in Path(__file__).with_name('slabs.txt').read_text().splitlines():
        if line.startswith('@'):
            if bands and a < cap:
                raise ArithmeticError("incomplete X cover")
            start, end2, X, x, T = map(int, line[1:].split())
            if not (start == end < end2 <= 256 and X >= 4*D and -D <= x < 0 and T > D//8):
                raise ArithmeticError("order cover or witness")
            if -x*gain(X, start)[0] + X*gain(x, start)[0] <= up(T*(X-x)*cost(X)[1], D):
                raise ArithmeticError("lower witness")
            a, cap = 3*D//8, up((16 if end2 <= 103 else 23)*D, 5)
            end = end2
            bands += 1
        else:
            b, price, level, shift = map(int, line.split())
            steps = prove(a, b, end, T, price, level, shift)
            if steps == 0:
                raise ArithmeticError(("unproved slab", end, a, b))
            count += steps
            slabs += 1
            a = b
    if end != 256 or a < cap:
        raise ArithmeticError("incomplete cover")
    print("PASS:", bands, "order bands,", slabs, "scale slabs,", count, "intervals tested.")
    print("Each compact upper bound is strictly beaten by a feasible one-column witness.")


if __name__ == '__main__':
    verify()
