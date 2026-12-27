"""Rigorous example K brackets. Floats propose tangent points only.
The integer test checks all inequalities, including between endpoints.
"""
from functools import lru_cache
from math import log, expm1, isqrt
from fractions import Fraction
from verify import D, Q, up, scalar, gain, cost

# t numerator (over 256), K lower numerator (over 10^7), approximate H,L
cases = [(32, 1418623, 5.572239, .305340),
         (64, 3185139, 6.155401, .258508),
         (128, 7854214, 7.783989, .154613),
         (192, 14313797, 10.284991, .055740),
         (256, 23228291, 14.129279, .004464)]


def derivative(x, j):
    """Directed bounds in D units on h'_(j/256)(1+x/D)."""
    m, l, u, _, _ = scalar(x)
    M = m
    p = r = Q
    for bit in range(8, -1, -1):
        if j & (1 << bit):
            p = p*m//Q
            r = up(r*M, Q)
        m = isqrt(m*Q)
        M = isqrt(M*Q)+1
    den = (Q//D)*j*j
    return (512*(256*(p-Q)-j*u)//den, up(512*(256*(r-Q)-j*l), den))


def propose(j, slope):
    a, b = 0, 1
    t = j/256
    for _ in range(42):
        L = (a+b)/2
        z = log(L)
        if 2*(expm1(t*z)/t-z)/t > slope/D:
            a = L
        else:
            b = L
    return max(1, min(D, round(D*L)))-D


def check(j, k, H, L):
    t = Fraction(j, 256)
    def target(n):
        return 2*(Fraction(n, 10**7)/(t*(1+t))-1)/t
    lo = up(target(k).numerator*D, target(k).denominator)
    hi = int(target(k+1)*D)
    if not (D//3 >= hi > lo > D//8 and 0 < j <= 256):
        raise ArithmeticError("targets")
    X, x = round((H-1)*D), round((L-1)*D)
    if not (X >= 3*D and -D <= x < 0 and
            D*(-x*gain(X, j)[0]+X*gain(x, j)[0]) > lo*cost(X)[1]*(X-x)):
        raise ArithmeticError("lower chord")

    count = upper(j, hi, 3*D, 16383*D)
    print(f"PASS: order {1+t},  {k/1e7:.7f} < K < {(k+1)/1e7:.7f},  {count} nodes")


def upper(j, hi, start, end):
    if not (0 < j <= 256 and 0 < hi <= D//3 and 0 < start < end <= 16383*D):
        raise ArithmeticError("upper domain")

    @lru_cache(None)
    def endpoint(X):
        # sup_L N(1+X/D,L) bounded above in D^2 units. X=H-1 in D units.
        target_cost = hi*cost(X)[0]//D
        slope = up(D*(gain(X, j)[1]-target_cost), X)
        y = propose(j, slope)
        if not -D < y <= 0:
            raise ArithmeticError("low point")
        g = gain(y, j)[1]
        a, b = derivative(y, j)
        # Affine tangent h(l)+h'(l)*(L-l)+slope*(1-L), l=1+y/D.
        at0 = g + slope - (a*(D+y)//D)
        at1 = g + up(-b*y, D)
        return X*(max(at0, at1)-target_cost)

    stack = [(start, end)]
    count = 0
    while stack:
        a, b = stack.pop()
        count += 1
        if 8*max(endpoint(a), endpoint(b)) + 7*(b-a)**2 < 0:
            continue
        if b-a <= 1 or count > 100000:
            raise ArithmeticError(("upper test", j, a, b))
        m = (a+b)//2
        stack.extend([(a, m), (m, b)])
    return count


def dimensions():
    # Order two. Scale >= scale/1000 implies gain < limit/1000.
    # Round down for the lower bound on cost at the stated threshold,
    # then up for the interval on which the tangent test is required.
    for scale, H100, limit in [(500, 360, 216), (300, 455, 249),
                               (175, 600, 281), (180, 590, 280)]:
        X = up((H100-100)*D, 100)
        if scale*cost((H100-100)*D//100)[0] < 1000*D or 8*limit <= 1000:
            raise ArithmeticError("scale inequality")
        upper(256, limit*D//1000, 3*D//8, X)
    if 10*cost(2*D)[1] >= 13*D or 18*(cost(3*D)[1]+3*D) >= 100*D:
        raise ArithmeticError("simplex inequality")
    # Explicit witnesses, all coordinates on the D grid.
    for k,H,B,L,minimum in [(2,1576241,18628,228,62816),(3,1739880,16997,115,91991)]:
        X, b, l = [D*z//100000-D for z in (H,B,L)]
        p = Fraction(-l, X+(k-1)*b-k*l)
        denom = cost(X)[1]+(k-1)*cost(b)[1]
        if not (0 < k*p < 1 and k*cost(l)[1] < cost(X)[0]+(k-1)*cost(b)[0]):
            raise ArithmeticError("witness feasibility")
        numerator = k*(p*(gain(X,256)[0]+(k-1)*gain(b,256)[0])+(1-k*p)*gain(l,256)[0])
        if numerator*100000 <= minimum*denom:
            raise ArithmeticError("witness value")
    print("PASS: order two, d=4 and d=5 scale bounds and explicit witnesses.")


if __name__ == "__main__":
    for case in cases:
        check(*case)
    dimensions()
