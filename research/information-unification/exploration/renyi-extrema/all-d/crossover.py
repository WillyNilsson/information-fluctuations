"""Directed rational checks for the equal-scale crossover. Standard library only."""
from fractions import Fraction as Q
from functools import lru_cache

U = 10**25
ETA = Q(1,10**8)


def require(ok):
    if not ok:
        raise ArithmeticError("failed rational comparison")


@lru_cache(None)
def log_unit(v):
    require(1 <= v <= 2)
    a, b = v.numerator - v.denominator, v.numerator + v.denominator
    m = sum(2*U*a**j//(j*b**j) for j in range(1,61,2))
    # 30 downward roundings and a tail < 1 unit
    require(2*U*9 < 61*3**61*8)
    return Q(m, U), Q(m+31, U)


@lru_cache(None)
def log_bounds(q):
    x = Q(q)
    require(x > 0)
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    l, h = log_unit(x)
    a, b = log_unit(Q(2))
    return l + min(k*a,k*b), h + max(k*a,k*b)


def lo(v):
    return log_bounds(v)[0]


def hi(v):
    return log_bounds(v)[1]


def pot(n):
    if n == 2:
        return Q(2), Q(2)
    require(n >= 3)
    a = Q(n*(n-2),n-1)
    return a/hi(n-1), a/lo(n-1)


def witness(k):
    # k rare outputs, equal scales, plus one quadratic coordinate.
    H = 13 + Q(17*k,15)
    B = Q(9,8*k) if k >= 2 else Q(1,2)
    total = H + (k-1)*B
    z = H*hi(H)+(k-1)*B*hi(B)
    cost_up = z-total+k
    cost_low = H*lo(H)+(k-1)*B*lo(B)-total+k
    require(total > k and cost_low > k and 0 < B < 1)
    # h(0)=-1. High rows have mass 1/total each.
    num = H**2+(k-1)*B**2-2*z-total
    require(num > 0)
    return 2 + k*num/(total*cost_up) - pot(k+1)[1]


def negative_on_ray(k, x):
    # Upper function F(t)=t*A-2*D+g*t*(b-2/t)^2
    #                    +(1+ETA)*(t-1)-2log(t)-V*phi(t), t>=1.
    # D is a lower bound for the constant term; A bounds b*D_exact.
    V = pot(k+1)[0]-2
    if k==423:
        V = Q("69.94731")-2
        require(pot(424)[0] > Q("69.94734628"))
        require(pot(424)[1] < Q("69.94734629"))
        require(V+2 > Q(".99")*423/lo(423))
        require(V+2 > pot(423)[1] and V > Q(".97")*423/lo(423))
    require(V > 66)
    if k < 428:
        b = pot(k)[1] - V
        C = k*V-Q(2*k*k,k-1)
        require(C > 0 and b > 0)
        g = 2*hi(k-1)**2/C
        D = Q(k-2,k)*lo(k-1)
        A = b*Q(k-2,k)*hi(k-1)
    else:
        require(k == 428)
        b = g = Q(0)
        D = lo(k)
        A = 2*hi(k)-1+1/hi(k)
        # 2w-1+1/w is increasing for w >= 6.
    require(2+8*g < V)
    deriv = A+g*(b*b-4/x**2)+1+ETA-2/x-V*lo(x)
    # F(x) - (x-1)*F'(x), affine tangent evaluated at 1.
    intercept = (A-2*D+g*(b*b-4*b+8/x-4/x**2)
                 - 2*lo(x)+2*(x-1)/x+V*(x-1-lo(x)))
    require(deriv < 0 and intercept < 0)
    return deriv, intercept


def saturated_checks():
    require(pot(5)[0] > Q("2.7"))
    require(Q(".18")*lo(Q(".18"))-Q(".18")+1 > Q(".5"))
    require(Q(".544")**2/Q("1.4") < Q(".215"))
    x = Q(10,27)
    # exp(x) bounded above using a geometric tail from degree 7
    from math import factorial
    bound = sum(x**j/factorial(j) for j in range(7))+x**7/factorial(7)/(1-x/8)
    require(Q("2.7")*(bound-1)-1 < Q(".215"))
    for n in range(5,12):
        require(witness(n-1) > Q(".43"))
    for n in range(12,200):
        require(witness(n-1)*(pot(n)[0]-2) > 1)
    require(lo(200)>Q("5.29") and hi(200)<Q("5.3"))
    require(hi(Q(10,7)) < Q(".36"))
    require(Q(".7")/(1-Q("1.36")/Q("5.29")) < Q(".99"))
    require(Q(".99")*200>2*hi(200)**2)
    print("PASS: saturated equal scales, n=5,...,199 and base comparisons for n>=200.")


def constants():
    require(lo(423) > 6 and hi(423) < Q("6.05"))
    require(Q(1)-Q(1,423**2)-2*hi(423)/423 > Q(".97"))
    require(hi(Q(4,3)) < Q(".29") and hi(2)<Q(".7"))
    require(Q(".97")*Q(".75")*(1-Q("1.29")/6)>Q(".55"))
    require(Q(".75")/(1-Q("1.29")/6)<Q(".99"))
    require(1-Q(1,423**2)>Q(".99"))
    require(Q(".97")*423/hi(423)>66)
    require(Q(".55")*423/2 > 8*hi(10)+hi(2))


if __name__ == "__main__":
    constants()
    saturated_checks()
    margin, k = min((witness(j),j) for j in range(1,423))
    require(margin > Q("0.00011489") and k == 422)
    print("PASS: strict lower witnesses for k=1,...,422.")
    print("Smallest downward margin in 1e-10 units:", int(margin*10**10), "at k =", k)
    points = [1166941,1166650,1166360,1166070,1165790,1166470]
    for k,i in enumerate(points,423):
        der, intercept = negative_on_ray(k,Q(i,10**6))
        print("k =",k,"tangent at",i,"/ 1000000; upper slope and intercept at 1 in 1e-10 units:",
              -int(-der*10**10), -int(-intercept*10**10))
    print("PASS: five refined tangents and the base of the monotonicity argument.")
