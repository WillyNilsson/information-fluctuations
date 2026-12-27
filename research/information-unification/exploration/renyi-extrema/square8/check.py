"""Floating-point cross-checks, not an interval certificate."""
from math import log, log1p, exp
for d in [*range(425, 10001), 100000, 1000000, 10000000]:
    n, k, D = d-1, d-2, log(d)
    B = (k-1/k)/log(k)
    def capacity(A):
        t = A/d
        return D + t*log(t/n)+(1-t)*log1p(-t)
    def gap(A):
        return 1+B*capacity(A)-d+2*A-A*A/n
    assert gap(2)<0<gap(1.1*D)
    assert capacity(2)<(1-2/n)*log(k)
    assert 2*1.005**2*D**2/n<.176
    assert 2/d*(2*D+1-log(2))<.059
    assert 1.005*D*.07/(D-4.36)<.26
    assert 1.005*D*.07/(2*D-4.36)<.056
    if d in (425, 1000, 10000, 1000000):
        lo,hi=2,1.1*D
        for _ in range(55):
            mid=(lo+hi)/2
            if gap(mid)>0: hi=mid
            else: lo=mid
        print(d,'A_cross',mid,'C_cross',capacity(mid),'C_join',capacity(1))
assert .55/.65*1.09*2/.99**4*.176<.34
k=422
n,L=k+1,log(k)
lo,hi=4,k
for _ in range(60):
    x=(lo+hi)/2
    c=(k-1)*L/(n+x)
    if (n+x)*exp(-c)>4: hi=x
    else: lo=x
C=c+log1p(4/(n+x))
M=2+(k-1/k)/L*c
aux=M-1-(k-1/k)/L*C
full=M-1-(n-1/n)/log(n)*C
assert aux>0>full
print('425 counterexample x',x,'auxiliary excess',aux,'global line excess',full)
