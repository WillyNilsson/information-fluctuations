"""Numerical cross-check of the two bounds and the channel construction. Python 3.11+."""
from decimal import Decimal as D, getcontext
getcontext().prec = 48
def phi(r):
    return r*r.ln()-r+1
def g(r,t):
    if r==1: return t*(1+t)
    return (r**(1+t)-(1+t)*r+t)/phi(r)
def bisect(fn):
    lo,hi=D(0),D(1)
    for _ in range(120):
        mid=(lo+hi)/2
        if fn(mid)<0: lo=mid
        else: hi=mid
    return (lo+hi)/2
def check(d,t,a):
    k=d-1
    b0=bisect(lambda b:k*phi(1-b)-phi(1+a))
    low=(k*b0*g(1+a,t)+a*g(1-b0,t))/(a+k*b0)
    upper=(g(D(1),t)+d*g(D(k)+D(k-1)/d,t))/(d+1)
    assert t*(1+t)<low<upper<g(D(k),t)
    for s in map(D,('0.001','1e-6','1e-10')):
        r=1-k*s
        C=s*phi(1+a)+r*phi(1-a*s/r)
        b=bisect(lambda b:k*s*phi(1-b)+r*phi(1+k*b*s/r)-C)
        p=[b/(a+k*b)]*k+[a/(a+k*b)]
        q=[s]*k+[r]
        R=[[1+a*int(i==j) for j in range(k)]+[1-a*s/r] for i in range(k)]
        R.append([1-b]*k+[1+k*b*s/r])
        W=[[u*v for u,v in zip(row,q)] for row in R]
        assert abs(sum(p)-1)<D('1e-33')
        for i in range(d):
            assert min(W[i])>0 and abs(sum(W[i])-1)<D('1e-33')
            assert abs(sum(p[j]*W[j][i] for j in range(d))-q[i])<D('1e-33')
            assert abs(sum(W[i][j]*R[i][j].ln() for j in range(d))-C)<C*D('1e-27')
        z=[(p[i]*q[j]*phi(R[i][j])/C,R[i][j]) for i in range(d) for j in range(d)]
        assert sum(u for u,v in z if v<1)>=D(1)/(d+1)
        M=sum(p[i]*W[i][j]*R[i][j]**t for i in range(d) for j in range(d))
        assert (M-1)/C<upper
    assert abs((M-1)/C-low)<D('1e-7')
    print(f'd={d} t={t} a={a} lower {low:.8f} upper {upper:.8f} previous {g(D(k),t):.8f}')
for d in (3,4,8):
    for t in map(D,('0.1','0.5','1')):
        check(d,t,D('0.1'))
check(3,D(1),D(1))
print('All 30 finite channels passed. These are numerical checks only.')
