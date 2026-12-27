"""Directed rational checks of the unique critical point using the log bounds of check.py."""
from fractions import Fraction as Q
from check import ln,T
def logq(x):
    return tuple(Q(a,T) for a in ln(x.numerator,x.denominator))

def tangent_test(H,L):
    a,b=logq(H/L)
    y=(H-L)*(H-L+2)/(2*H)
    return a-y,b-y

def L_bounds(H):
    l,r=Q(0),Q(1)
    for _ in range(70):
        m=(l+r)/2
        a,b=tangent_test(H,m)
        if a>0:l=m
        elif b<0:r=m
        else:break
    assert l>0 and tangent_test(H,l)[0]>0>tangent_test(H,r)[1]
    return l,r

def bounds(H0,H1):
    # L decreases, b increases, and φ increases on H>=10.
    l=L_bounds(H1)[0]
    r=L_bounds(H0)[1]
    def bfun(x,w):return 2*(x-1-w)-(1-x)**2
    bl=bfun(r,logq(r)[1])
    bh=bfun(l,logq(l)[0])
    x,y=logq(H0)[0],logq(H1)[1]
    assert 0<bl<=bh
    fl=bl/(H1*y-H1+1)
    fh=bh/(H0*x-H0+1)
    dl=(1-r)*(1+(l-2)/H0)-fh*y
    dh=(1-l)*(1+(r-2)/H1)-fl*x
    return fl,fh,dl,dh
assert L_bounds(Q(10))[1]<Q(26,1000)
assert Q(10)*logq(Q(10))[1]-9<Q(375,100)**2
assert logq(Q(10))[1]<Q(2303,1000)
assert 2*Q(2303,1000)/10+10*Q(2303,1000)*Q(26,1000)/(2*Q(974,1000))<Q(770,1000)
assert bounds(Q(14),Q(14))[0]>Q(3223,10000)
a,b=Q(14),Q(15)
assert bounds(a,a)[2]>0 and bounds(b,b)[3]<0
for _ in range(46):
    m=(a+b)/2
    low,high,dl,dh=bounds(m,m)
    if dl>0:a=m
    elif dh<0:b=m
    else:break
assert bounds(a,a)[2]>0 and bounds(b,b)[3]<0
low,high,*_=bounds(a,b)
def report(name,x,y):
    K=10**11
    lo=x*K//1
    hi=-((-y*K)//1)
    print(name,'in', '[%d.%011d, %d.%011d]'%(lo//K,lo%K,hi//K,hi%K))
report('H',a,b)
report('L',L_bounds(b)[0],L_bounds(a)[1])
report('Slope',2+low,2+high)
