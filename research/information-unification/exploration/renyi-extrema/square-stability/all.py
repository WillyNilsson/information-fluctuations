"""Verify separation of global and local symmetry for n=2,...,1023.
Only proposal generation uses floats. All acceptance tests use rational arithmetic.
"""
from fractions import Fraction as Q
from search import choose
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
S=10**30
def small(x):
    assert 1<=x<=2
    z=(x-1)/(x+1)
    # Downward fixed-point Horner evaluation and exact geometric tail.
    a=0
    z2=z*z
    for j in reversed(range(32)):
        a=2*S//(2*j+1)+a*z2.numerator//z2.denominator
    lo=Q(a*z.numerator//z.denominator,S)
    # Each Horner step loses <2 units with ratio <=1/9, then x z and floor.
    # Omitted tail <= 2*(1/3)^65/(65*(1-1/9)).
    return lo,lo+Q(4,S)
two=small(Q(2))
def ln(x,i):
    x=Q(x)
    assert x>0 and i in (0,1)
    if x<1:return -ln(1/x,1-i)
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**k:k-=1
    assert k>=0
    return k*two[i]+small(x/2**k)[i]
def div(x,p,i):
    return x*ln(x/p,i)+(1-x)*ln((1-x)/(1-p),i)
def verify(n):
    d=n+1
    _,h,*params=choose(n)
    h=Q(str(h))
    assert h>1
    amin,amax=(h-1)/ln(h,1),(h-1)/ln(h,0)
    bmax,fmin=h-amin,amin-1
    assert h-amax>amax-1>0 and fmin>0
    gmin=amin**2/h-1
    neg=n*bmax-h*fmin
    assert gmin>0 and neg<0 and gmin*neg+(n*n-1)*(bmax-fmin)**2/(4*fmin)<0
    v=h/(n+h)
    lo,hi=(div(v,Q(1,d),i) for i in [0,1])
    assert 0<lo<=hi
    sym=d*(h*h+n)/(h+n)**2
    if not params:
        assert hi<ln(n,0)
        return 'erasure',1+(n-1)*lo/ln(n,1)-sym
    z,y,x,t=map(lambda a:Q(str(a)),params)
    radius=Q(1,10**13)
    xl,xu=x-radius,x+radius
    tl,tu=t-radius,t+radius
    assert 0<y<z<xl<xu<1 and Q(1,n)<tl<tu<1
    def cost(u,i):return div(y,z,i)+(1-y)*div(u,Q(1,n),i)
    assert div(xl,z,1)<lo and div(xu,z,0)>hi
    assert cost(tl,1)<lo and cost(tu,0)>hi
    pl,pu=(z-y)/(xu-y),(z-y)/(xl-y)
    left=xl**2/z+(1-xu)**2/(1-z)
    right=y**2/z+n*(1-y)**2/(1-z)*(tl**2+(1-tu)**2/(n-1))
    return 'block',pl*left+(1-pu)*right-sym
if __name__=='__main__':
    gaps={}
    for n in range(2,1024):
        kind,gap=verify(n)
        assert gap>Q(1,10**7),n
        gaps.setdefault(kind,[]).append((gap,n))
    for k,data in gaps.items():
        g,n=min(data)
        print(k,len(data),'minimum certified gap exceeds',g*10**12//1,'* 10^-12 at n =',n)
    print('PASS 1022 dimensions d=3..1024')
