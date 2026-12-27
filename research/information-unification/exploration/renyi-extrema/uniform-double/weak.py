"""Two exact bivariate Bernstein tests on 0<=x<=1, 0<=b<=1/2."""
from fractions import Fraction as Q
from math import comb

class P:
    def __init__(self,a):
        self.c=a if isinstance(a,dict) else {(0,0):Q(a)}
    def __add__(self,o):
        c=self.c.copy()
        for ij,v in poly(o).c.items():
            c[ij]=c.get(ij,Q(0))+v
        return P(c)
    __radd__=__add__
    def __neg__(self):
        return P({ij:-v for ij,v in self.c.items()})
    def __sub__(self,o):
        return self+(-o)
    def __rsub__(self,o):
        return o+(-self)
    def __mul__(self,o):
        c={}
        for (i,j),v in self.c.items():
            for (p,q),u in poly(o).c.items():
                k=(i+p,j+q)
                c[k]=c.get(k,Q(0))+v*u
        return P(c)
    __rmul__=__mul__
    def __pow__(self,n):
        out=P(1)
        for _ in range(n):
            out=out*self
        return out
    def __truediv__(self,d):
        return self*Q(1,d)
def poly(a):
    return a if isinstance(a,P) else P(a)

def check(name,F,xpow,bpow):
    # First remove the indicated vanishing factors, then set b=y/2.
    c={(i-xpow,j-bpow):v/2**(j-bpow) for (i,j),v in F.c.items() if v}
    if not all(i>=0 and j>=0 for i,j in c):
        raise ValueError('indicated factor does not divide')
    m=max(i for i,j in c)
    n=max(j for i,j in c)
    for elevation in range(10):
        M=m+elevation
        N=n+elevation
        bound=min(sum(v*Q(comb(k,i),comb(M,i))*Q(comb(l,j),comb(N,j))
                      for (i,j),v in c.items() if i<=k and j<=l)
                  for k in range(M+1) for l in range(N+1))
        if bound>0:
            print(f'PASS {name}, degree ({M},{N}), min coefficient {bound}')
            return
    raise ValueError('Bernstein test failed')

x=P({(1,0):Q(1)})
b=P({(0,1):Q(1)})
r=b*x
t=1+x/2
D=1-b/4-7*b**2/10
T=1+r/2
B=1+2*x*D/5
# E is ((2+x)(r-r^2/2+r^3/3-r^4/4+r^5/5)-2r)/(xr).
E=1+(2+x)*b*(-Q(1,2)+r/3-r**2/4+r**3/5)
check('weak balance',D*(1-16*b*D/25)-(1+2*r*D/5)*E,0,1)
check('weak contact',12*t**4*(t-r*B)
      -B**2*(2*B*T-t*(x-r))*T*(6*t**2-3*t*r*B-r**2*B**2),1,0)
