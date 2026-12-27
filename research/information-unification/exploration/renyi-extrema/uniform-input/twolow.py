from fractions import Fraction as Q
from math import comb, log
from pathlib import Path
import runpy
logbounds=runpy.run_path(str(Path(__file__).with_name("low-check.py")))["logbounds"]
class P(dict):
    def __init__(self,a):
        super().__init__(a if isinstance(a,dict) else {(0,0):Q(a)})
    def __add__(self,b):
        p=P(self)
        for i,v in P(b).items():p[i]=p.get(i,0)+v
        return p
    __radd__=__add__
    def __neg__(self):return self*(-1)
    def __sub__(self,b):return self+-P(b)
    def __rsub__(self,b):return P(b)+-self
    def __mul__(self,b):
        p=P({})
        for (i,j),v in self.items():
            for (l,m),w in P(b).items():
                a=(i+l,j+m)
                p[a]=p.get(a,0)+v*w
        return p
    __rmul__=__mul__
    def __pow__(self,n):return (self*self**(n-1)) if n else P(1)
def check(p,H,Z):
    m=max(i for i,j in p);n=max(j for i,j in p)
    a={}
    for (i,j),v in p.items():
        w=v*H**i*Z**j
        for I in range(i,m+1):
            for J in range(j,n+1):
                a[I,J]=a.get((I,J),0)+w*comb(m-i,I-i)*comb(n-j,J-j)
    assert min(a.values())>=0 and a[m,n]>0
    print("positive polynomial",m,n)
h=P({(1,0):Q(1)})
z=P({(0,1):Q(1)})
x=h+h*h*Q(1,6)
q=1+Q('.48')*h+Q('.1')*h*h
m=(2+x)*sum(z**i*Q(1,i) for i in range(1,7))-2*z
r=z+Q('.635')*m
b=2*q+r
p=(m*q-2*r)*b**3+(2-h)*q*2*(r*b**2+r**3*Q(1,3))
check(p,Q('.75'),Q('.224'))

t=h
a=t+Q(2,5)*t*t
b=sum((-1)**(j+1)*a**j*Q(1,j) for j in range(1,13))
c=-sum(t**j*Q(1,j) for j in range(1,13))
check((1+a)*b-a-((1-t)*c+t),Q(3,8),Q(0))

def root(s,high):
    if high:l,r=1,3
    else:l,r=1e-8,1
    for _ in range(58):
        y=(l+r)/2
        if (2*(y-1)-float(s)*log(y)<.05)==high:l=y
        else:r=y
    j=int(l*10**8)
    l,r=Q(j-2,10**8),Q(j+3,10**8)
    if high:assert l>1
    else:assert 0<l<r<1
    d=Q(1,20)
    if not high:l,r=r,l
    assert 2*(l-1)-s*logbounds(l)[0]<d
    assert 2*(r-1)-s*logbounds(r)[1]>d
    return l

def ph(u):return u*logbounds(u)[0]-u+1

for i in range(48):
    h0=Q(i,64)
    s=2-Q(i+1,64)
    r=root(s,True)-1
    z=1-root(s,False)
    G=r*(r+2-s)-Q(1,20)
    # The low root was bounded above, hence z is a lower bound.
    assert 2*z>2-s
    W=Q(1,20)+(2-s)*z-z*z
    assert h0-Q(1,40)+Q(113,2)*G-Q(15,2)*W>0

for i in range(128):
    H=root(2+Q(i,128),True)
    U=root(2+Q(i+1,128),False)
    assert Q(15,2)*ph(H)+Q(113,2)*ph(U)>1
print("PASS fixed price tests")
