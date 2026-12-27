"""Outward Decimal enclosures. Uses Decimal's correctly rounded ln and exp."""
from decimal import Decimal as D, getcontext
getcontext().prec=55
def I(x):return x if isinstance(x,Box) else Box(D(x),D(x))
class Box:
    def __init__(self,l,h):
        self.l=l;self.h=h
        assert l<=h
    def __neg__(self):return Box(-self.h,-self.l)
    def __add__(self,b):
        b=I(b)
        return Box((self.l+b.l).next_minus(),(self.h+b.h).next_plus())
    __radd__=__add__
    def __sub__(self,b):return self+-I(b)
    def __rsub__(self,b):return I(b)+-self
    def __mul__(self,b):
        b=I(b)
        pts=[x*y for x in (self.l,self.h) for y in (b.l,b.h)]
        return Box(min(pts).next_minus(),max(pts).next_plus())
    __rmul__=__mul__
    def __truediv__(self,b):
        b=I(b)
        assert b.l>0
        return self*Box((1/b.h).next_minus(),(1/b.l).next_plus())
    def __rtruediv__(self,b):return I(b)/self
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        x=I(1)
        for _ in range(n): x=x*self
        return x
    def ln(self):
        assert self.l>0
        return Box(self.l.ln().next_minus(),self.h.ln().next_plus())
    def exp(self):return Box(self.l.exp().next_minus(),self.h.exp().next_plus())
def prove(label,x,lo,hi):
    assert D(lo)<x.l and x.h<D(hi),(label,x.l,x.h)
    print(label,lo,hi)
t=14; E=1/I(320);s=I(320).ln()/319
N=1+(1-E)*(-s).exp()
b=E*(-s).exp(); a=(-s).exp()/N; q=1-a; C=N.ln()
er=1/N; rho=(a/q)**t; d=-b.ln()-1+b
hp=1+C+a.ln()+b*b.ln()/(1-b)
wp=1+(1-b)*hp/d
A=(1-er)+er*(b**(t+1)+rho*(1-b)**(t+1))
beta=(1-b**(t+1)-(t+1)*(1-b)*b**t+rho*t*(1-b)**(t+1))/d
Ap=(1-b**(t+1)-rho*(1-b)**(t+1))/(1-b)+beta*hp+t*rho/(a*q)*er*(1-b)**(t+1)
K=(t*A/a-Ap)/wp
k=beta+K*(1-b)/d
def R(z):
    dh=z*(z/b).ln()-z+b
    dg=(1-z)*((1-z)/(1-b)).ln()+z-b
    dp=z**(t+1)-b**(t+1)-(t+1)*b**t*(z-b)
    dq=(1-z)**(t+1)-(1-b)**(t+1)+(t+1)*(1-b)**t*(z-b)
    return k*dh-dp-rho*dq-K*dg
def slope(z):
    return k*(z/b).ln()+K*((1-z)/(1-b)).ln()-(t+1)*(z**t-b**t-rho*((1-z)**t-(1-b)**t))
def bend(z):
    return k/z-K/(1-z)-t*(t+1)*(z**(t-1)+rho*(1-z)**(t-1))
prove('C',C,'.68259','.68260')
prove('b',b,'.00306','.00307')
prove('a',a,'.49','.50')
prove('W prime',wp,'1','2')
prove('K',K,'.398','.399')
prove('beta total',k,'1','6')
prove('R curvature at b',bend(b),'100','2000')
prove('R slope 0.29',slope(I('.29')),'-.1','0')
prove('R slope 0.30',slope(I('.30')),'0','.001')
prove('R value 0.30',R(I('.30')),'.045','.046')
prove('R curvature whole interval',bend(Box(D('.29'),D('.30'))),'1','12')
gain=1-(1-1/I(2**t))*(I(2).ln()-C)/I(2).ln()-A/(2*a)**t
prove('BEC gain, normalized',gain,'.000482','.000483')
