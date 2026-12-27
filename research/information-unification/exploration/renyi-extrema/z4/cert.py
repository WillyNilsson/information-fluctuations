"""Directed boxes for the Z test. Run with Python 3, assertions enabled."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'test3'))
from verify import *
p0=I('.498')
q0=1-p0
x=a/p0
y=a/q0
c=a*(1-b)/q
prove('far value',1-er+er*(1-b)*c**55-p0*x**55-q0*y**55,'.004','.005')
prove('far slope',er*(1-b)*(c**55)*c.ln()-p0*(x**55)*x.ln()-q0*(y**55)*y.ln(),'.001','.002')
assert c.h<y.l and y.h<x.l
assert (hp+(p0/a).ln()).h<D('.97')
assert (wp+(1-b)/d*(p0/a).ln()).h<D('1.21')
assert ((p0/q0)**200).h<D('.202')
assert ((1-b)**200).h<D('.55')
def cmin(t):
    vals=[]
    for i in range(20):
        gap=(p0-a)*Box(D(i)/20,D(i+1)/20)
        R=(t*((a+gap)/(q-gap)).ln()).exp()
        y=gap/q
        H=1-(t-1)*y/2+(t-1)*(t-2)*y*y/6
        res=(1-er)/a*(1+(t-1)*gap/(2*a))-R*(t*lu).exp()*er/q*H-1/(t*(1-b))-(1/t+R*((t+1)*lu).exp())*I('.97')/d
        vals.append((res/I('1.21')).l)
    return I(min(vals))
from functools import lru_cache
@lru_cache(None)
def terms(z):
    x=I(z)
    return (x*(x/b).ln()-x+b, (1-x)*((1-x)/(1-b)).ln()+x-b,
            x.ln(), ((1-x)/(1-b)).ln())
lb=b.ln()
lr=(p0/q0).ln()
lu=(1-b).ln()
count=0
def check(l,h):
    global count
    t=Box(l,h)
    T=t+1
    rho=(t*lr).exp()
    bt=(t*lb).exp()
    u=rho*(T*lu).exp()
    Bp=(1-b*bt-T*(1-b)*bt)/d
    beta=Bp+t*u/d
    K=t*cmin(t)
    k=beta+K*(1-b)/d
    if K.l<=0 or k.l<=0:return False
    r=I('.0038')
    if (k/r-K/(1-r)-t*T*(((t-1)*r.ln()).exp()+rho)).l<=0:return False
    if ((1-(T*I('.97').ln()).exp())/I('.03')-T*bt+beta*lb+T*u/(1-b)-rho*(t*I('.03').ln()).exp()).l<=0:return False
    cache={}
    def point(z):
        if z not in cache:
            dh,dg,lz,ll=terms(z)
            value=k*dh-K*dg-(T*lz).exp()+b*bt+T*bt*(I(z)-b)-u*((T*ll).exp()-1+T*(I(z)-b)/(1-b))
            cache[z]=value.l
        return cache[z]
    def cover(x,y):
        global count
        count+=1
        p=min(point(x),point(y))
        if p<=0:return False
        if (k*(I(y)-x)**2/(8*I(x))).h<p:return True
        m=(x+y)/2
        return cover(x,m) and cover(m,y)
    return cover(D('.0038'),D('.97'))
def prove_range(l,h):
    if check(l,h):return 1
    assert h-l>D('1e-6'),(l,h)
    m=(l+h)/2
    return prove_range(l,m)+prove_range(m,h)
print('certified t boxes',prove_range(D(55),D(200)),'z boxes visited',count)
