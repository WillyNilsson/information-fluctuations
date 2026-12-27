"""Directed bounds at the fixed capacity. Python 3, assertions required."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'test3'))
from verify import *
assert __debug__
def box(l,h):return Box(D(l),D(h))
t=box('26.307735','26.31');T=1+t
L=I(2).ln()
delta=L-C
assert delta.h<D('.01056')
def power(x,y):return (x.ln()*y).exp()
def terms(w):
    y=1-w
    H=-w*w.ln()-y*y.ln()
    J=-w*w.ln()+y*y.ln()
    F=1-power(w,T)-power(y,T)
    G=1-2*w+power(w,T)-power(y,T)
    s=(1-power(I('.5'),t)-F)/(L-H) if w.h<D('.001') else None
    return H,J,F,G,s
def tang(w):
    H,J,F,G,s=terms(w)
    return T*(power(1-w,t)-power(w,t))-s*((1-w)/w).ln()
assert tang(I('5e-9')).h<0<tang(I('7e-9')).l
z=box('5e-9','7e-9')
Hz,Jz,Fz,Gz,alpha=terms(z)
bj=Jz/(1-2*z);bg=Gz/(1-2*z)
assert alpha.l>D('1.4426') and alpha.h<D('1.44270')
assert bj.l>0 and bj.h<D('2e-7') and bg.l>0 and bg.h<D('3e-7')
assert Hz.h<delta.l
def zder(t):
    return sum(coef*power(base,t)*base.ln() for coef,base in
        [(1-er,1/(2*a)),(er*b,b/(2*a)),(er*(1-b),(1-b)/(2*q))])
prove('normalized Z derivative',zder(t),'.0005','.0006')
def zval(t):
    return sum(coef*power(base,t) for coef,base in
        [(1-er,1/(2*a)),(er*b,b/(2*a)),(er*(1-b),(1-b)/(2*q))])
def chord(t):
    T=t+1
    z0=I('5e-9')
    z1=I('7e-9')
    for _ in range(84):
        w=(z0+z1)/2
        y=1-w
        H=-w*w.ln()-y*y.ln()
        f=1-power(w,T)-power(y,T)
        test=T*(power(y,t)-power(w,t))-(1-power(I('.5'),t)-f)/(L-H)*(y/w).ln()
        if test.h<0:z0=w
        else:
            assert test.l>0
            z1=w
    w=Box(z0.l,z1.h)
    y=1-w
    H=-w*w.ln()-y*y.ln()
    return C/(L-H)*(power(w,T)+power(y,T))+(1-C/(L-H))*power(I('.5'),t)
for tt in ['26.30773513','26.30773514']:
    v=chord(I(tt))-zval(I(tt))
    assert (v.l>0 if tt.endswith('13') else v.h<0)
    print(tt,v.l,v.h)
lo,hi=D('26.30773513'),D('26.30773514')
for _ in range(48):
    tt=(lo+hi)/2
    v=chord(I(tt))-zval(I(tt))
    if v.l>0:lo=tt
    else:
        assert v.h<0
        hi=tt
print('Certified alpha bounds',(1+lo).next_minus(),(1+hi).next_plus())
print('Z smaller prior',a.l,a.h)

count=0
def check(l,h):
    global count
    w=Box(l,h)
    H,J,F,G,s=terms(w)
    # Q(0)>=0, so Q >= F-alpha H
    linear=900*(J-bj*(1-2*w))+box(26,27)*(G-bg*(1-2*w))
    if (4*(15+47000*H)*(F-alpha*H)-linear**2).l>0 or (F-alpha*H).l>(D('.0001')*max(abs(linear.l),abs(linear.h))).next_plus():
        count+=1
        return
    assert h-l>D('1e-14'),(l,h)
    m=(l+h)/2
    check(l,m);check(m,h)
check(D('.0000001'),D('.49'))
print('PASS',count,'posterior intervals')
