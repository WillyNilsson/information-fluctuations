from pathlib import Path
import sys,json
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'test3'))
from verify import *
assert __debug__
delta=I(2).ln()-C
assert ((I('.5')/a)**50).h<D('1.5')
assert (I('.5')*((I('.5033')/I('.4967')).ln()/(I('.5033')/a).ln())**2).h<(1-er).l
@lru_cache(None)
def terms(x,s):
    if x==0 or x==1:return I(0),I(0)
    z=I(x)
    l=z.ln()
    return -z*l,z-((I(s)+1)*l).exp()
count=0
def check(l,h,s,t,plane):
    global count
    u,v,d1,d0=map(I,plane)
    assert abs(u.l)<100 and abs(v.l)<100
    for p0 in (l,h):
        p=I(p0);q1=1-p
        support=u*p*(delta-(2*p).ln())+v*q1*(delta-(2*q1).ln())+d1*p+d0*q1
        values=[(p,q1/p),(-(1-er),q1/a),(-er*b,q1*b/a),(-er*(1-b),q1*(1-b)/q)]
        F=q1;Fp=I(0)
        for coeff,base in values:
            logx=base.ln()
            term=coeff*(I(s)*logx).exp()
            F=F+term;Fp=Fp+term*logx
        assert (support-F).l>0 and (support-F-Fp*(I(t)-s)).l>0,(l,h,s,t,support.l,F.h)
    xi=(I(s)*((1-I(h))/I(h)).ln()).exp()
    @lru_cache(None)
    def val(x):
        assert I(x).l.as_tuple().exponent >= -53
        cp,H=terms(x,s)
        cq,G=terms(1-x,s)
        return (xi*H+G-u*cp-v*cq-d1*I(x)-d0*I(1-x)).l
    def visit(x,y):
        global count
        count+=1
        g=min(val(x),val(y))
        assert g>0,(x,g,l,h,s,t,plane)
        w=I(y)-x
        e=I(0)
        if u.h>0:e=e+u*(w*w/(8*I(x)) if x else w)
        if v.h>0:e=e+v*(w*w/(8*(1-I(y))) if y<1 else w)
        if g>e.h:return
        m=(x+y)/2
        assert x<m<y
        visit(x,m);visit(m,y)
    visit(D(0),D(1))
data=json.load(open(Path(__file__).with_name('data.json')),parse_float=D,parse_int=D)
p=D('.4967');t0=D('26.307735');t1=data[0][3]
for l,h,s,t,plane in data:
    assert l==p<h<=D('.49995') and t0==s<t==t1
    check(l,h,s,t,plane)
    p=h
    if p==D('.49995'):
        p=D('.4967');t0=t1
        t1=min(D(50),t0+D('.5'))
assert p==D('.4967') and t0==D('26.31')
print('PASS',len(data),'support planes',count,'nodes')
