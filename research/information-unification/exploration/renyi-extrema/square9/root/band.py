"""Rational bounds for the three compact parameter tests in band.md.
No transcendental software is used for the proof.
"""
from fractions import Fraction as F
from functools import lru_cache

scale=10**14
def enclose(lo,hi):
    return F(int(lo*scale),scale),F(int(hi*scale)+1,scale)

@lru_cache(None)
def expbox(x):
    assert 0<=x<=52
    term=total=F(1)
    for i in range(1,190):
        term=term*x/i
        total+=term
    return enclose(total,total+term)
@lru_cache(None)
def logbox(x):
    assert 1<=x<=8
    y=(x-1)/(x+1)
    term=2*y
    s=term
    for i in range(1,65):
        term*=y*y
        s+=term/(2*i+1)
    return enclose(s,s+term*y*y/(1-y*y))

def quadratic(a,b,c,upper):
    # strict positivity on [0,upper]
    assert a>=0 and upper>=0
    if b>=0: return c
    if b+2*a*upper<=0:return c+upper*(b+a*upper)
    return c-b*b/(4*a)

def low(l,h,s,t):
    # L in [l,h], log(kr) in [s,t], r<=1
    E=expbox(s)[1]
    m=s*E/(E-1)-1
    Y=min(1,(expbox(t)[1]-1)/expbox(l)[0])
    R=min(1,expbox(t)[1]/expbox(l)[0])
    A=h-F('.9999')
    a=m-F('.015')*Y-F('1.25')*Y*(h-m)**2
    P=F('.17')*(1-R)/Y
    Q=F('.40')*max(0,2*(h-m)-F('.262')/Y)
    z=(F('.75')*P+F('.525')*Q)/(P+Q) if P+Q else F(0)
    return quadratic(P+Q+z*A,-A-z*a,a,F(5,7))

def high(l,h):
    # x in [l,h], y<=0 and t=-y<=1.25
    P=(h*logbox(h)[0]-h+1)/(h-1)**2
    p=F('.99995')*P
    b=5+logbox(h)[1]
    u=F('1.25')/(l-1) if l>1 else F(1)
    # the unconstrained minimum in this first box is below u=1
    w=logbox(l)[1]/(l-1) if l>1 else 1
    expense=F('.06')/l*(1+F('.2')*w)**2
    return min(quadratic(F('.995'),-1,p,u),
               quadratic(F('.995'),-1+p*(l-1)/b,5*p/b,u))-expense

def below(l,h):
    # .22 <= x <1 and a>=1, hproduct>=x
    def phi_low(q):
        if q==1: return F(1,2)
        return (1-q-q*logbox(1/q)[1])/(1-q)**2
    def maxs(q):
        # upper cap on (ax-x)/(1-x)
        z=logbox(1/q)[1]
        return 1+z/((1-q)*(F('5.04')-z))
    u=maxs(l)
    if h<1:u=min(u,F('2.5')*h/(1-h))
    P=F('.99996')*phi_low(h)
    sl=max(0,(F('.779')-h)/(1-h)) if h<1 else F(0)
    if sl>u: return F(1)   # infeasible by hproduct>.779
    def endpoint(s):
        val=(l+s*(1-h))*P
        cost=(F('.17')+F('.00061')/l)*s*s/(l+F('.25')*s*(1-h))
        return min(val-cost-F('.228'),val-F('1.35')*cost)
    return min(endpoint(sl),endpoint(u))

def check():
    assert __debug__
    cells=[(F('6.04'),F(52),F('.5'),F(52))]
    n=0
    minimum=F(1)
    while cells:
        l,h,s,t=cells.pop()
        if s>h: continue
        v=low(l,h,s,t)
        if v>0:
            minimum=min(minimum,v)
            n+=1
        else:
            assert h-l>F('1e-6'),(l,h,s,t,v)
            if h-l>t-s:
                m=(l+h)/2
                cells.extend([(l,m,s,t),(m,h,s,t)])
            else:
                m=(s+t)/2
                cells.extend([(l,h,s,m),(l,h,m,t)])
    print('low cells',n,'minimum certified margin >',int(minimum*10**10),'*10^-10')
    v=min(below(F(i,1000),F(i+1,1000)) for i in range(220,1000))
    assert v>0,v
    print('x<=1 cells 780, minimum certified margin >',int(v*10**10),'*10^-10')
    v=min(high(1+F(i,100),1+F(i+1,100)) for i in range(700))
    assert v>0,v
    print('high cells 700, minimum certified margin >',int(v*10**10),'*10^-10')

if __name__=='__main__': check()
