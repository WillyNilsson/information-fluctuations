"""Rational endpoint tests for the pressure lemma in boundary.md.

No imports beyond the standard library. The predicate of each finite box
uses only rational arithmetic and exponentials with geometric remainder.
"""
from functools import lru_cache
from fractions import Fraction as F


def need(predicate):
    if not predicate:
        raise ArithmeticError('strict comparison failed')


def dec(s):
    return F(str(s))


@lru_cache(maxsize=8192)
def ep(x):
    """Enclose exp(x) from below and above, reducing x into [0,1]."""
    x=F(x)
    if x < 0:
        l,u=ep(-x)
        return 1/u,1/l
    m=0
    while x>1:
        x/=2
        m+=1
    term=l=F(1)
    for k in range(1,21):
        term*=x/k
        l+=term
    u=l+term*x/21/(1-x/22)
    for _ in range(m):
        l=l*l
        u=u*u
        l=(l*scale//1)/scale
        u=-((-u*scale)//1)/scale
    return (l*scale//1)/scale,-((-u*scale)//1)/scale


scale=F(10**16)


def lo(x):
    return ep(x)[0]


def up(x):
    return ep(x)[1]


def down(x):
    return (x*scale//1)/scale


def above(x):
    return -((-x*scale)//1)/scale


K=F(14,5)


def box(c,d,z,y,level=0):
    """Adaptive subdivision of C in [c,d], log(1/l) in [z,y]."""
    a=up(-c)
    m=1+K/c
    V=(1-up(-z))*lo(down((1-a)*(c+z)/(up(y)-1)))
    D=z-a*(c+y)
    T=(d+y)/(V+m-2*a)
    if T+1 < lo(down(D-(m-1)*T)):
        return 1,level
    need(level<28)
    if d-c>dec(.8)*c*(y-z):
        h=(c+d)/2
        x1,l1=box(c,h,z,y,level+1)
        x2,l2=box(h,d,z,y,level+1)
    else:
        h=(z+y)/2
        x1,l1=box(c,d,z,h,level+1)
        x2,l2=box(c,d,h,y,level+1)
    return x1+x2,max(l1,l2)


def main():
    c=F(11,2)
    a=up(-c)
    need(a<dec(.0041))
    need(up(1)-1<dec(1.72) and 1-up(-1)>dec(.63))
    need(1+K/c<dec(1.51))
    need((c+1)*a<dec(.03))
    need(dec(1.51)*(c+1) <
         dec(.97)*dec(.63)*lo(dec(.995)*(c+1)/dec(1.72)))
    need(1+dec(1.01)*c<lo(dec(.35)*c))
    need(dec(.35)+K*dec(1.01)/c<dec(.99))
    need(1+dec(1.01)*40 < lo(dec(.99)*7-K*dec(1.01)))
    need(80*up(-40)<dec(.001))
    need(1+dec(1.01)*40 < lo(F(40,3)-dec(.001)-K*dec(1.01)))
    need(up(-1)<dec(.368) and 3*up(-dec(.999)*3)<dec(.151))
    need(dec(.632)*lo(dec(.999)*3)+dec(.999)>dec(13.6))
    need((dec(.368)+dec(.151))*up(dec(.001)+dec(3.734)/dec(13.6))<1)
    for j in range(300):
        s,t=F(j,100),F(j+1,100)
        A=41*lo(dec(.999)*s)/(41+t)+dec(.999)
        need((t/(41+t)+t/A)*up(above(dec(.001)+dec(3.734)/A)) < 1)
    print('tail tests and 300 large-capacity intervals passed')
    count,depth=box(c,F(40),F(1),F(7))
    print(count,'rational boxes, deepest subdivision',depth)


if __name__=='__main__':
    main()
