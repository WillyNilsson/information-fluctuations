"""Directed interval checks. All operations on fractions. No floating-point tests."""
from fractions import Fraction as Q
from functools import lru_cache
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "all-d"))
from crossover import lo, hi, require
D = 10**7
def dn(x):
    return Q(int(x*D//1),D)
def up(x):
    return -dn(-x)
@lru_cache(None)
def expm(x):
    # Upper and lower bounds on exp(-x) by raising intervals for exp(x/16).
    require(0<=x<=16)
    t = x/16
    v = Q(1)
    for i in range(10,0,-1):
        v = 1+t*v/i
    return dn((1/(v+Q(1,30000000)))**16),up((1/v)**16)
def expup(x):
    return expm(Q(int(10000*x),10000))[1]
def box(w,W,r,R,slack):
    # log Hmin in [w,W], ratio Hmax/Hmin in [r,R]
    a=expup(w)
    z=w+dn(lo(r))
    Z=W+up(hi(R))
    S=Q('.35')
    b=Q(0)
    for _ in range(8):
        s=up((R-b)/(z-1))
        l=dn(1-1/(w-1)-2*a+(1+1/(Z-1))*b)
        t=dn(l/s)
        require(t>=1 and l>Q('.7'))
        u=expup(t)
        delta=up((1+t)*u)
        S=min(S,up(1/((1-u)*(w-1))))
        if expm(W)[0]*420*(1-u)>R: return 'balance',0
        if r*(1+dn(lo(r))/(W-1))>Q('1.30')*(1+S*delta/(1-S)):return 'ratio',0
        if slack:
            c=dn(1-S/(1-S)*t*u*(Z-1+u))
            if c<=0:continue
            f=dn((c*(r-a)-2*a*(Z-1+u)*(Z-1))/(Z-1+c))
            b=max(b,dn((1-delta)*((1-u)*f-a)))
        else:
            b=max(b,dn((1-delta)*Q('.99')/W))
    if t<3:return 'fail t',t
    g=1-2*u*t*a/l
    A=up(1/(2-1/(w-1)))
    fp=up(t*u/((1-u)*g))
    hs=up(A*Z-1+t**2*u*a/(g*l))
    if A+fp>=1:return 'fail den',A+fp
    dl=up(hs/(1-A-fp))
    dh=up(A*(dl+Z))
    loss=fp*dl+(Z-1+u)*S/(1-S)*t**2*u/g
    if slack:
        loss+=(2*a+S/(1-S)*t*u*s)*(dh+2*t**2*u*a*(dl+t)/(g*l*l))
    return 'contract' if loss<1 else 'fail contraction',up(loss)

def main():
    for slack in (False,True):
        counts={}
        peak=(0,)
        failed=[]
        for i in range(509,1200,5):
            for j in range(100,200,2):
                typ,u=box(Q(i,100),Q(i+5,100),Q(j,100),Q(j+2,100),slack)
                counts[typ]=counts.get(typ,0)+1
                if typ=='contract':peak=max(peak,(u,i,j))
                if typ.startswith('fail'):failed.append((u,i,j))
        print('slack',slack,counts,'peak',peak,'fails',sorted(failed,reverse=True)[:5],flush=True)

        require(not failed and sum(counts.values())==6950)
        require(peak[0]<Q('.832120' if slack else '.705659'))
    print('PASS: all 13,900 boxes excluded or contracted.')

if __name__=='__main__':main()
