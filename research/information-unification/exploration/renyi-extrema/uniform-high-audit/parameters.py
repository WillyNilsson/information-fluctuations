"""Independent exact checks of the finite and conditional candidate ranges.
Does not invoke the C++ box or proof verifiers.
"""
import math
import subprocess
import sys
from pathlib import Path
from fractions import Fraction as Q

review = Path(__file__).resolve().parent
p = review.parent/'uniform-high'
sys.path.insert(0,str(review.parent/'all-d'))
from crossover import require, lo, hi

# Downward logarithm and deliberately shorter rational iterates.
def down(z):
    return Q(math.floor(z*10**17),10**17)
def raw(a):
    return Q(float(a)*1.e-9)
def phi_lo(x):
    return x*lo(x)-x+1
def phi_hi(x):
    return x*hi(x)-x+1

witness = {int(s[0]):int(s[1]) for line in (review.parent/'uniform-small'/'all.log').read_text().splitlines()
           if (s:=line.split()) and s[0].isdigit()}
for name,last,start,pmin,loss,short in [
        ('finite',219,0,'-1.11','1.12',21),('low',69,2,'-2.11','4.44',11),
        ('moderate',49,raw(2400000000),'-3.51','5.95',11)]:
    rows = subprocess.check_output([sys.executable,'-B',p/('build-'+name+'.py')],text=True).splitlines()
    log = iter(rows)
    margins = []
    count = 0
    for i in range(7,last+1):
        k,Knum,n,slope,*extra = map(int,next(log).split())
        require(i==k and Knum==witness[i] and 5<=n<1000)
        K = Q(Knum,10**9)
        c = K/(k+1)
        theta = raw(slope)
        require(Q('3.9')<=K<41 and c>Q('.18') and 0<theta<Q('1.7'))
        if name=='moderate':
            require(len(extra)==1)
            gap=raw(extra[0])
            require(0<=gap<Q('.10') and c-gap>0 and (c-gap)+k*(c+gap/k)==K)
            require((k+1)**2<3*K*phi_lo(k+2))
        else:
            require(not extra)
        data = [list(map(raw,map(int,next(log).split()))) for _ in range(n)]
        count+=len(data)
        M = data[-1][0]
        require(120<=M<1310 and data[0][0]==start)
        require(all(a[0]<b[0] for a,b in zip(data,data[1:])))
        if name=='finite':
            require(data[0][-1]==0 and data[0][1]<=Q('2.01') and any(v[0]==2 for v in data))
        for t,*pv,beta in data:
            require(len(pv)==1+(name=='moderate') and 0<=beta<=Q('.15001'))
            require(all(Q(pmin)<=v<=theta*M+Q('.0001') for v in pv))
        h=b=1
        for _ in range(20):
            h=down(lo(M*h)-1)
            b=down(lo(M*b)/2)
        require(h>1 and b>2)
        q=theta+Q('.15001')+Q(loss)/M
        d=q+1+Q(short)/M
        m=min(c*h-1-q,4*Q('.85')*c*b*(b-1)-d*d,2*c*h-d)
        require(m>0)
        margins.append(m)
    require(next(log,None) is None)
    print(name,last-6,'integer dimensions,',count,'nodes. Minimum slack across three ray tests',f'{float(min(margins)):.8g}')
require(Q(2.4)<=raw(2400000000)<Q(2.4375))
require(Q(1.4000001)>Q('1.4') and hi('2.718')<1<lo('2.719'))
require(Q('1.719')*Q('1.4')<Q('2.42'))
require(Q('1.72')*Q('3.9')/Q('2.9')<Q('2.32'))
# Independent rational upper witnesses for the inverse low switch.
for l0,b0 in [(.2,1.4000001),(.45,1.),(.5,.92),(.6,.74),(.7,.46)]:
    l,b=Q(l0),Q(b0)
    a,d=Q(0),Q(1)
    for _ in range(34):
        z=(a+d)/2
        if phi_lo(1-z)>phi_hi(1+z+l):
            d=z
        else:
            a=z
    require(d<1 and (2*d+l)/(-lo(1-d))>b)
    print('switch',l0,'lower multiplier bound',f'{float((2*d+l)/(-lo(1-d))):.8g}', '>',b0)
H=Q('1.86')
require(phi_lo(H)>max(phi_hi(2-H+Q(.2)),phi_hi(Q('.35'))))
require((H-1+Q('.65'))/hi(H)>raw(2400000000))
# F(lambda,t) monotonicity check in the minimum-price argument.
d,e=Q('1.41421'),Q('1.41422')
require(d*d<2<e*e)
require(hi(4*(2+e)*e/Q('.64'))<2+d)
require(hi(Q(27)/Q('1.35'))<3 and hi(Q(64)/Q('1.18'))<4)
require(Q('1.5')**2-Q('.64')*Q('1.5')-Q('1.18')>0)
# All-high tiny-price estimates.
require(3*Q(1,2**14)<Q('.01354')**2)
require(Q('.754')*(1+Q('.01361')/4)<Q('.76'))
require(Q('.01354')*(1+Q('.01361')/4)<Q('.014'))
require(1/(1+Q('.98')/3)<Q('.754'))
require(1-Q('.98')+(Q('.98')-Q('1.04')*Q('.98')**2)/3>0)
print('Independent checks pass. Displayed decimal values are rounded.')

