"""Rational endpoint checks for fifteen.md, including the off-center guard."""
from fractions import Fraction as Q
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'all-d'))
from crossover import lo,hi,require
from functools import lru_cache

@lru_cache(maxsize=None)
def em(x):
    require(x>=0)
    v=p=Q(1)
    for k in range(1,65):
        p=p*x/k
        v+=p
    return 1/v

L=Q(15)
nu=em(L)
B=(1-nu**2)/(L*nu)
require(nu<Q('3.06e-7') and B>217900 and B/L**2>960)
require(Q('1.001')*L*nu<Q('5e-6'))
Z=L-3*hi(L)-Q('.001')
V=Z+lo(Z/2)
require(Z>6 and V>Q('.5405')*L)
require(Q('.27')**2*L-Q('.27')>Q('.823'))
require((1+4*Q('1.011')*L)<(V+Q('.75')-1)**2)
require(4*Q('1.011')*L+1<(Q('.592')*L-1)**2)
require(Q('1.01')*Q('2.03')**2*L/V**2<Q('.96'))
require(Q('1.011')**2*(1+2/lo(2))**3*L**3/B<Q('.96'))
require(Q('1.071')**2*Q('2.59')**2*8*L**3/B<Q('.96'))
require((Q('2.001')*101/299)**2*101*L**3/B<Q('.96'))
a=Q('7.3')
boxes=0
while a<300:
    b=min(a*Q('1.05'),Q(300))
    require((Q('2.001')*(2/lo(a)+1/(a-1)))**2*(1+2*(b-1)/lo(b))*L**3/B<Q('.96'))
    boxes+=1
    a=b
require(Q('.85')*Q('.8')*4*L/(2*L+1)>(Q(7,6))**2*Q('.96'))
require(Q('2.07')*L*(B/L**2+1)/(B/7-2)<1)
require(Q('2.07')*L*(B/L**2+1)/(B-2)<Q('.15'))
require(Q('.49')*Q('.8')*4*B/(2*L+1)>(Q('.49')+L/2)**2)
require(hi(Q('7.3'))<2 and lo(Q('7.4'))>2)
require(1-1/(2*Q('.27')*L)>Q('.875'))
require(Q('.875')/Q('1.00001')>Q('.87'))
require((Q('1.802')*L**3/B)/(1+2*lo(L))<Q('.005'))
require(Q('1.802')*L/B<Q('.003')/2 and Q('1.802')*L**2/B<Q('.875')*Q('.003'))
require(Q('.12')*(10*lo(10)-9)-10*Q('1.001')*L*nu>1)
for x,g in [(Q('.1'),Q('.0004')),(Q('.5'),Q('.01'))]:
    require(Q('.12')*x*x/(2*(1+x/L))-x*L/B>g)
    require(Q('.12')*(1-x/L)*Q('.875')*L*Q('.1')**2-x*L/B>g)
require((1+2*hi(L))/L<Q('.428') and -lo(1-Q('1.12')*Q('.428'))<Q('1.6')*Q('.428'))
require(lo(1-Q('1.1')/L)>Q('-.08'))
require((Q('1.12')+L*nu+Q('.9')*L**3/B)*(1+L**2/(Q('.16')*B))<Q('1.15'))
require(Q('1.15')*(1-lo(Q('.9')))<Q('1.28'))
require(Q('1.15')/(1-Q('1.28')/L)<Q('1.35'))
require(Q('.8')/Q('1.15')*(1-Q('1.15')*Q('.428'))>Q('.35'))
require(Q('1.005')*(Q('1.15')*Q('.428')/Q('.6')+Q('.005')*(1-lo(Q('.005'))))<1)
require(hi(10)<Q('2.31'))
require(Q('1.101')**2/(L-Q('1.101'))<Q('.091') and Q('1.21')**2/(L+Q('1.21'))<Q('.091'))
require(lo(Q('2.7'))>Q('.96'))

def penalty(h):
    x=-hi(1-h)-h
    return max(0,x)/(1+max(0,x)/15)
require(Q('.35')*penalty(Q('.4'))>Q('1.005')*Q('.005')*(1-lo(Q('.005'))))
require(em(Q('.9999')*L*Q('.98')/Q('1.28'))*L**2<Q('.01'))
require(em(Q('.98')*(L-Q('.75')))*L**2<Q('.0004'))
for a,b in [('.02','.2'),('.2','.4'),('.4','.6'),('.6','.75'),('.75','.85'),('.85','.91'),('.91','.95'),('.95','.96'),('.96','1')]:
    require(em(Q('.9999')*L*(1-Q(b))/Q('1.28'))<Q('.8')/Q('1.35')*penalty(Q(a)))

def certify(a,b,c,d,dep=0):
    m=1-em(Q('13')*a*(1-d))+Q('.35')*penalty(c)-Q('1.005')*b*(1-lo(b))
    if m>0:return 1
    require(dep<32)
    if (b-a)/a>d-c:
        h=(a+b)/2
        return certify(a,h,c,d,dep+1)+certify(h,b,c,d,dep+1)
    h=(c+d)/2
    return certify(a,b,c,h,dep+1)+certify(a,b,h,d,dep+1)

print('Small-row intervals:',boxes)
print('Off-center guard:',certify(Q('.005'),Q('.9'),Q(0),Q(1)),'closed rectangles.')
require((1-Q('.1')/L)*(L-Q('.2')-2*hi(1+Q('.1')/L)-Q('.001'))>L-Q('.32'))
require((1-Q('.1')/L)**2-(1+Q('.1')/L)/L>Q('.91'))
require(lo(Q('1.38'))>Q('.32'))
require(Q('1.38')/(2*Q('.91')*(1-2/B))<Q('.78'))
require(4*em(Q(2))/(1-2/B)<Q('.542'))
require(Q('.8')*Q('.91')>Q('.542')+1/L)
require(100*L*L*Q('1.38')*nu<Q('.01'))
print('All rational checks passed.')
