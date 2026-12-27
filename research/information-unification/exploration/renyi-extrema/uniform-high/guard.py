"""Rational checks for the normalized all-high proof. Single process."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'all-d'))
from crossover import Q,lo,hi,require
from functools import lru_cache

@lru_cache(maxsize=None)
def em(x):
    require(x>=0)
    v=p=Q(1)
    for k in range(1,65):
        p=p*x/k
        v+=p
    return 1/v

L=Q(20)
nu=em(L)
B=(1-nu**2)/(L*nu)
require(nu<Q('2.07e-9') and B>24000000 and B/L**2>60000)
require(Q('1.001')*L*nu<Q('5e-8'))
require(Q('1.01')*Q('2.03')**2*L/(L-3*hi(L)-Q('.001'))**2<Q('.86'))
require(10**2*8*L**3/B<Q('.86') and Q('2.32')**2*101*L**3/B<Q('.86'))
require(Q('.89')*Q('.8')*4*L/(2*L+1)>Q('1.25')**2*Q('.86'))
require(Q('2.01')*L*(B/L**2+1)/(B/5-2)<Q('.51'))
require(Q('2.01')*L*(B/L**2+1)/(B-2)<Q('.11'))
require(Q('4.61')*L*8/(B-2)<Q('.11'))
require(hi(2)<Q('.694') and hi(Q('2.718'))<1 and lo(Q('2.719'))>1)
require(hi(Q('7.3'))<2 and lo(Q('7.4'))>2)
Z=L-3*hi(L)-Q('.001')
require(Z>11 and Z+lo(Z/2)>Q('.63')*L)
require(Q('.31')**2*L-Q('.31')>Q('1.6'))
require(1-1/(2*Q('.31')*L)>Q('.919'))
require(Q('.919')*Q('.88')>Q('.8')*Q('1.00001'))
require(Q('1.802')*L**3/B+Q('1.001')*L*nu<Q('.001'))
require(Q('1.802')*L/B<Q('.0001')/2 and Q('1.802')*L**2/B<Q('.919')*Q('.0001'))
require(Q('.12')*(Q('.1')**2/(2*Q('1.005')))-10*Q('1.001')*L**3*nu>Q('.0004'))
require(Q('.12')*(10*lo(10)-9)-10*Q('1.001')*L*nu>1)
require((1+2*hi(L))/L<Q('.35') and -lo(1-Q('1.1')*Q('.35'))<Q('.49'))
require(lo(1-Q('1.1')/L)>Q('-.06'))
require(Q('1.12')*Q('.35')<Q('.4'))
require(Q('1.12')*(1-lo(Q('.9')))<Q('1.24'))
require(Q('1.12')/(1-Q('1.24')/L)<Q('1.31'))
require(Q('.8')/Q('1.12')*(1-Q('1.12')*Q('.35'))>Q('.43'))
require(Q('1.001')*(Q('2.24')*Q('.35')+Q('.005')*(1-lo(Q('.005'))))<1)
require(lo(10)>Q('2.30') and hi(10)<Q('2.31'))
require(Q('1.101')+Q('1.21')**2/(L-Q('1.101'))<Q('1.18') and hi(Q('2.5'))>Q('.9'))
require(lo(Q('2.5'))>Q('.9'))

def penalty(h):
    if h==1:return Q(20)
    x=-hi(1-h)-h
    return max(0,x)/(1+max(0,x)/20)
require(Q('.43')*penalty(Q('.5'))>Q('1.001')*Q('.005')*(1-lo(Q('.005'))))
require(em(Q('.99999')*L*Q('.9')/Q('1.24'))*L**2<Q('.0004'))
for a,b in [('0.1','0.5'),('0.5','0.75'),('0.75','0.9'),('0.9','0.95'),('0.95','1')]:
    require(em(Q('.99999')*L*(1-Q(b))/Q('1.24'))<Q('.8')/Q('1.31')*penalty(Q(a)))

def certify(a,b,c,d,dep=0):
    m=1-em(Q('17.8')*a*(1-d))+Q('.43')*penalty(c)-Q('1.001')*b*(1-lo(b))
    if m>0:return 1
    require(dep<32)
    if (b-a)/a>d-c:
        h=(a+b)/2
        return certify(a,h,c,d,dep+1)+certify(h,b,c,d,dep+1)
    h=(c+d)/2
    return certify(a,b,c,h,dep+1)+certify(a,b,h,d,dep+1)

print('Normalized guard:',certify(Q('.005'),Q('.9'),Q(0),Q(1)),'closed rectangles.')
require(Q('.995')*(L-Q('.2')-2*hi(Q('1.005'))-Q('.001'))>L-Q('.32'))
require(Q('.995')**2-Q('1.005')/L>Q('.93'))
require(hi(Q('1.38'))>Q('.32') and lo(Q('1.38'))>Q('.32'))
require(Q('1.38')/(2*Q('.93')*(1-2/B))<Q('.75'))
require(4*em(Q(2))/(1-2/B)<Q('.542'))
require(Q('.8')*Q('.93')>Q('.542')+1/L)
require(100*L*L*Q('1.38')*nu<Q('.001'))
print('All rational checks passed.')
