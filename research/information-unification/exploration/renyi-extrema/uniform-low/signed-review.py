"""Exact margins for the analytic parts of uniform-signed/comparison.md."""
from fractions import Fraction as Q
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'all-d'))
from crossover import require, lo, hi, pot
from math import factorial
e=Q('2.718')
require(hi(e)<1)
for c,f,p,cs,C in [('.156','.45','.9','.63','.68'),('.1468','.43','.91','.60','.64')]:
    c,f,p,cs,C=map(Q,(c,f,p,cs,C))
    require(1-f*f/(2*e*e*c)>p)
    require(2*f-(f*f/c)*(2*e-1)/e**2>Q('.1'))
    require(2*f-f*f/(5*c)>cs)
    require(2*f-f*f/(6*c)>C)
    require(2*f+7-2*f*f/(c*e)>0)
for k in range(428,901):
    b1,b2=pot(k+1)
    require(70<b1<=b2<133 and (b2<Q('95.98') or b1>Q('96.02')))
    require(b1/(k+1)>Q('.156' if k<=600 else '.1468'))
# Hessian correction is positive definite on both possible center slabs.
for a in [42,24]:
    require(abs(a*10-135)<1150-800)
# Clipping changes the shift only on the stated compact domain.
c=Q('.1468')
require(lo(768)>Q('6.4') and Q('1.01')*c*Q('3.2')*Q('2.2')>1)
require(Q('1.01')*c*799*560>240**2)
# Curvature for ordinary prices. 2.8s-2-s log(1.4s) <= exp(1.8)/1.4 - 2.
z=Q('1.4')
require(lo(z*5)>Q('1.8'))
require((1/(e*e*(2-1/z))+9/(e**3*Q('2.5')**2))/(1-1/z)<1)
for a,t in [('1.1',6),('1.4',10),('1.8',20),('2.3',50)]:
    z=Q(a)
    require(2*z-lo(z*t)<Q(5,t))
require(398-40*hi(200)>3 and lo(88)>Q('4.4'))
r=Q(1,4)
require(3*(r+Q('2.1')*r*r/Q('1.95'))<Q('.64')*(1+r)**2)
# Infinite tails, including both orientations.
t=65536
for m,h,z,p in [(Q(t,20),'4.75','9.65','.80'),(Q(t),'5','12.69','.59')]:
    h,z,p=Q(h),Q(z),Q(p)
    require(lo(h*m)>z>2*h)
    require(Q('.05')*(z-Q('1.05'))>Q('.25'))
    require(1/(c*(z-Q('1.05')))<p)
    require(9/(c*(h-1/m)*(h-1)*m)<p)
require(Q(2*t,20*(t-2))/c<Q('.69'))
require(2*144/(c*Q('2.5')*(1-Q(1)/Q('1.4')))<2750)
require(144*2*Q('6.5')/(5*c*(t-2))<1)
require(Q('1.02')*(1280000+8000+2*240**2/c)/(t-2)<33)
require(Q('.05')*t>3000)
# Binary reduction. Independent rational log(2) enclosure.
ln2=Q.from_float(float.fromhex('0x1.62e42fefa39efp-1'))
l=sum(Q(2,i*3**i) for i in range(1,38,2))
r=l+Q(2,39*3**39)*Q(9,8)
require(ln2-Q(1,2**53)<l<r<ln2+Q(1,2**53))
require(57*r<40 and 58*r<41)
require(Q(58,2**53)+Q(1,2**47)+Q(1,2**53)<Q(1,2**45))
require(2*Q('.35')+1+Q(1,2**49)<2)
require(Q(1,2**49)/(1-Q('.35'))+Q(2,2**45)+2*Q('.35')**15/factorial(15)<Q(1,2**43))
print('All analytic signed-comparison margins verified.')

