"""Directed rational checks for the 423-column theorem and largest-scale test."""
from fractions import Fraction as Q
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'all-d'))
from crossover import lo,hi,pot,require
k=423
H=Q('492.479')
z=Q('.00269323')
total=H+422*z
v=H*hi(H)+422*z*hi(z)
D=v-total+k
require(total>k and H*lo(H)+422*z*lo(z)-total+k>k)
witness=2+k*(H**2+422*z*z-total-2*v)/(total*D)
require(witness>Q('69.947307099'))
B=Q('69.94730712')
b=B-2
c=b/423
require(pot(424)[1]-(pot(424)[1]/424)/Q('1.27')<witness)
require(pot(424)[0]-B>Q('.00003916'))
require(1/(lo(12)-1)<Q('.674') and Q('.674')/(c*12*(1-Q('.674')))<Q('1.2'))
err=Q('.000000021')*(1+Q('.14')+Q('1.2')*68)
require(err<Q('.00000176') and c*Q('.004')**2>err)
require(Q('.996')*c/68>Q('.0023') and 67*Q('.0023')*Q('.00003')/2>err)
print('423-column witness > 69.947307099; localization error < 0.00000176')
require(74*(lo(360)-1)>360 and 89*(hi(550)-1)+72<550)
require(lo(20)<3 and hi(20)<3)
require(Q('.8')*Q('69.94')>55)
require(74*(lo(425)-1)+55>425 and Q(389,89)>Q('4.36'))
require(hi(1/Q('.013'))<Q('4.36') and (1-Q('5.36')*Q('.013'))*Q('69.94')>64)
require(74*(lo(440)-1)+64>440)
require(hi(550)<Q('6.31') and hi(1/Q('.0101'))<Q('4.6'))
S=Q('.19')
require(423/(440*lo(440)-439)<S)
a=Q(1,440)
sigma=Q(89,440)
Z=Q('6.31')
l=Q('.935')
t=Q('4.6')
u=Q('.0101')
require(t*sigma<=l and 413*a>=l)
g0=1-2*u*t*a/l
A=1/(2-sigma)
F=t*u/((1-u)*g0)
require(g0>0 and 1-A-F>0)
D1=(A*Z-1+t*t*u*a/(g0*l))/(1-A-F)
D2=A*(D1+Z)
factor=F*D1+(Z-1+u)*S/(1-S)*t*t*u/g0+(2*a+S/(1-S)*t*u*sigma)*(D2+2*t*t*u*a/(g0*l*l)*(D1+t))
require(factor<Q('.65'))
print('Relaxed contraction factor < 0.65')
a=Q('.0094')
m=Q('16.305')
p=Q('.1625')
require(m+p*(424-1/a)<Q('67.94') and 39**2<(m+2)*(40*lo(40)-39))
def g(x):
    return (m+p*x)*(lo(x)-1+1/x)-x+1/x+2*lo(x)-p/a
def check(x,y):
    # Derivative lower bound via log and rational endpoint bounds.
    d=p*lo(x)-1+(m+2)/y-(m+1)/(x*x)
    if g(x)+min(0,d)*(y-x)>0:return 1
    require(y-x>Q(1,2**20))
    z=(x+y)/2
    return check(x,z)+check(z,y)
require(g(Q(512))>0 and p*lo(512)>1)
print('Largest scale > .0094 if total >=1, intervals:',check(Q(40),Q(512)))
