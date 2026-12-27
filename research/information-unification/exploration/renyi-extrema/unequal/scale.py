"""Directed checks on scales. Rational endpoints, no binary floating point."""
from fractions import Fraction as Q
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'all-d'))
from crossover import lo,hi,require,pot

def phlow(t):
    return t*lo(t)-t+1

def upper_scale():
    a=Q('.0015')
    u=Q('.19')
    require(162**2<40*phlow(163))
    require((38+u*163)*(lo(163)-1+Q(1,163))-163+Q(1,163)+2*lo(163)>u/a)
    require(u*lo(163)-1+Q(40,200)-Q(39,163**2)>0 and u*lo(200)>1)
    require(pot(424)[0]>Q('69.94'))
    require(a*(424-(Q('67.94')-38)/u)<Q('.4'))
    require(108*hi(108)-107<400 and 108-6*(hi(108)-1)>Q('85.9'))
    require(424**2/phlow(425)<Q('83.7') and lo(108)>Q('4.68'))
    require(1/(lo(108)-1)<Q('.272') and Q(4,3)/lo(108)<Q('.29'))
    require(hi(Q('2.718'))<1 and 27*100 <135*Q('2.718')**3)
    for lower,minimum in [(Q('.718'),Q(33)),(Q(33),108*Q('.7'))]:
        F=1-Q('.29')*(1+84/lower)
        require(Q('.728')*108-2+min(F,Q('1.272')*F)>minimum)
    require(Q(400,3)>Q('85.7')+6*hi(400) and hi(400)<6 and hi(Q(2000,3))<Q('6.51'))
    def step(z,Z,excess):
        return (Q('85.7')+6*z*(1-1/Z))/(1-excess*(1-2/Z))
    require(step(6,Q('6.51'),Q(2,3))<230)
    require(hi(230)<Q('5.44') and Q('1.55')*(Q('4.44')+lo(Q('1.55')))/(Q('4.44')+Q(1,108))>Q(5,3))
    require(hi(230*Q('1.55'))<Q('5.88') and step(Q('5.44'),Q('5.88'),Q('.55'))<180)
    require(Q('.6')*Q('4.68')**2/(Q('2.30')*180*(Q('4.68')-Q('.99')))>Q('.0084'))
    require(Q('.4')*Q('1.35')/(Q('.70')*108)<Q('.0072'))
    require(a*422*lo(423)>Q('3.82'))
    print("Maximum-scale estimates passed, threshold 0.0015")

A=Q('.000396')
p=Q('.135')
def bound(H):
    # g(H) is increasing. The bound also increases with g since 423*A < 1.
    require(phlow(H)>0)
    v=(H-1)**2/phlow(H)
    # e^(-p/Av) <= (sum_0^16 (p/Av)^i / i!)^(-1)
    r=p/(A*v)
    z=Q(1)
    for j in range(16,0,-1):
        z=1+z*r/j
    return v+423*(p+A*(1-v+v/z))
def check(l,h,depth=0):
    global leaves
    if bound(h)-p*(l-1)<Q('69.946'):
        leaves+=1
        return
    require(depth<40)
    m=(l+h)/2
    check(l,m,depth+1)
    check(m,h,depth+1)
if __name__=="__main__":
    upper_scale()
    require(phlow(500)*A>1 and 2+424*p<Q('69.946')<pot(424)[0])
    leaves=0
    check(Q(1),Q(500))
    print("Minimum-scale estimates passed, threshold 0.000396,",leaves,"closed intervals")
