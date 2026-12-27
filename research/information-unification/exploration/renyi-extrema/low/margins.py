"""Directed rational checks used in endpoint.tex and neighbors.md."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'all-d'))
from crossover import Q,lo,hi,pot,require

def expneg(x):
    a=s=Q(1)
    for i in range(1,51):
        a=a*x/i
        s+=a
    return 1/s

def ph(x):
    return x*lo(x)-x+1

for n in range(424,429):
    B,U=pot(n)
    b,c=B-2,B/n
    require(B>Q('69.9473') and U<Q('70.50'))
    require(c>Q('.1647') and b/(n-1)>Q('.1604'))
    require(n*n/ph(n+1)<Q('84.33'))
    r=n-1
    l=Q(1,r)
    d=B*(1-l-l*hi(r))/((1-l)*(r+l-B))
    du=U*(1-l-l*lo(r))/((1-l)*(r+l-U))
    require(d>Q('.194') and du<Q('.196'))
    require(d-Q('.00095')*(U-8)>Q('.13'))
    require(du+Q('.00024')*(300-B)<Q('.27'))
    require(Q('.028')*(Q('.855')-(U-2)/98)**2>Q('.00068'))
    require(Q('.47')**2/(c*2*Q('2.718')**2)<Q('.091'))
    require(Q('.94')-Q('.47')**2*(2*Q('2.718')-1)/(c*Q('2.718')**2)>Q('.134'))
    require(Q('.94')-Q('.47')**2/(5*c)>Q('.67'))
    require(c*Q('1.03')*Q('3.1')*Q('2.1')>1)
    require(lo(558)>Q('6.2'))
    print('d',n+1,'B between',int(B*10**10),'and',int(U*10**10)+1,'times 10^-10')
require(Q('84.33')+Q('.067')*Q('6.5')<85)
require(Q('1.3')+Q('1.89')**2/Q('5.08')<Q('.21')*Q('9.74'))
require(Q('1.3')+Q('.45')**2/Q('.4')<Q('.21')*Q('9.74'))
require(Q('3.19')/Q('10.02')<Q('.32'))
require(hi(32)<(32-Q(1,32))/9)
require(Q('2.72')<Q('2.73') and lo(Q('2.72'))>1)
require(Q('1.55')*2-2+2*Q('.21')>Q('1.5') and lo(Q(100,21))>Q('1.55')
        and expneg(Q('1.55'))<Q('.225'))
require(lo(12)>Q('2.48') and 2/lo(12)-Q(2,18)<Q('.7'))
require(50*(Q('5.2')-lo(210))<Q('-1.9'))
require(1/(Q('.1604')*Q('4.2')*Q('3.2')*50)<Q('.0094'))
require(Q('1.2')*expneg(Q(25,2))<Q('.0000045'))
require(83*Q('.0094')<Q('.79') and 83*Q('.0094')*Q('1.21')*Q('.0000045')<Q('.000006'))
require(2*hi(10)-Q('1.8')<3 and 2*expneg(Q(50))<Q(1,2**40))
require(Q('.004')*(Q('67.94')/48-Q('.883'))>Q('.00068'))
require(Q('.028')*Q('67.15')>Q('1.88'))
require(Q('.792')**2*Q('.028')*57>1 and Q('.729')**2*Q('1.88')<1)
require(Q('.00025')*Q('68.6')==Q('.01715'))
# Absorb the extra .00005 in the weaker constants of the neighboring proof.
slope=Q('.125')/Q('1.3')+Q('.02')*Q(625,141)
rhs=Q('.000006')+Q('.125')*Q('.01715')/Q('1.3')+Q('.02')*Q('.176')
require(rhs<Q('.0056') and rhs/(1-slope)<Q('.00636'))
require((Q('.000006')+Q('.18')*Q('.01715')/Q('1.3'))/(1-Q('.18')/Q('1.3'))<Q('.00636'))
require((Q('.01715')+Q('.00636'))/Q('1.3')<Q('.0181'))
require((Q('.1604')-Q('.128'))**2>Q('.1604')*Q('.00636'))
require(1-Q('.00636')/(Q('67.93')*Q('.00068'))>Q('.86'))
require(Q('.12')*Q('.128')*Q('.86')>Q('.00636'))
require(Q('.117')-Q('.00636')/(Q('.004')*Q('67.93'))-Q('.0064')/Q('67.93')>Q('.09'))
require(20*(Q('3.95')-lo(59))<Q('-1.9'))
require((1+Q(85,37))/(lo(59)-1)<Q('1.1'))
require((1+Q(85,150))/(lo(210)-1)<Q('.37'))
require(Q('.00636')/(Q('.004')*(Q('67.94')-Q('.883')*48))<Q('.063'))
require(Q('.37')+Q('.063')*Q('1.1')<Q('.45'))
require((1+Q(37,12))*expneg(Q(37,12))<Q('.19'))
require(1+Q('.19')*Q(45,55)<ph(3))
require(Q(37,4)**3*expneg(Q(37,4))/37<Q('.0021'))
require(4*Q('.0021')*Q(45,55)<Q('.007')<ph(Q('2.73'))-1)
require(Q('.45')*Q('.0021')*3/Q('1.10')<Q('.003'))
require((Q('.09')-Q('1.73')*Q('.0181')/3)/2>Q('.039') and Q('.0181')/Q('.039')<Q('.54'))
print('PASS: marginal estimates and neighboring constants.')
