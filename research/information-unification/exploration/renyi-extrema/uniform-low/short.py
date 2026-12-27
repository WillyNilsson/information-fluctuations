"""Rational checks for the all-low argument on the first six bands."""
from pathlib import Path
import sys
from fractions import Fraction as Q
root = Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'all-d'))
from crossover import require, lo, hi, pot

def check(expr):
    require(expr)

# B_* in [70.5,94], bar s <= 1.21 B_* from n^2/phi(n+1).
check(Q('70.5') < pot(429)[0] < pot(601)[1] < 94)
check((Q(429,428)**2/(1-Q(1,428**2)))*lo(428)/(lo(428)-1)<Q('1.21'))
check(Q('.68')+Q('.12')*Q('70.5')>=Q('9.14'))
# Negative discriminants for p0 h0 < .24.
for A,B,C in [(128,68,16),(-10,68,102)]:
    # s>=0 => u=s, s<=0 => u=-s
    z = -1 if A>0 else 1
    a,b,c=A*z,2*A+B*z-Q('.24')*C,2*B-Q('.24')*914
    check(a<0 and b*b<4*a*c)
check(Q(68+256,914+32)<Q('.35') and Q(68,914)<Q('.075'))
check(Q('.925')**2>Q('.855'))
# G bounds when signed or positive. Use the adverse endpoint B_*=94
# for a or price l here, since (0.68+0.12 B_*+1.02w)/(1.21 B_*+.24+l)
# decreases for all tested l <= 5.
def gtest(a,l):
    a,l=Q(a),Q(l)
    check(a>1 and Q('.12')*(Q('.24')+l)<Q('.68')*Q('1.21'))
    t=Q('.855')*a*l/(94*Q('1.21')+Q('.24')+l)
    b=Q('.68')-Q('.1')*(1-a)-Q('1.02')*t
    c=Q('.68')*(1-a)-t*(Q('.68')+Q('.12')*94)
    check(b*b+Q('.4')*c<0)

def branches(l,H,u):
    # Check high and low lower bounds at s=9.
    l,H,u=Q(l),Q(H),Q(u)
    check(H>9 and 0<u<1 and 2*(H-1)-9*lo(H)<l<2*(u-1)-9*hi(u))
    return H+u-9-l
check(hi(Q('2.718'))<1 and lo(9)>2)
gtest('4','.718')
gtest('1.8','5')
# Bound G(9,lambda) below, by high/low bisection on the price interval.
def bound(a,l,r):
    l,r=Q(l),Q(r)
    gtest(a,l)
    x,y=Q(9),Q(20)
    u,v=Q(0),Q(1)
    for _ in range(20):
        m=(x+y)/2
        if 2*(m-1)-9*lo(m)<r:x=m
        else:y=m
        m=(u+v)/2
        if 2*(m-1)-9*hi(m)>r:u=m
        else:v=m
    check(branches(r,x,u)>Q(a))
for row in [('4','.718','.79'),('3.89','.79','1'),('3.6','1','1.5'),('3.1','1.5','3')]:
    bound(*row)
# Least price H < 18. If H>=18 and l>=5 use G<1.8.
check(18*(lo(18)-3)/(lo(18)+1)+2+Q('.367')>Q('1.8') and hi(Q('.367'))<-1)
# For l <=1.5 use G<4, for [1.5,3] use G<3.1, [3,5] use G<2.3.
gtest('2.3','3')
for rr,cap in [('1.5','4'),('3','3.1'),('5','2.3')]:
    r=Q(rr)
    check(18-(34-r)/lo(18)-r+Q('.367')>Q(cap))
check(34/lo(18)<12)
check(22/lo(12)<9 and 2/lo(12)-Q(2,12)<Q('.7'))
# Large lambda for retained s>=50 and s>=20.
for s,r,h,g in [(50,'4.2','210','-2'),(20,'2.95','59','-2')]:
    check(s*Q(r)==Q(h) and s*(Q(r)+1-lo(Q(h)))<Q(g))
check(210-50-4>150 and 59-20-4>=5 and 59-20-Q('1.8')>37)
check(hi(Q('1.2')/Q('.0000045'))<Q(150,12))
check(Q('1.24')*Q('.0000045')/2<Q('.000003'))
# Minimum z0/r>1/3 on the branch H<15/8.
check(2*Q(1,3)**2*(2+Q(7,8))<1-Q(7,8)/3)

# The common knot minorant follows from (1+rho) T + 1/b_min.
knots=[126,160,220,290,440,730,1035]
limits=[1315,1680,2310,3040,4600,7615,10800]
rows=[list(map(int,l.split())) for l in (root.parent/'uniform'/'bands.tsv').read_text().splitlines() if l.strip()]
check(rows[0][0]==428 and rows[5][1]==600)
for j,(l,m,t,step,A0,tau0) in enumerate(rows[:6]):
    check(l<m and (j==0 or rows[j-1][1]==l))
    L=hi(m); theta=Q(t,10000); A=Q(A0,1000); tau=Q(tau0,1000); rho=Q(step,10000)
    E=theta/L
    b=(l-Q(1,l)-theta)/hi(l)-2; bmax=(m-Q(1,m)-theta)/lo(m)-2
    c=((m-Q(1,m)-theta)/L-2)/m
    check(b>Q('68.5') and b/(hi(l)+rho)>Q('11.30'))
    check(all(Q(x,100)*(1+rho)+1/b<Q(y,1000) for x,y in zip(knots,limits)))
    check(c>Q('.152') and 1/(c*Q('4.2')*Q('3.2'))<Q('.5') and E>Q('.000003'))
    # For the last band raise b and b/log, lower cap.
    cap=Q('.154') if j<5 else Q('.151')
    if j==5:check(b>85 and b/(hi(l)+rho)>Q('13.4'))
    # v>=b-10, e<=.026 from I<=1/7, p0<=.35.
    check(c>cap and max(Q('.16')/7,Q('.125')/7+Q('.02')*Q('.35'))+Q('.000003')<Q('.026'))
    # U bounds D+S2+D_*, excluding e. Iterate with upward rounding.
    U=Q('.026'); v=b-10
    for _ in range(12):
        if U<0:break
        q=max(Q(0),1-tau-U/(Q('.004')*v)-Q('.026')/v)
        I=tau*(1-q)/b+U/(Q('.004')*b*7)
        z=U*L/(Q('.16')*v)
        import math
        upper=Q(math.isqrt(z.numerator*10**12//z.denominator)+1,10**6)
        check(upper**2>z)
        p0=(1-A+upper)/(1+(1-10/v)/3)
        check(p0>0)
        U=max(Q('.16')*I,Q('.125')*I+Q('.02')*p0)+Q('.000003')-E
        U=Q(math.ceil(U*10**7),10**7)
    print(l,m,'U %.7f  c-cap-U %.7f'%(float(U),float(c-cap-U)))
    if U<0:continue
    check(U<c-cap and U<Q('.005') and q>Q('.09') and I<Q('.015'))
    # Exclude an s in [9,20] by direct loss or by pairing.
    gamma=Q('.12')
    check((c-gamma)**2/c>U)
    if gamma*Q('.1')/L<=U:
        check(bmax<98*A and tau<b/48)
        gap=min(Q('.004')*(b/48-tau),Q('.16')/L*(A-bmax/98)**2)
        C=1-U/(gap*v)
        check(C>0 and Q('.12')*gamma*C>U)
    check(Q('.004')*(b-48*tau)>0 and U/(Q('.004')*(b-48*tau))<Q('.05'))

# Final deletion constants.
check(Q('1.21')*94+Q('.24')<114)
check((1+Q(114,37))/(lo(59)-1)<Q('1.33') and (1+Q(114,150))/(lo(210)-1)<Q('.41'))
check(Q('.41')+(Q('1.33')-Q('.41'))*Q('.05')<Q('.46'))
def phi(x):return x*lo(x)-x+1
check(hi((1+Q(37,12))/Q('.19'))<Q(37,12) and 1+Q('.19')*Q(46,54)<phi(3))
check(4/lo(3)<4)
check(hi(Q(37,4)**3/37/Q('.0021'))<Q(37,4))
check(1+4*Q('.0021')*Q(46,54)<phi(Q('2.73')))
check(3*Q('.0021')*Q(46,108)<Q('.009'))
check((Q('.09')-Q('1.73')*Q('.015')/3)/2>Q('.04') and Q('.015')/Q('.04')<Q('.54'))
print('All scalar checks passed.')

