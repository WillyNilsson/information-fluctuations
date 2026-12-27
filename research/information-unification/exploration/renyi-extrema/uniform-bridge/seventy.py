"""Rational post-processing of the price, moment and deletion estimates."""
from pathlib import Path
from fractions import Fraction as Q
import sys
import math
folder=Path(__file__).resolve().parent
sys.path.insert(0,str(folder.parent/'all-d'))
from crossover import require, lo, hi

def rootup(t):
    require(t>=0)
    return Q(math.isqrt(t.numerator*10**18//t.denominator)+1,10**9)

def high_low(s,l):
    # Lower bounds on both roots at the given multiplier and price.
    a,b=s,Q(70)
    for _ in range(22):
        mid=(a+b)/2
        if 2*(mid-1)-s*lo(mid)<l:a=mid
        else:b=mid
    require(a>s and 2*(a-1)-s*lo(a)<l)
    u,v=Q(0),Q(1)
    for _ in range(22):
        mid=(u+v)/2
        if 2*(mid-1)-s*hi(mid)>l:u=mid
        else:v=mid
    require(0<u<1 and 2*(u-1)-s*hi(u)>l)
    return a+u-s-l

require(100**2/(101*lo(101)-100)<28)
require((1-Q(395,3742))**2>Q('.79'))
require(hi('2.718')<1 and hi('.367')<-1 and lo(3)>1)
require(2*(Q('5.34')-1)-Q('5.34')*lo('5.34')<0)
require(lo('7.4')>2 and 2-Q('5.34')/Q('7.4')<lo('5.34'))
require(high_low(Q('5.34'),Q('.7'))>1)
prices=[('.718','3','2'),('3','6','1')]
for l,m,a in prices:
    l,a=Q(l),Q(a)
    F=Q('.79')*a*l/(29+l)
    b=Q('.395')-Q('.1')*(1-a)-F
    c=Q('.395')*(1-a)-Q('3.742')*F
    require(b*b+Q('.4')*c<0)
    require(high_low(8,Q(m))>a)
require(2*Q('13.5')-8*lo('14.5')<6)
require(Q('14.5')*(lo('14.5')-3)/(lo('14.5')+1)+2+Q('.367')>1)
require(28-8*hi(15)>6)
require(high_low(6,Q('.718'))>1)
# Least-price mass ratio for small prices.
Z=lo('6.3')
r=Q('5.3')
price=Q('.718')
require(r+2-(2*r-price)/Z-price/r>1+price)
require(2/Z-(2*r-price)/(8*hi(8)**2)<1 and lo(8)>2)
require(price/3<Q('.25'))
def Llo(x):
    return min((1/x+1/z-Q(1,2))/x for z in [lo(1-x),hi(1-x)])
def Lhi(x):
    return max((1/x+1/z-Q(1,2))/x for z in [lo(1-x),hi(1-x)])
require(Q('1.5')*Llo(-r)>Q('.17')*Q('.84')*Lhi(Q('.901')))
# Scale and error thresholds.
require(16*(Q('3.65')-lo(Q('42.4')))<0 and Q('42.4')-16-2>3)
for s,z,price,err in [(16,'2.88','29.08','.030'),(17,'2.95','32',None),
                      (19,'3.1','38.9','.010'),(22,'3.3','49.6','.003'),
                      (24,'3.45','57.8',None)]:
    z=Q(z)
    require(s*(z+1-lo(z*s))<1 and z*s-s-1>=Q(price))
    if err:require(hi(Q(8,9)/Q(err))<Q(price)/8)
for z,end in [('2.88',19),('3.10',24),('3.45',None)]:
    z=Q(z)
    require((1-(Q(2,end) if end else 0))**2/(Q('.198')*z*(z-1))<Q('.76'))
require(Q(2,3)*(1-Q('3.34')/6)<Q('.401'))
require(hi(Q('.76')*Q(8,9)/Q('.0005'))<Q('57.8')/8)
for s,end,z in [(17,21,'2.95'),(21,23,'3.2'),(23,None,'3.35')]:
    z=Q(z)
    require(s*(z+1-lo(z*s))<1 and 2*hi(z*s)<s)
    target=Q('.088')+(Q('.110')*(1-Q(end-2,1)/Q('22.8')) if end else 0)
    require((1-Q(2,s))/(z*(lo(z*s)-1))<min(target,Q('.108')))
# Price interpolation and tail thresholds used by seventy-pair.cpp.
for s,z in [('5.33','1.1'),('10','1.4'),('20','1.8'),('50','2.3')]:
    s,z=Q(s),Q(z)
    require(2*(z*s-1)-s*lo(z*s)<Q('.69'))
require(2*(Q('.383')-1)-2*lo('.383')<Q('.69') and Q('.617')**2+Q('.03')>Q('.401'))
require(2*(Q('.3')-1)-2*lo('.3')<4 and Q('.7')**2>Q('.401'))
require(hi(Q(4,3))<Q('.69')/2)

def quadratic_positive(a,b,c,l,r):
    require(a*l*l+b*l+c>=0)
    if r is not None:require(a*r*r+b*r+c>=0)
    if a>0 and -b>=2*a*l and (r is None or -b<=2*a*r):
        require(4*a*c>=b*b)

# w-1+z/sigma <= .001+f(w). Here w=1/r.
sigma=Q('.21')
def piece(l,r,s,t):
    # The correction is s*w+t. For w>=1 multiply by w.
    if l>=1:
        quadratic_positive(-s/sigma,Q('-.999')-t/sigma,Q(1),l,r)
    else:
        require(r<=1)
        quadratic_positive(Q(1),-3-s/sigma,Q('2.001')-t/sigma,l,r)
knots=list(map(Q,['.125','.25','.375','.5','.625','.75','1','1.25','1.875','2.5','3.75','6.25','8.75']))
for switch in [True,False]:
    values=[Q(v,1000000) for v in [-558000,-499200,-358275 if switch else -353000,
        -243172 if switch else -240000,-151917 if switch else -149000,-71400,
        0,42000,80362,126514,172545,162042,128445]]
    piece(0,1/knots[-1],0,values[-1])
    piece(1/knots[0],None,0,values[0])
    for i in range(1,len(knots)):
        a,b=1/knots[i],1/knots[i-1]
        slope=(values[i-1]-values[i])/(b-a)
        piece(a,b,slope,values[i]-slope*a)

eta=Q('.005')
cross=Q('.006')
# g(t) <= .25 f(t) on each reciprocal knot interval.
a=Q(0)
ga=Q(215332,1000000)
for knot,v in zip(['16','8.75','6.25','3.75','2.5','2.25','1.875','1.625','1.5','1.375','1.25','1.1875','1.125','1.0625'],
                  [215332,149053,134064,102178,72746,62621,46518,30825,23209,14802,5600,3490,1728,0]):
    b=1/Q(knot)
    gb=Q(v,1000000)
    require(gb<=Q('.216'))
    slope=(gb-ga)/(b-a)
    quadratic_positive(Q('.25'),Q('-.5')-slope,Q('.25')-ga+slope*a,a,b)
    a,ga=b,gb

def scalar(k,X0,X1,b0,b1,c0,c1):
    if k<75:
        Cp,C,B,F,M=map(Q,['.2075','.2025','14.6','.642','22.8'])
    elif k<80:
        Cp,C,B,F,M=map(Q,['.2055','.2005','15.5','.652','23.8'])
    elif k<85:
        Cp,C,B,F,M=map(Q,['.2036','.1989','16.4','.662','24.8'])
    elif k<90:
        Cp,C,B,F,M=map(Q,['.2018','.1973','17.2','.670','25.7'])
    elif k<95:
        Cp,C,B,F,M=map(Q,['.2002','.1957','18.1','.678','26.7'])
    else:
        Cp,C,B,F,M=map(Q,['.1986','.1942','19.0','.686','27.6'])
    require(b1<20 and X0>M and b0>B and b0/X1>F and c0>Cp)
    rho=Q('.55')
    A=Q('.16')/X0**2
    D=A*(Q('1.002')+A/(rho*sigma**2))
    epsilon=Q('.0005')
    U0=epsilon+D*b1
    require(A*(2+X1/Q('3.34'))<=rho*eta and 3*A<=Q('.19')*eta)
    require(D<=rho*Q('.24'))
    require(Q('.81')*eta*(b0-6)>Q('.009')*b1*Q('.25'))
    require(c0-C>U0)
    def moment(U):
        q=1-(b1+U/Q('.24'))*(Q('1.001')+eta/(4*sigma*sigma))/X0-U/(eta*X0)
        I=(D*b1+rho*U)/Q('.16')
        return q,I
    U=U0/(1-rho)
    q,I=moment(U)
    require(q>Q('3.5')*I)
    require((b0-6)*eta/12>epsilon and c0*cross*(1-cross/4)>epsilon)
    q,I=moment(epsilon)
    require(q>Q('4.3')*I and Q('4.3')>Q('1.73')/3+2/Q('.54'))
    require((c0-Q('.11'))**2/c0>epsilon)
    S=(Q('.088')*(1-q)+Q('.110')*rootup((1-q)*epsilon/(eta*X0))+
        Q('.108')*rootup(epsilon*c1*I/Q('.11')))/c0
    require(S<Q('.46'))
    return U0,c0-C-U0,U,q,I,S

def phi(x):return x*lo(x)-x+1
require(hi((1+Q(32,10))/Q('.18'))<Q(32,10) and 1+Q('.18')*Q(46,54)<phi(3))
require(4/lo(3)<Q('3.65'))
r=Q(32)/Q('3.65')
require(hi(r**3/32/Q('.0034'))<r)
require(1+Q('3.65')*Q('.0034')*Q(46,54)<phi(Q('2.73')))
require(3*Q('.0034')*Q(46,108)<Q('.009'))
require(20*Q('.216')<5)
data=(Path(sys.argv[1]) if len(sys.argv)>1 else folder/'seventy-pair.log').read_text().splitlines()
require(data[-1]=='PASS all k=70..99')
entries=[line.split() for line in data if line.startswith('PARAM ')]
require([int(a[1]) for a in entries]==list(range(70,100)))
results=[]
for entry in entries:
    k=int(entry[1])
    v=scalar(k,*[Q(int(t),10**6) for t in entry[2:]])
    results.append(v)
for name,j,func in [('maximum first intercept',0,max),('minimum weak-row margin',1,min),
                    ('maximum first budget',2,max),('minimum low mass pair',3,min),
                    ('maximum inverse mass',4,max),('maximum scale total',5,max)]:
    print(name,format(float(func(v[j] for v in results)),'.9g'))
print('PASS all k=70..99. The displayed extrema are rounded diagnostics.')

