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

def ceilup(t):
    return Q(math.ceil(t*10**9),10**9)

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

require(423**2/(424*lo(424)-423)<84)
require((1-Q(72,615))**2>Q('.778'))
require(hi('2.718')<1 and hi('.367')<-1 and lo(3)>1)
require(high_low(6,Q('.7'))>1)
prices=[('.718','.78','4.50'),('.78','1','4.40'),('1','1.5','4.10'),
        ('1.5','3','3.57'),('3','5','2.7'),('5','6','2.10'),
        ('6','7.5','1.91'),('7.5',None,'1.70'),('34',None,'1')]
for l,m,a in prices:
    l,a=Q(l),Q(a)
    F=Q('.778')*a*l/(Q('84.32')+l)
    b=Q('.72')-Q('.1')*(1-a)-Q('1.04')*F
    c=Q('.72')*(1-a)-Q('6.15')*F
    require(b*b+Q('.4')*c<0)
    if m: require(high_low(Q('9.5'),Q(m))>a)
require(2*17-Q('9.5')*lo(18)<Q('7.5'))
require(18*(lo(18)-3)/(lo(18)+1)+2+Q('.367')>Q('1.7'))
require(20*(Q('2.95')+1-lo(59))<Q('-2.50') and 59-20-Q('4.50')>34)
require(30*(Q('3.74')+1-lo(Q('112.2')))<1 and Q('112.2')-30-1>81)
require(1/(Q('.16')*Q('3.5')*Q('2.5'))<Q('.72'))
require(Q(14,45)<Q('.32'))
require(hi(Q('.72')*Q(2,3)*Q(19,15)/Q('.00013'))<Q(162,19))
# A linear upper bound for x/phi(H) for s>=20.
for s,end,z in [(20,28,'3.2'),(28,38,'3.6'),(38,None,'4')]:
    z=Q(z)
    require(s*(z+1-lo(z*s))<1 and 2*hi(z*s)<s)
    target=Q('.061')+(Q('.064')*(1-Q(end-2,1)/Q('48.9')) if end else 0)
    require((1-Q(2,s))/(z*(lo(z*s)-1))<target)
# Price interpolation and tail thresholds used by bridge.cpp.
for s,z in [('5.99','1.1'),('10','1.4'),('20','1.8'),('50','2.3')]:
    s,z=Q(s),Q(z)
    require(2*(z*s-1)-s*lo(z*s)<Q('.69'))
require(2*(Q('.4')-1)-2*lo('.4')<Q('.69'))
require(hi(Q(4,3))<Q('.69')/2)

def quadratic_positive(a,b,c,l,r):
    require(a*l*l+b*l+c>=0)
    if r is not None:require(a*r*r+b*r+c>=0)
    if a>0 and -b>=2*a*l and (r is None or -b<=2*a*r):
        require(4*a*c>=b*b)

# |u-1+4z| <= .001+f(u). Here z is the unscaled correction.
def piece(l,r,s,t):
    # The correction is s*u+t. For u>=1 multiply by u.
    for sign in (-1,1):
        if l>=1:
            quadratic_positive(1-sign*(1+4*s),Q('-1.999')-sign*(4*t-1),Q(1),l,r)
        else:
            require(r<=1)
            quadratic_positive(Q(1),-2-sign*(1+4*s),Q('1.001')-sign*(4*t-1),l,r)
knots=list(map(Q,['.125','.25','.375','.5','.625','.75','1','1.25','1.875','2.5','3.75','6.25','8.75']))
values=[Q(v,1000) for v in [-450,-380,-315,-226,-154,-85,0,50,118,145,160,170,170]]
piece(0,1/knots[-1],0,values[-1])
piece(1/knots[0],None,0,values[0])
for i in range(1,len(knots)):
    a,b=1/knots[i],1/knots[i-1]
    slope=(values[i-1]-values[i])/(b-a)
    piece(a,b,slope,values[i]-slope*a)

eta=Q('.006')
cross=Q('.068')
def scalar(k,X0,X1,b0,b1,c0,c1):
    if k<250:
        C,B,F,M=map(Q,['.166','38.8','.792','48.9'])
    elif k<300:
        C,B,F,M=map(Q,['.161','43.2','.805','53.6'])
    else:
        C,B,F,M=map(Q,['.155','50.5','.824','61.2'])
    require(X0>M and b0>B and b0/X1>F and c0>Q('.16'))
    sigma=Q('.20') if k<280 else Q('.185')
    U=Q('.055')
    v=b0-Q('7.5')
    for j in range(33):
        minimum=4 if j<16 else 18
        d=Q('.001')+eta/(4*sigma*sigma)+U/(v*eta)
        require(0<d<1)
        q=max(0,1-(b1+U/Q('.28'))*(1+d)/X0)
        I=(1-q)/X0+rootup((1-q)*U/(eta*X0))/X0+U/(minimum*eta*X0)
        p0=(1-b0/X1*(1-d))/(1+(1-Q('7.5')/X0)/3)
        if j==16:
            require(c0-C-U>Q('.00025'))
            require(v*eta*Q('.147')>U and Q(5,13)**2>Q('.147'))
            require(c0*cross*(1-cross/4)-U>Q('.003'))
            first=U
        if j==32:
            require(q>Q('4.3')*I and Q('4.3')>Q('1.73')/3+2/Q('.54'))
            require((c0-Q('.11'))**2/c0>U)
            S=(Q('.061')*(1-q)+Q('.064')*rootup((1-q)*U/(eta*X0))+
               Q('.108')*rootup(U*c1*I/Q('.11')))/c0
            require(S<Q('.39'))
            return first,c0-C-first,U,q,I,S
        U=ceilup(Q('.00013')+max(Q('.16')*I,Q('.125')*I+Q('.02')*p0))
    raise RuntimeError()

def phi(x):return x*lo(x)-x+1
require(hi((1+Q(37,12))/Q('.19'))<Q(37,12) and 1+Q('.19')*Q(46,54)<phi(3))
require(4/lo(3)<4)
require(hi(Q(37,4)**3/37/Q('.0021'))<Q(37,4))
require(1+4*Q('.0021')*Q(46,54)<phi(Q('2.73')))
require(3*Q('.0021')*Q(46,108)<Q('.009'))
require(Q('.00013')+max(Q('.16')/4,Q('.125')/4+Q('.02'))<Q('.055'))
data=(Path(sys.argv[1]) if len(sys.argv)>1 else folder/'pair.log').read_text().splitlines()
require(data[-1]=='PASS all k=220..422')
entries=[line.split() for line in data if line.startswith('PARAM ')]
require([int(a[1]) for a in entries]==list(range(220,423)))
results=[]
for entry in entries:
    k=int(entry[1])
    v=scalar(k,*[Q(int(t),10**6) for t in entry[2:]])
    results.append(v)
for name,j,func in [('maximum first budget',0,max),('minimum weak-row margin',1,min),
                    ('maximum final budget',2,max),('minimum low mass pair',3,min),
                    ('maximum inverse mass',4,max),('maximum scale total',5,max)]:
    print(name,format(float(func(v[j] for v in results)),'.9g'))
print('PASS all k=220..422. The displayed extrema are rounded diagnostics.')

