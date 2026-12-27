from pathlib import Path
from fractions import Fraction as Q
import sys,math,re
folder=Path(__file__).resolve().parent
sys.path.insert(0,str(folder.parent/'all-d'))
from crossover import require, lo, hi

def rootup(t):
    require(t>=0)
    return Q(math.isqrt(t.numerator*10**18//t.denominator)+1,10**9)

def ceilup(t):return Q(math.ceil(t*10**9),10**9)

data=(folder.parent/'uniform-small'/'all.log').read_text().splitlines()
B={int(l.split()[0]):Q(int(l.split()[1]),10**9) for l in data if l and l[0].isdigit()}
for n,v,t in [(50,293,375),(55,270,295),(60,245,280),(65,230,280)]:
    a,C=Q(v,1000),Q(t,1000)
    K=min(C+a*B[i] for i in range(n,n+5))
    require(K>Q('3.90'))
    require((2-C+Q('.36')*a)**2<4*(Q('.36')*K-2*C))

# Price threshold and denominator estimates.
require(hi('2.718')<1 and hi('.367')<-1 and lo(3)>1 and lo('7.4')>2)
require(2*(Q('.21')-1)-lo('.21')<0)
require(Q('.21')*(1+1/(Q('.79')*Q('2.718')))<Q('.31'))
require(hi(Q('.21')*(1+Q('1.2')/Q('.79'))/Q('.16'))<Q('1.2'))
s=Q('4.8')
require(2-s/Q('7.4')<lo(4))
for a,b,H1,H2,U,A in [('0','1.2','4.72','5.83','.68','.31'),('1.2','2','5.83','6.48','.54','.16')]:
    a,b,H1,H2,U,A=map(Q,(a,b,H1,H2,U,A))
    require(2*(H1-1)-s*lo(H1)<a and 2*(H2-1)-s*lo(H2)<b)
    require(2*(U-1)-s*hi(U)>b)
    require(min(H1-a,H2-b)+U-s>A)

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

require(high_low(8,Q(6))>1)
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
for s,z,price,err in [(13,'2.56','19.28','.080'),(15,'2.78','25.7','.036'),
                      (17,'2.95','32.15','.016'),(19,'3.1','38.9','.007')]:
    z=Q(z)
    require(s*(z+1-lo(z*s))<1 and z*s-s-1>=Q(price))
    require(hi(Q(8,9)/Q(err))<Q(price)/8)
for z,end in [('2.56',15),('2.78',17),('2.95',19),('3.10',None)]:
    z=Q(z)
    require((1-(Q(2,end) if end else 0))**2/(Q('.209')*z*(z-1))<Q('.90'))
require(Q(2,3)*(1-Q('2.8')/6)<Q('.36'))
require(hi(Q('.90')*Q(8,9)/Q('.0005'))<Q(60)/8)
for s,end,z in [(Q('15.8'),17,'2.86'),(17,19,'2.95'),(19,None,'3.1')]:
    z=Q(z)
    require(s*(z+1-lo(z*s))<1 and 2*hi(z*s)<s)
    target=Q('.095')+(Q('.10')*(1-Q(end-2,1)/Q('18.6')) if end else 0)
    require((1-Q(2,s))/(z*(lo(z*s)-1))<min(target,Q('.110')))
require(Q('15.8')*Q('1.86')-1>Q('28.3'))
for s,z in [('4.79','1.1'),('10','1.4'),('20','1.8'),('50','2.3')]:
    s,z=Q(s),Q(z)
    require(2*(z*s-1)-s*lo(z*s)<2)
require(2*(Q('7.4')-1)-2*Q('4.79')<4)
require(2*(Q('.4')-1)-2*lo('.4')<2)

def quadratic_positive(a,b,c,l,r):
    require(a*l*l+b*l+c>=0)
    if r is not None:require(a*r*r+b*r+c>=0)
    if a>0 and -b>=2*a*l and (r is None or -b<=2*a*r):
        require(4*a*c>=b*b)

eta=Q('.005')
sigma=Q('.21')
cross=Q('.004')
theta=Q('.75')
def piece(l,r,s,t):
    # w-1+z/sigma <= .001+theta*f. Here z=s*w+t.
    if l>=1:
        quadratic_positive(theta-1-s/sigma,Q('1.001')-2*theta-t/sigma,theta,l,r)
    else:
        require(r<=1)
        quadratic_positive(theta,-2*theta-1-s/sigma,Q('1.001')+theta-t/sigma,l,r)

knots=list(map(Q,['.125','.25','.375','.5','.625','.75','1','1.25','1.875','2.5','3.75','6.25','8.75']))
data=[list(map(lambda x:Q(x,1000000),map(int,re.findall(r'-?\d+',l)))) for l in
      (folder/'fifty-knots.hpp').read_text().splitlines() if l.startswith('  {')]
require(len(data)==8 and all(len(v)==14 for v in data))
for vals in data[:4]:
    require(vals[0]==vals[1])
    values=vals[1:]
    piece(0,1/knots[-1],0,values[-1])
    piece(1/knots[0],Q('8.1'),0,values[0])
    for i in range(1,len(knots)):
        a,b=1/knots[i],1/knots[i-1]
        slope=(values[i-1]-values[i])/(b-a)
        piece(a,b,slope,values[i]-slope*a)
for vals in data[4:]:
    a=Q(0)
    ga=vals[-1]
    require(vals[0]==0)
    for knot,gb in zip(['16','8.75','6.25','3.75','2.5','2.25','1.875','1.625','1.5','1.375','1.25','1.1875','1.125','1.0625'],vals[::-1]):
        b=1/Q(knot)
        require(0<=gb<=Q('.216'))
        slope=(gb-ga)/(b-a)
        quadratic_positive(Q('.235'),Q('-.47')-slope,Q('.235')-ga+slope*a,a,b)
        a,ga=b,gb

def scalar(k,X0,X1,b0,b1,c0,c1):
    if k<55:
        Cp,C,B,F,M,t=map(Q,['.2175','.2120','11','.591','18.6','.0068'])
    elif k<60:
        Cp,C,B,F,M,t=map(Q,['.2147','.2093','11.9','.606','19.6','.0077'])
    elif k<65:
        Cp,C,B,F,M,t=map(Q,['.2121','.2069','12.8','.619','20.7','.0086'])
    else:
        Cp,C,B,F,M,t=map(Q,['.2097','.2046','13.7','.631','21.7','.0094'])
    require(b1<15 and X0>M and b0>B and b0/X1>F and c0>Cp)
    require(X1/Q('2.8')<Q('8.1'))
    A=Q('.16')/X0**2
    rho=A*(2*theta+X1/Q('2.8'))/eta
    rho1=A*(2*theta+1)/eta
    require(rho1<rho<1)
    D=A*(Q('1.002')+A/(rho*sigma**2))
    epsilon=Q('.0005')
    U0=epsilon+D*b1
    require(D<=rho*Q('.1'))
    require((1-rho1)*eta*(b0-6)>t*b1*Q('.235'))
    require(c0-C>U0)
    def moment(U):
        q=1-(b1+U/Q('.1'))*(Q('1.001')+eta/(4*theta*sigma*sigma))/X0-theta*U/(eta*X0)
        I=(D*b1+rho*U)/Q('.16')
        return q,I
    U=U0/(1-rho)
    first=U
    for _ in range(24):
        q,I=moment(U)
        U=min(U,epsilon+ceilup(Q('.16')*max(0,Q(7,6)*I-q/3)))
    require(U==epsilon)
    require((b0-6)*eta/12>epsilon and c0*cross*(1-cross/4)>epsilon)
    q,I=moment(epsilon)
    require(q>Q('4.3')*I and Q('4.3')>Q('1.73')/3+2/Q('.54'))
    require((c0-Q('.11'))**2/c0>epsilon)
    S=(Q('.095')*(1-q)+Q('.10')*rootup((1-q)*epsilon/(eta*X0))+
        Q('.11')*rootup(epsilon*c1*I/Q('.11')))/c0
    require(S<Q('.43'))
    return U0,c0-C-U0,first,q,I,S

def phi(x):return x*lo(x)-x+1
L=Q('28.3')
require(hi((1+L/8)/Q('.14'))<L/8 and 1+Q('.14')*Q(43,57)<phi(3))
require(4/lo(3)<Q('3.65'))
r=L/Q('3.65')
require(hi(r**3/L/Q('.0071'))<r)
require(hi((1+r)/Q('.004'))<r and 1+Q('.004')*Q(43,57)<phi(Q('2.73')))
require(3*Q('.0071')*Q(43,114)<Q('.009'))
require(15*Q('.216')<5)
data=(Path(sys.argv[1]) if len(sys.argv)>1 else folder/'fifty-pair.log').read_text().splitlines()
require(data[-1]=='PASS all k=50..69')
entries=[line.split() for line in data if line.startswith('PARAM ')]
require([int(a[1]) for a in entries]==list(range(50,70)))
results=[]
for entry in entries:
    k=int(entry[1])
    v=scalar(k,*[Q(int(t),10**6) for t in entry[2:]])
    results.append(v)
for name,j,func in [('maximum first intercept',0,max),('minimum weak-row margin',1,min),
                    ('maximum first budget',2,max),('minimum low mass pair',3,min),
                    ('maximum inverse mass',4,max),('maximum scale total',5,max)]:
    print(name,format(float(func(v[j] for v in results)),'.9g'))
print('PASS all k=50..69. The displayed extrema are rounded diagnostics.')


