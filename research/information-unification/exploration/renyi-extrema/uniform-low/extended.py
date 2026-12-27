"""Rational scalar checks for the all-low argument from 600 to 22,026."""
from pathlib import Path
import sys
from fractions import Fraction as Q
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'all-d'))
from crossover import require, lo, hi, pot
def check(a):
    require(a)
rows=[list(map(int,l.split())) for l in (root.parent/'uniform'/'bands.tsv').read_text().splitlines() if l.strip()]
sets=[
 # first,last, b lower, b/log lower x10, c lower x1000, first knot x1000, value x1000, p0 upper x100
 (600,700,91,142,149,1315,50,32),
 (700,900,104,158,143,1210,104,32),
 (901,1600,130,190,134,1210,104,32),
 (1600,4000,214,287,120,1140,122,23),
 (4000,22027,480,570,99,1090,123,14),
]
check(rows[6][0]==600 and rows[-1][1]==22027)
check(hi(22027)<Q('10.001') and hi(22026)<10 and lo(901)>Q('6.8'))
for start,end,b0,r,c,T1,g2,pmax in sets:
    K=Q('.4')*pot(start+1)[0]/hi(start)
    if start>=901:
        check(K>Q('7.70') and Q('.35')*pot(start+1)[0]/hi(start)>Q('6.7'))
        check((Q('.24')+Q('.035')*K)/(Q('.24')+K*(1-2/pot(start+1)[0]))<Q('.07'))
        check((Q('2.24')+Q('.035')*K)/(Q('.24')+K*(1-2/pot(start+1)[0]))<Q(pmax,100))
    last=start
    for i,(l,m,t,step,A0,tau0) in enumerate(rows[6:]):
        if m<=start or l>=end:continue
        L=hi(min(m,end));theta=Q(t,10000);rho=Q(step,10000)
        s=max(l,start);u=min(m,end)
        check(s==last and s<u);last=u
        b=(s-Q(1,s)-theta)/hi(s)-2
        check(b>b0 and b/(hi(s)+rho)>Q(r,10))
        check(((u-Q(1,u)-theta)/L-2)/u>Q(c,1000))
        v,g=(126,50) if l<700 else (115,104) if l<1600 else (108,122) if l<4000 else (103,123)
        check(g==g2)
        for a,b1 in zip([v,160,220,290,440,730,1035],[T1,1680,2310,3040,4600,7615,10800]):
            check(Q(a,100)*(1+rho)+1/b<Q(b1,1000))
        check(A0>=855 and theta/L>(Q('.0076') if start<901 else Q('.015')))
    check(last==end)
    print(start,end,'verified')
# Admissible mass envelopes.
check(pot(601)[0]>Q('93.6') and pot(901)[1]<133 and pot(22028)[1]<2204)
check((Q('1.21')*133+Q('.25'))<162 and (Q('1.21')*2204+Q('.25'))<2668)
check((Q('.64')+Q('.1')*Q('93.6'))>=10)
check(Q('.92')**2>Q('.84'))
check(Q(320,1036)<Q('.32') and Q(64,1000)<Q('.08'))
# p0 h0 bounds, respectively .24 and .17 for the first two bands.
def negdisc(a,b,c):
    a,b,c=map(Q,(a,b,c));check(a<0 and b*b<4*a*c)
negdisc(-128,256-64-Q('.24')*18,128-Q('.24')*1000)
negdisc(-9,64-18-Q('.17')*101,128-Q('.17')*1000)
# Skew potential for the remaining bands.
check(Q('.525')*(1-Q(2,132))>Q('.51'))
negdisc('-.35','.4',-Q('.51')*Q('.43')-Q('.4')*Q('.035'))
# p0<=.07+.125 s0 below s0=2, positive.
negdisc('-.125','.18','-.11')
# If p0 >= .25/(2+w), either inequality below would be impossible.
K=Q('7.7');w=Q('4.8')
check(Q('.25')-Q('.035')*(2+w)>0)
check((Q('.01')*w-Q('.24')-Q('.035')*K)*(2+w)+Q('.25')*(Q('.24')+Q('.99')*w+K)>0)
check(Q('.02')*w+Q('.0275')-Q('.035')*K<0)
# Cubic at 4.8 and the signs of its next three coefficients.
a,b,c,d=Q('.01'),Q('.0475'),Q('-.365'),Q('-.84')+Q('.0625')*Q('6.7')
check(a*w**3+b*w**2+c*w+d>0 and 3*a*w**2+2*b*w+c>0 and 3*a*w+b>0)

# Price bounds via a negative discriminant.
check(hi(Q('2.718'))<1 and hi(Q('.367'))<-1)
def Gtest(rows,D,N,M,A,B):
    D,N,M,A,B=map(Q,(D,N,M,A,B))
    # p0 <= (N-Mw)/(A+Bw)
    for l,a in rows:
        l,a=Q(l),Q(a)
        r=Q('.84')*a*l/(D+l)
        negdisc(-M,N-(1-a)*M-r*B,(1-a)*N-r*A)
Gtest([('.718','4.8'),(5,'2.5')],162,'.64','.09',10,'1.01')
Gtest([('.718','19.5'),(3,15),(8,12),(12,10),(16,9),(100,'3.8')],2668,'.24','.01','.24','.99')
for H,F,rows2,sa,T,cap in [
   (21,'2.5',[(5,'4.8')],14,7,'.24'),
   (45,9,[(3,'19.5'),(8,15),(12,12),(16,10)],24,10,'.25')]:
    check(H*(lo(H)-3)/(lo(H)+1)+Q('2.367')>Q(F))
    for l,cap1 in rows2:
        check(H-(2*H-2-l)/lo(H)-l+Q('.367')>Q(cap1))
    check((2*H-2)/lo(H)<sa)
    # For H>10, monotonicity of [2(H-1)/log H-2-T]/H up to the listed H.
    check(18/lo(10)<9 and 2*H/lo(H)**2<T+2)
    check(((2*H-2)/lo(H)-2-T)/H<Q(cap))
# At s>=12 or 24 the lower bound on G excludes prices at most 3 on the indicated ray.
for s,a in [(12,5),(24,Q('19.5'))]:
    H=s+3+a
    check(2*(H-1)-s*lo(H)<3)
# H<64 for s<=12 or s<=24 with lambda<=3.
check((64-Q(1,64))/hi(64)>12 and 126-24*hi(64)>3)
# Price above 150 on retained rows with s>=50.
check(50*(Q('4.5')-lo(175))<2-Q('19.5'))
check(175-50-Q('19.5')>100 and 50*(Q('5.2')-lo(210))<2-5)
check(210-50-5>150)
# x lambda / Delta <= 1/d when s>=9 or s>=12.
for S,d in [(9,Q('2.6')),(12,3)]:
    check(d*(1-Q(2,S))>1 and lo(d*(S-2))-(1+d)*(1-Q(2,S))>0)
    check(S>2*(1+d))
# Large gap constants.
check(Q('3.42')-lo(12*Q('1.71'))<Q(5,12))
check(Q('.96')**2/(Q('.099')*Q('1.71')*Q('.71'))<Q('7.8'))
check(Q('.078')<Q('.8')/Q('10.001'))
for cap,C,top,rho,eps in [('0.143','.24',14,'.000027','.000019'),('.099','.25',24,'.0022','.0021')]:
    check(hi(Q(top,top-2)/Q(rho))<Q(150,top))
    f=1/(Q(cap)*Q('4.2')*Q('3.2'))
    check(f<1 and f*(1+Q(C))*Q(rho)<Q(eps))
# Chord and tail bounds.
check(hi(149)>0 and lo(149)>5)
check(Q('1.09')*91>2*(149-1)/Q(5))
check(Q('1.3')-Q('.00025')*625>1 and Q('.1')*625/Q('10.001')>1)
check(Q('.16')*2/130+Q('.02')*Q('.32')+Q('.0021')<Q('.015'))
# First two bands. after including weak prices all removed x<=12.
check(Q('1.6')*Q('.16')*79>hi(900))
check(Q('.16')*2/91+Q('.02')*Q('.19')+Q('.000019')<Q('.0076'))
check(10*Q('.02')+Q('.16')<1)
print('All scalar checks passed.')

