"""Rational endpoint estimates at log k=20 in single.md."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'all-d'))
from crossover import Q,lo,hi,require
def neg(x):
    a=s=Q(1)
    for i in range(1,81):
        a=a*x/i
        s+=a
    return 1/s
l=Q(20)
a=neg(l)
require(l/(l-1)<Q('1.053') and hi(2)<Q('.7'))
require(2/(l-Q('1.7'))<Q('.11') and 1/Q('.89')<3*lo(3)-2)
require(2/(l-Q('.7'))+8*a<Q('.11'))
require(Q('.445')/(Q('.445')+Q('1.053')/l+2*a)>Q('.89'))
require(l/(Q('.89')*(l-Q('1.7')))<Q('1.23'))
require(1-Q('1.23')/l-2/(Q('.5')/(l*a)-2)**2>Q('.937'))
require(4*l*a+l/(l-Q('1.7'))<Q('1.1'))
require((Q('1.053')+l*a)/(l-Q('.7'))+Q('1.1')/Q('.937')<Q('1.25'))
require(Q('1.25')*Q('1.3')**2*l*neg(Q('.3')*l)<1 and hi(Q('3.77'))<Q('.07')*l)
def upper(z,d):
    coeff=1-Q('1.23')*z*d/Q('.937')
    require(coeff>0)
    return (Q('1.053')+l*a+z*l*l*a*(4+Q('1.23')/l)/Q('.937'))/coeff
require(upper(Q('1.3'),neg(1))<Q('2.9'))
require(upper(Q('1.07'),neg(1))<Q('2.21'))
for prev,w,nxt in [(Q('2.21'),Q('.20'),Q('1.19')),(Q('1.19'),Q('.37'),Q('1.07'))]:
    v=w*l
    require(Q('.445')/prev>w)
    require(upper(Q('1.07'),v*neg(v))<nxt)
require(Q('.445')/Q('1.07')>Q('.415'))
require((Q('.445')+a+Q('1.07')/l)/Q('.89')<Q('.57'))
require(Q('.57')*l*neg(Q('.415')*l)<Q('.003'))
require(Q('.996')*(1-Q('.7')/l)>Q('.961'))
require(Q('.961')-(Q('1.07')-Q('.996'))/l-2*a>Q('.957'))
require(Q('.957')/Q('1.07')>Q('.89'))
require((Q('.957')+a+Q('1.07')/l)/Q('.89')<Q('1.15'))
v=Q('.89')*l
require(l*l*neg(v)<Q('.000008') and l**3*a<Q('.000017'))
require(Q('1.15')*l*l*neg(v)<Q('.02'))
require(l*l*a+Q('1.07')/Q('.937')*((4+Q('1.23')/l)*l**3*a+Q('1.23')*Q('1.07')*Q('.89')*l*l*neg(v))<Q('.02'))
require(lo(Q('.961'))>-Q('.04'))
require(Q('.04')/(1-2*a)+2*l*a/(1-2*a)<Q('.06'))
require((Q('1.07')*(1+Q('.9')/l)+a)/Q('.89')*Q('1.106')<Q('1.5'))
require(lo(Q('1.106'))>Q('.1'))
require(Q('.93')*(l-Q('1.04'))-Q('.5')>Q('.85')*l)
require((Q('.85')-2/l)/(Q('1.053')+Q('.85')*l*l*a)>Q('.65'))
require(Q('1.01')*(Q('.996')-2*l*a)>1)
require(Q('.65')*l-2*Q('1.01')/3>Q('.5')*l)
require(Q('1.01')/(Q('.25')*l)<Q('.54'))
print('PASS: large-alphabet one-exception margins.')

