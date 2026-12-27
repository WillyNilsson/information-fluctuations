"""Independent finite-band bookkeeping audit, without replaying the expensive price grid."""
from fractions import Fraction as Q
from pathlib import Path
from math import floor, ceil
from sys import path

root = Path(__file__).resolve().parents[1]
path.insert(0,str(root/'all-d'))
from crossover import require, lo, hi

directory = root / 'uniform'
rows = [tuple(map(int,v.split())) for v in (directory/'bands.tsv').read_text().splitlines() if v]
require(len(rows) == 20)
counter = 0
min_sep = Q(1)
last = 428
metadata = []
for a,b,th,step,A,T in rows:
    require(a==last and b>a)
    last=b
    theta,rho = Q(th,10000),Q(step,10000)
    require(0<=theta<=Q('.5') and 0<rho<=Q('.045'))
    w_min = 1 - (2*hi(a)+theta)/a - Q(1,a*a)
    wp_max = (2*hi(a)-2+theta)/a + Q(2,a*a)
    require(w_min>Q('.97') and hi(b)*wp_max<w_min)
    require(1/w_min+2*wp_max/w_min**2<Q('1.12'))
    require(2/(a*a*lo(a))+2*(1+Q(1,a*a))/lo(a)**2<Q('.06'))
    require(w_min/hi(b)>Q('.096'))
    require(Q('.06')*rho*rho/8<Q('.001')*w_min/hi(b))
    knots = (126 if a<700 else 115 if a<1600 else 108 if a<4000 else 103,160,220,290,440,730,1035)
    n = a
    prev = None
    while True:
        counter+=1
        metadata.append((n, th, step, A, T))
        coeff = n-Q(1,n)-theta
        x1,x2=coeff/hi(n)-2,coeff/lo(n)-2
        current = []
        for t in (54,)+knots:
            l,r=x1*t/100,x2*t/100
            require(ceil(l)==ceil(r))
            min_sep=min(min_sep,l-floor(l),ceil(r)-r)
            current.append(2+ceil(r))
        require(all(6<x<y<524288 for x,y in zip(current,current[1:])))
        require(prev is None or all(x<=y for x,y in zip(prev,current)))
        prev=current
        if n==b:
            break
        m=min(b,n+floor(n*rho))
        require(n<m and Q(m,n)/2<Q('.54'))
        n=m
require(last==22027 and counter==170)
require(min_sep>Q('1e-8'))
require(lo(last)>10)
lines = (directory / 'bands.log').read_text().splitlines()
require(len(lines) == counter+1)
for row,line in zip(metadata,lines):
    tokens=line.split()
    require(tuple(map(int,tokens[1:10:2]))==row)
    require(all(Q(v)>0 for v in tokens[-3:]))
print('PASS 20 consecutive bands. 170 positive endpoint log entries.')
print('PASS 1360 ordered knots and indicator ceilings. Minimum distance from an integer >',float(min_sep*Q(9999,10000)))
print('PASS reciprocal and affine chord constants, q drift and interval overlap.')

