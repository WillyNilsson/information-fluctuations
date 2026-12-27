"""Directed rational checks for extra-column estimates, Python 3."""
from fractions import Fraction as Q
import runpy
from pathlib import Path
logbounds=runpy.run_path(str(Path(__file__).with_name("low-check.py")))["logbounds"]

# Decimal strings for lower sigma, upper t, v (weak, general),
# and certified lower k (weak, general). A dash skips that case.
data = """
1    1.604 .914 1.594 .55 -
1.1  1.532 .753 1.345 .75 -
1.2  1.463 .618 1.127 .93 -
1.25 1.430 .559 1.028 1.01 .12
1.28125 1.4090 .523 .969 1.06 .1875
1.3  1.397 .504 .934 1.10 .27
1.3125 1.3888 .490 .912 1.12 .3125
1.375 1.3492 .428 .803 1.20 .5
1.4  1.334 .406 .762 1.25 .56
1.5  1.273 .319 .606 1.40 .84
1.6  1.215 .242 .465 1.53 1.09
1.7  1.158 .173 .335 1.66 1.34
1.8  1.104 .111 .215 1.78 1.57
1.85 1.0770 .081 .159 1.83 1.68
1.9  1.051 .053 .104 1.89 1.79
1.95 1.0253 .026 .051 1.94 1.89
1.98 1.0101 .011 .021 1.97 1.95
"""

for line in data.strip().splitlines():
    s,t,v,V,k,K=[Q(i) if i!='-' else None for i in line.split()]
    u=s/2
    q=1+u*(logbounds(u)[1]-1)
    assert 1<t and q < 1+t*(logbounds(t)[0]-1)
    # v > 2 atanh((t-1)/sqrt(2s)), V > positive root of 2(1-exp(-V))=sV.
    a=Q(int(float(2*s)**.5*10**6)-1,10**6)
    assert a*a<2*s and a>t-1
    assert logbounds((a+t-1)/(a-t+1))[1]<v
    assert 0<1-u*V and logbounds(1-u*V)[1] < -V
    for b,w,d in ((t,v,k),(t*t,V,K)):
        if d is None:continue
        L=s*(1+b)**2/(8*t)
        assert s-w*L>0 and (s-w*L)**2>L*(q+d)**2
    print("checked",s)
