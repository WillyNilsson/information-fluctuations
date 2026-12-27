"""Exact rational certificate for the ternary local versus global example."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run without -O")

def log_interval(a):
    assert a > 0
    z = (a - 1) / (a + 1)
    if z < 0:
        lo, hi = log_interval(1 / a)
        return -hi, -lo
    m = 38
    total = sum(2 * z ** (2*i+1) / (2*i+1) for i in range(m))
    err = 2 * z ** (2*m+1) / ((2*m+1) * (1-z*z))
    return total, total + err

def divergence(u, v, side):
    return u*log_interval(u/v)[side]+(1-u)*log_interval((1-u)/(1-v))[side]

h = F(49, 10)
n = 2
v = h/(n+h)
rank1 = F(1, 3)
Cl, Cu = (divergence(v, rank1, i) for i in (0, 1))
assert F(".295678196640") < Cl <= Cu < F(".295678196641")
t0, t1 = log_interval(h)
alo, ahi = (h-1)/t1, (h-1)/t0
blo, bhi, flo, fhi = h-ahi, h-alo, alo-1, ahi-1
glo, ghi = alo**2/h-1, ahi**2/h-1
assert blo > fhi >= flo > 0 and ghi >= glo > 0
neg = n*bhi-h*flo
assert neg < 0
upper = glo*neg + (n*n-1)*(bhi-flo)**2/(4*flo)
assert upper < -F(1,1000)
print("PASS symmetric second variation is strictly negative in all directions")
z, y = F(3,10), F(61,500)
xl, xu = F(".67351296897"), F(".67351296898")
tl, tu = F(".82870966233"), F(".82870966234")
assert y < z < xl < xu < 1 and F(1,n) < tl < tu < 1
assert divergence(xl,z,1)<Cl and divergence(xu,z,0)>Cu
def B(t,side):
    return divergence(y,z,side)+(1-y)*divergence(t,F(1,n),side)
assert B(tl,1)<Cl and B(tu,0)>Cu
pl, pu = (z-y)/(xu-y), (z-y)/(xl-y)
assert 0 < pl < pu < 1
def lower(a,b):
    return pl*a*a/z + pl*(1-b)**2/(1-z)
def right(a,b):
    return y*y/z + (1-y)**2*n/(1-z)*(a*a+(1-b)**2/(n-1))
sym = 3*(h*h+n)/(h+n)**2
gaplo = lower(xl,xu)+(1-pu)*right(tl,tu)-sym
gaphi = pu*(xu*xu/z+(1-xl)**2/(1-z))+(1-pl)*right(tu,tl)-sym
assert F(".0000039760") < gaplo <= gaphi < F(".0000039764")
print("PASS capacity lies in (.295678196640, .295678196641) nats")
print("PASS gain lies in (.0000039760, .0000039764)")
