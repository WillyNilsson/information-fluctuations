"""Exact consequences of the signed floors. Decimal values below are rationals."""
from fractions import Fraction as Q
from pathlib import Path

root = Path(__file__).resolve().parent
data = (root.parent / 'uniform-small' / 'all.log').read_text().splitlines()
B = {int(line.split()[0]): Q(int(line.split()[1]),10**9)
     for line in data if line and line[0].isdigit()}
# inclusive endpoints, eta, C, minimum C+eta*B, and strict E bound, in thousandths
bands = [(70,99,201,395,3742,401), (100,126,190,250,4401,300),
         (127,172,170,290,4764,284), (173,184,158,330,5645,247),
         (185,219,151,370,5731,251)]


def positive(a, b, c, xmax):
    vals = [c, (a*xmax+b)*xmax+c]
    if a>0 and 0 < -b/(2*a) < xmax:
        vals.append(c-b*b/(4*a))
    assert min(vals)>0, (a,b,c,xmax,min(vals))


for lo, hi, *params in bands:
    eta,C,D,E = (Q(v,1000) for v in params)
    assert min(C+eta*B[k] for k in range(lo,hi+1)) > D
    for sign in [1,-1]:
        # v = s0 when positive, -s0 otherwise
        # numerator C+a*v, denominator D+e*v
        a,e,end = (1,-eta,2) if sign==1 else (-Q('.10'),Q('.90')+eta,10*C)
        assert D+e*end>0
        # (2 - sign*v)*(C + a*v) < E*(D+e*v)
        positive(sign*a,E*e-2*a+sign*C,E*D-2*C,end)
        # Compare with looser bridge envelopes.
        if lo>=127:
            d0 = Q('6.15') if lo>=173 else Q('5.8')
            A,F = (Q('1.30'),Q('.16')) if sign==1 else (-Q('.10'),Q('1.04'))
            C0 = Q('.72')
            positive(A*e-a*F,C0*e+A*D-C*F-a*d0,C0*D-C*d0,end)
    print(f"k = {lo}..{hi}, E < {float(E):.3f}, D > {float(D):.3f}")
