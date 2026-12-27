"""Exact coefficient checks and a deterministic variant of other.cpp."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import runpy
import sys

module = runpy.run_path("../uniform-double/weak.py")
P, check = module["P"], module["check"]

# u and v enclose a trial argument l*u/v for the low comparison.
l = P({(1, 0): Q(77, 100)})
u = 1+l/2
v = u+l**2*(1+21*l/50)**2/13
xval = sum(2*Q(1, factorial(i+1))*l**i for i in range(1, 10)) + l**10/1000000
check("upper bound on x", l*(1+21*l/50)-xval, 2, 0)
A = sum(Q(i-1, factorial(i+1))*l**i for i in range(2, 10)) + l**10/1000000
coef = [Q(1)]
for n in range(1, 11):
    coef.append(-sum(coef[j]/(n-j+1) for j in range(n)))
B = sum(-2*coef[i]*(l*u)**i*v**(10-i) for i in range(2, 11))
check("improved lower bound on q", B-A*v**10, 4, 0)

x = P({(1, 0): Q(1)})
b = P({(0, 1): Q(1)})
s = x*Q(69, 80)
p = (Q(1, 4)-s/24+s**2/96)*(Q(7, 5)*Q(100, 123)**2+s*Q(50, 123))
check("strong high", Q(2, 7)-p, 0, 0)
r = b*x
t = 1+x/2
D = 1-b/10-6*b**2/5
T = 1+r/2
B = 1+x*D/2
q = t+x**2/13
E = 1+(2+x)*b*sum((-1)**(j+1)*r**(j-2)/j for j in range(2, 10))
check("improved weak balance", D*(1-256*b*D/361)-(1+8*r*D/19)*E, 0, 1)
check("improved weak contact", 12*t*q**3*(q-r*B)
      -B**2*(2*B*T-q*(x-r))*T*(6*q**2-3*q*r*B-r**2*B**2), 1, 0)

if len(sys.argv) > 1:
    src = Path("../uniform-double/other.cpp").read_text()
    for old, new in [
        ("2.5/H", "2./H"),
        ("2.5/x", "2./x"),
        ("1.125,1.5", "1.25,1.5"),
        ("1.0625,54", "1.,54"),
        ("arithmetic_check();", r"""arithmetic_check();
    I w=3.125,E=exneg(w);
    require((exneg(-1)*sq(1-E)/(w-1+E)).r<1.25,"crossing parameter");
    require(exneg(w*(1-E)/(w-1+E)-2).r<2,"crossing high");
    I l=I(77)/100;
    require((exneg(-l)-1-1.5*l).l>0,"log displacement");
    I u=.625,v=1+ln(u);
    require(v.l>0&&(sq(v)-sq(u)*u).l>0,"matched root");
    I t=1+I(69)/160;
    require((t*ln(t)-t-u*ln(u)+u).l>0,"matched cost");
    puts("PASS scalar endpoints");"""),
    ]:
        if src.count(old) != 1:
            raise ValueError(f"Unexpected source while replacing {old!r}")
        src = src.replace(old, new)
    Path(sys.argv[1]).write_text(src)
