"""Finite exact rational tests for the prior penalty used in the written argument."""
from fractions import Fraction as F
def expneg(x):
    t = s = F(1)
    for i in range(1,51):
        t = -t*x/i
        s += t
    return s+t*(-x)/51,s

def prior(w):
    # H = (a+(1-a²)w)/a² = w/a² + 1/a - w.
    xlo,xhi=expneg(w)
    return w/(1-xlo)**2-1/(1-xhi)-w

def q(w):
    return max((w+F('.111')-t)/(1+(w+b)/F('5.30'))
               for t,b in [(F('.02'),F('3.65')),(F('.10'),F('2.04'))])

low=min(prior(F(i+1,50))+q(F(i,50))-F('.154') for i in range(200))
assert low>F('.35')
assert q(F(4))-1-F('.154')>F('.35')
print('200 prior intervals, minimum lower bound',float(low),'and tail',float(q(F(4))-1-F('.154')))
