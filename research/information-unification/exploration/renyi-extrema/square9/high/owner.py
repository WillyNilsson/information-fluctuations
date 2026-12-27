"""Finite rational checks for owner.md. Run Python 3 with assertions enabled."""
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
    zs=[('.02','3.833'),('.05','2.916'),('.1','2.223'),('.2','1.530')]
    return max((w+F('.155')-F(t))/(1+(w+F(b))/F('5.16')) for t,b in zs)

def logsmall(x):
    assert 1 <= x <= 2
    t = (x-1)/(x+1)
    return sum(2*t**(2*i+1)/(2*i+1) for i in range(12))
log2=logsmall(F(2))

def loglower(x):
    k=0
    while x>2:
        x /= 2
        k += 1
    return logsmall(x)+k*log2

def fval(y,alpha):
    if not y:
        return F(0)
    return (1+y)*loglower(1+y)/y - 1 - alpha*y

def exppos(x):
    assert x>=0
    s=t=F(1)
    for i in range(1,13):
        t *= x/i
        s += t
    return s

def small_error(a,b):
    # F is increasing, F(y)/y decreasing, on this box.
    a0=F('.0015')
    lo=fval(a,a0)
    ll=fval(b,a0)/b
    return (F('.0498')/exppos(lo))**4 / ll**5

def large_error(a,b,B):
    a0=F('.015')
    lo=fval(a,a0)
    ll=fval(b,a0)/b
    return F('1.003')*max(F('.5'),B-lo)**2/(4*ll)

if __name__ == '__main__':
    low=min(prior(F(i+1,250))+q(F(i,250))-F('.214') for i in range(1000))
    assert low>F('.334')
    assert q(F(4))-1-F('.214')>F('.334')
    print('1000 prior intervals, minimum lower bound',float(low),'and tail',float(q(F(4))-1-F('.214')))
    edges=[F(i,100) for i in range(100)]+[F(i,20) for i in range(20,120)]+[F(i,5) for i in range(30,251)]
    boxes=list(zip(edges,edges[1:]))
    worst=max(small_error(a,b) for a,b in boxes)
    print('small error',len(boxes),'boxes. Fourth root of worst bound',float(worst)**.25)
    assert worst<F('.122')**4
    for B,target in [('2.212','3.2'),('1.52','2')]:
        worst=max(large_error(a,b,F(B)) for a,b in boxes if b<=30)
        print('large error',B,'worst bound',float(worst))
        assert worst<F(target)
