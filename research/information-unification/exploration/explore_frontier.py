"""Uncertified numerical exploration of the qubit V/D resource frontier."""
import json
import math
import numpy as np
from scipy.optimize import differential_evolution, minimize_scalar


def logcosh(z):
    z = abs(z)
    return z + math.log1p(math.exp(-2*z)) - math.log(2)


def values(b, delta, q):
    r = math.tanh(b/2)
    c = math.sqrt(max(0., b*b+delta*delta-2*b*delta*q))
    # Stable separation of the linear logcosh contribution.
    cdiff = delta*(delta-2*b*q)/(c+b) if c+b else 0.
    d = .5*(cdiff+r*delta*q) + math.log1p(math.exp(-c))-math.log1p(math.exp(-b))
    v = delta*delta*(1-r*r*q*q)/4
    if d <= 1e-14:
        # Local ratio only for genuinely small perturbation.
        if delta < 1e-5:
            cb = 2*r/b if b else 1.
            num = 1-r*r*q*q
            den = (1-r*r)*q*q+cb*(1-q*q)
            return 2*num/den if den else 0., d, v, c
        return 0., d, v, c
    return v/d, d, v, c


def solve(bmax, dmax):
    def obj(x):
        return -values(x[0],x[1],x[2])[0]
    sol=differential_evolution(obj,[(0.,bmax),(1e-5,dmax),(-1.,1.)],
        tol=1e-10,polish=True,seed=71113,popsize=22,maxiter=1500)
    b,d,q=sol.x
    r,mean,var,c=values(b,d,q)
    return dict(B=bmax,Delta=dmax,ratio=r,b=b,delta=d,q=q,sigma_gap=c,D=mean,V=var,
                local=bmax/math.tanh(bmax/2),success=bool(sol.success))


if __name__=='__main__':
    rows=[]
    for b in [.1,.5,1.,2.,4.,8.,12.]:
        for d in [.1,.5,1.,2.,4.,8.]:
            rows.append(solve(b,d))
    print(json.dumps(rows,indent=2))
