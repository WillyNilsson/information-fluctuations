#!/usr/bin/env python3
"""Diagnostics for the critical classical envelope and binary slope.

These computations check inequalities, channel witnesses and asymptotic formulas.
They are not global optimization certificates or replacements for written proofs.
JSON is printed to stdout; the script changes no other files.
"""

from __future__ import annotations

import json
import math
import platform

import mpmath as mp
import numpy as np
import scipy
from scipy.optimize import minimize_scalar


def phi(x):
    return x*mp.log(x)-x+1 if x else mp.mpf(1)


def entropy(q):
    return -sum(x*mp.log(x) if x else mp.mpf(0) for x in q)


def binary_entropy(x):
    return -(x*mp.log(x) if x else 0)-((1-x)*mp.log1p(-x) if x<1 else 0)


def kl(p,q):
    return sum(x*mp.log(x/y) for x,y in zip(p,q) if x)


def K(p):
    return p/(mp.log(1/p)-1+p)


def chi(p,t):
    return (p**(-t)-(1+t)+t*p)/(mp.log(1/p)-1+p)


def bisect(fun,lo,hi,iterations=650):
    flo=fun(lo)
    assert flo<=0 and fun(hi)>=0
    for _ in range(iterations):
        mid=(lo+hi)/2
        fm=fun(mid)
        if fm==0:
            return mid
        if fm<0:
            lo=mid
        else:
            hi=mid
    return (lo+hi)/2


def normalization(raw):
    vals=[mp.mpf(str(x)) for x in raw]
    total=sum(vals)
    return [x/total for x in vals]


def mixture_checks(rng):
    mp.mp.dps=100
    worst_ratio=mp.mpf(0)
    count=0
    for n in (2,3,7):
        for _ in range(60):
            u=normalization(rng.dirichlet(np.ones(n)))
            v=normalization(rng.dirichlet(np.ones(n)))
            p=mp.mpf(str(rng.uniform(0.00001,0.99999)))
            q=[(1-p)*a+p*b for a,b in zip(u,v)]
            ratio=kl(u,q)/(K(p)*kl(v,q))
            assert ratio<1
            worst_ratio=max(worst_ratio,ratio)
            count+=1
    sharp=[]
    for ptxt in ('1e-4','0.1','0.5','0.9'):
        p=mp.mpf(ptxt)
        for atxt in ('1e-3','1e-10','1e-40'):
            a=mp.mpf(atxt)
            u=[mp.mpf(1),mp.mpf(0)]
            v=[1-a,a]
            q=[1-p*a,p*a]
            ratio=kl(u,q)/(K(p)*kl(v,q))
            assert ratio<1
            sharp.append({'p':str(p),'new_mass':str(a),
                          'divergence_ratio_over_sharp_coefficient':str(ratio)})
    return {'random_pair_count':count,'largest_random_normalized_ratio':str(worst_ratio),
            'sharpness_sequences':sharp}


def random_capacity_checks(rng):
    records=[]
    for d in (3,5,8):
        for noise in (0.001,0.003,0.01):
            W=(1-noise)*np.eye(d)+noise*rng.dirichlet(np.ones(d),size=d)
            p=np.full(d,1/d)
            converged=False
            for step in range(4000):
                q=p@W
                costs=np.sum(W*np.log(W/q),axis=1)
                if max(costs)-min(costs)<1e-13:
                    converged=True
                    break
                p=p*np.exp(costs-max(costs))
                p=p/sum(p)
            assert converged
            C=float(p@costs)
            delta=C-math.log(d-1)
            assert delta>0
            floor=float(delta/math.log(d-1)*mp.lambertw(math.log(d-1)/(math.e*delta)))
            assert min(p)>floor
            moments=[]
            for t in (1.25,2.0,4.0):
                M=float(np.sum(p[:,None]*W*(W/q)**t))
                bound=1+C*sum(float(x*chi(mp.mpf(str(x)),mp.mpf(str(t)))) for x in p)
                assert M<=bound+1e-11
                moments.append({'t':t,'actual_moment':M,'row_KL_upper':bound})
            records.append({'d':d,'noise':noise,'iterations':step,
                            'capacity':C,'delta':delta,'prior':p.tolist(),
                            'row_divergence_spread':float(max(costs)-min(costs)),
                            'Lambert_prior_floor':floor,'moments':moments})
    return records


def critical_witnesses():
    mp.mp.dps=170
    records=[]
    for d in (3,5,8):
        m=d-1
        Cstar=mp.log(m)
        for power in (3,6,12,30,80):
            delta=mp.power(10,-power)
            z=-mp.expm1(-delta)
            C=Cstar+delta
            def cost(a):
                first=(1-a)*mp.log((1-a)/(1-z)) if a<1 else 0
                return first+a*mp.log(a/z)
            a=bisect(lambda u:cost(u)-C,z,mp.mpf(1))
            eta=z/a
            prior=[(1-eta)/m]*m+[eta]
            W=[[mp.mpf(i==j) for j in range(m)]+[mp.mpf(0)] for i in range(m)]
            W.append([(1-a)/m]*m+[a])
            q=[sum(prior[x]*W[x][y] for x in range(d)) for y in range(d)]
            costs=[kl(row,q) for row in W]
            row_error=max(abs(c-C) for c in costs)
            assert row_error<mp.mpf('1e-150')
            floor=delta/Cstar*mp.lambertw(Cstar/(mp.e*delta))
            assert eta>floor
            moments=[]
            for t in (mp.mpf('1.25'),mp.mpf(2),mp.mpf(4)):
                actual=sum(prior[x]*v*(v/q[y])**t
                           for x,row in enumerate(W) for y,v in enumerate(row) if v)
                row_bound=1+C*sum(p*chi(p,t) for p in prior)
                asym=Cstar**t*delta**(1-t)/mp.log(1/delta)**t
                lambert_scale=delta*floor**(-t)
                assert actual<=row_bound
                moments.append({'t':str(t),'moment':str(actual),
                                'moment_over_leading_asymptotic':str(actual/asym),
                                'moment_over_Lambert_scale':str(actual/lambert_scale),
                                'moment_over_row_upper':str(actual/row_bound),
                                'row_upper_over_leading_asymptotic':str(row_bound/asym)})
            records.append({'d':d,'delta_power':power,'rare_prior':str(eta),
                            'Lambert_prior_floor':str(floor),
                            'prior_over_floor':str(eta/floor),
                            'deletion_cost_over_K_times_C':str(delta/(K(eta)*C)),
                            'new_success_mass':str(a),
                            'max_row_divergence_error':str(row_error),'moments':moments})
    return records


def slope(r,t):
    r,t=mp.mpf(r),mp.mpf(t)
    if r==0:
        return mp.exp(t)-1
    if r==1:
        return t*(t+1)
    w=mp.exp(-1-r*mp.log(r)/(1-r))
    p=(w-r)/(1-r)
    return (p+(1-p)*r**(1+t)-w**(1+t))/(w**t*(-mp.log(w)-1+w))


def binary_channel(a,r):
    if a==0:
        return mp.mpf(0),None,None,None
    b=a*r
    q=1/(1+mp.exp((binary_entropy(a)-binary_entropy(b))/(a-b)))
    p=(q-b)/(a-b)
    W=[[1-a,a],[1-b,b]]
    prior=[p,1-p]
    output=[1-q,q]
    costs=[kl(row,output) for row in W]
    return (sum(x*y for x,y in zip(prior,costs)),prior,W,output)


def binary_exact_channels():
    mp.mp.dps=170
    records=[]
    for rtxt in ('0','0.005','0.25','0.9'):
        r=mp.mpf(rtxt)
        for power in (4,10,30):
            C=mp.power(10,-power)
            a=bisect(lambda u:binary_channel(u,r)[0]-C,mp.mpf(0),mp.mpf(1))
            actualC,prior,W,q=binary_channel(a,r)
            costs=[kl(row,q) for row in W]
            error=max(abs(c-C) for c in costs)
            assert error<mp.mpf('1e-140')
            assert min(prior)>1/mp.e
            moments=[]
            for t in (mp.mpf('1.25'),mp.mpf(2),mp.mpf(4)):
                M=sum(prior[x]*v*(v/q[y])**t for x,row in enumerate(W)
                      for y,v in enumerate(row) if v)
                B=slope(r,t)
                moments.append({'t':str(t),'actual_slope':str((M-1)/C),
                                'limiting_slope':str(B),
                                'slope_relative_error':str(abs((M-1)/C/B-1))})
            records.append({'r':str(r),'capacity_power':power,'channel_scale':str(a),
                            'prior':[str(x) for x in prior],
                            'max_row_divergence_error':str(error),'moments':moments})
    return records


def binary_scalar_diagnostics():
    mp.mp.dps=100
    records=[]
    grid=sorted(set([0.0,1.0]+list(np.linspace(0.001,0.999,120))
                    +list(np.exp(np.linspace(-60,-0.001,200)))))
    for t in (1.25,5/3,1.7,1.8,2.0,2.25,2.4,2.5,4.0):
        vals=[float(slope(r,t)) for r in grid]
        index=int(np.argmax(vals))
        best_r,best=grid[index],vals[index]
        success=None
        if 0<index<len(grid)-1:
            opt=minimize_scalar(lambda r:-float(slope(r,t)),method='bounded',
                                bounds=(grid[index-1],grid[index+1]),
                                options={'xatol':1e-30,'maxiter':600})
            success=bool(opt.success)
            if -opt.fun>best:
                best_r,best=float(opt.x),float(-opt.fun)
        records.append({'t':t,'best_grid_or_local_r':best_r,'best_value':best,
                        'local_optimizer_success':success,
                        'Z_endpoint':float(slope(0,t)),
                        'symmetric_endpoint':float(slope(1,t))})
    expansions=[]
    for t in (mp.mpf('1.25'),mp.mpf('1.8'),mp.mpf(2),mp.mpf(4)):
        z=mp.mpf('1e-6')
        symmetric=(slope((1-z)/(1+z),t)-t*(t+1))/z**2
        symmetric_formula=t**2*(t+1)*(3*t-5)/36
        assert abs(symmetric-symmetric_formula)<mp.mpf('1e-8')
        r=mp.mpf('1e-30')
        Zcoefficient=mp.exp(t)*(t-mp.e)+mp.e
        correction=Zcoefficient*r*mp.log(r)-(mp.e-1)*mp.exp(t)*r
        residual=(slope(r,t)-(mp.exp(t)-1)-correction)/r
        assert abs(residual)<mp.mpf('1e-20')
        expansions.append({'t':str(t),'symmetric_z2_coefficient':str(symmetric),
                           'symmetric_coefficient_formula':str(symmetric_formula),
                           'Z_log_coefficient':str(Zcoefficient),
                           'Z_expansion_residual_divided_by_r':str(residual)})
    return {'status':'grid_and_local_search_not_global_certificate',
            't_Z':str(mp.e+mp.lambertw(-mp.exp(1-mp.e))),
            'optimization':records,'endpoint_expansions':expansions,
            'explicit_t2_r_one_over_200':str(slope(mp.mpf(1)/200,mp.mpf(2)))}


def main():
    rng=np.random.default_rng(2026121402)
    result={'status':'diagnostics_not_formal_or_global_certification',
            'seed':2026121402,
            'versions':{'python':platform.python_version(),'numpy':np.__version__,
                        'scipy':scipy.__version__,'mpmath':mp.__version__},
            'sharp_mixture_comparison':mixture_checks(rng),
            'random_high_capacity_channels':random_capacity_checks(rng),
            'critical_generalized_Z_witnesses':critical_witnesses(),
            'binary_exact_capacity_channels':binary_exact_channels(),
            'binary_slope_diagnostics':binary_scalar_diagnostics()}
    print(json.dumps(result,indent=2,allow_nan=False))


if __name__=='__main__':
    main()
