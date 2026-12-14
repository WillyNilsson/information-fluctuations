#!/usr/bin/env python3
"""Deterministic diagnostics for the supercritical capacity frontier.

No numerical result here is a proof of global optimization. The independent
searches are designed to expose a wrong optimizer or a broken capacity witness.
Run with Python, NumPy, SciPy and mpmath; JSON is printed to stdout only.
"""

from __future__ import annotations

import json
import math
import platform

import mpmath as mp
import numpy as np
import scipy
from scipy.optimize import brentq, minimize


def entropy(q: np.ndarray) -> float:
    q = np.asarray(q)
    pos = q > 0
    return float(-np.sum(q[pos] * np.log(q[pos])))


def epsilon_at(d: int, C: float) -> float:
    if abs(C - math.log(d)) < 1e-14:
        return 1.0 / d
    def fun(e: float) -> float:
        return entropy(np.array([e, 1-e])) + (1-e)*math.log(d-1) - C
    return float(brentq(fun, 1e-300, 1/d, xtol=2e-15, rtol=2e-14))


def extremal_spectrum(d: int, C: float) -> np.ndarray:
    e = epsilon_at(d, C)
    return np.array([e] + [(1-e)/(d-1)]*(d-1))


def spectral_checks(rng: np.random.Generator) -> dict:
    records = []
    max_search_excess = -math.inf
    max_multiplicity_excess = -math.inf
    max_raw_entropy_deficit = 0.0
    search_failures = 0
    searches = 0
    for d in (2, 3, 5, 8):
        bottom, top = math.log(d-1), math.log(d)
        for portion in (0.05, 0.4, 0.9):
            C = bottom + portion*(top-bottom)
            qstar = extremal_spectrum(d, C)
            for t in (1.25, 2.0, 4.0):
                target = float(np.sum(qstar**(1-t)))
                # Check every two-value stationary multiplicity separately.
                candidate_values = []
                for k in range(1, d):
                    def ent_a(a: float) -> float:
                        b = (1-k*a)/(d-k)
                        return entropy(np.array([a]*k + [b]*(d-k))) - C
                    a = brentq(ent_a, 1e-300, 1/d, xtol=2e-15, rtol=2e-14)
                    b = (1-k*a)/(d-k)
                    value = k*a**(1-t)+(d-k)*b**(1-t)
                    candidate_values.append(value)
                    max_multiplicity_excess = max(max_multiplicity_excess, value/target-1)
                # Independent full-simplex constrained optimization.
                # The entropy-derived spectral floor is a proved constraint.
                floor = qstar[0]*0.999999
                best = -math.inf
                for start_index in range(5):
                    if start_index == 0:
                        start = qstar.copy()
                    else:
                        raw = rng.dirichlet(np.ones(d))
                        mix = 1.0
                        start = raw
                        while entropy(start) < C or min(start) < floor:
                            mix *= 0.5
                            start = mix*raw+(1-mix)/d
                    def objective(q: np.ndarray) -> float:
                        return -float(np.sum(q**(1-t)))/target
                    def gradient(q: np.ndarray) -> np.ndarray:
                        return (t-1)*q**(-t)/target
                    constraints = [
                        {"type":"eq", "fun":lambda q: np.sum(q)-1,
                         "jac":lambda q:np.ones_like(q)},
                        {"type":"ineq", "fun":lambda q: entropy(q)-C,
                         "jac":lambda q:-np.log(q)-1},
                    ]
                    opt = minimize(objective, start, jac=gradient, method="SLSQP",
                                   bounds=[(floor, 1.0)]*d,
                                   constraints=constraints,
                                   options={"ftol":1e-12,"maxiter":600})
                    searches += 1
                    feasible = abs(sum(opt.x)-1) < 1e-7 and entropy(opt.x) >= C-1e-8
                    if not opt.success or not feasible:
                        search_failures += 1
                    if feasible:
                        # SLSQP can slightly violate an active entropy constraint.
                        # Project toward the uniform law before scoring the
                        # candidate, rather than treating an infeasible excess
                        # at a singular inverse power as a counterexample.
                        candidate = opt.x / sum(opt.x)
                        deficit = max(0.0, C-entropy(candidate))
                        max_raw_entropy_deficit = max(max_raw_entropy_deficit, deficit)
                        if deficit > 0:
                            alpha = brentq(lambda z:entropy((1-z)*candidate+z/d)-C,
                                           0.0, 1.0, xtol=2e-15)
                            candidate=(1-alpha)*candidate+alpha/d
                        value = float(np.sum(candidate**(1-t)))
                        best = max(best, value)
                        max_search_excess = max(max_search_excess, value/target-1)
                records.append({"d":d,"C":C,"t":t,"epsilon":float(qstar[0]),
                                "exact_formula":target,"best_numerical":best,
                                "stationary_multiplicity_values":candidate_values})
    assert max_multiplicity_excess < 1e-8
    assert max_search_excess < 1e-8
    return {"search_count":searches,"optimizer_failures":search_failures,
            "max_relative_search_excess":max_search_excess,
            "max_relative_stationary_excess":max_multiplicity_excess,
            "max_raw_entropy_deficit_before_feasibility_projection":max_raw_entropy_deficit,
            "records":records}


def fourier_checks(rng: np.random.Generator) -> list[dict]:
    records = []
    for d in (2, 3, 5):
        C = math.log(d-1)+0.4*(math.log(d)-math.log(d-1))
        q = extremal_spectrum(d,C)
        states=[]
        for x in range(d):
            ket=np.sqrt(q)*np.exp(2j*np.pi*x*np.arange(d)/d)
            states.append(np.outer(ket,ket.conj()))
        sigma=sum(states)/d
        sig_eval,sig_vec=np.linalg.eigh(sigma)
        logsig=(sig_vec*np.log(sig_eval))@sig_vec.conj().T
        row_costs=[float(-np.trace(rho@logsig).real) for rho in states]
        max_random_capacity=-math.inf
        for _ in range(150):
            prior=rng.dirichlet(np.ones(d))
            avg=sum(p*rho for p,rho in zip(prior,states))
            max_random_capacity=max(max_random_capacity,entropy(np.maximum(np.linalg.eigvalsh(avg),0)))
        moments=[]
        for t in (1.25,2.0,4.0):
            inv=(sig_vec*sig_eval**(-t))@sig_vec.conj().T
            measured=sum(np.trace(rho@inv).real for rho in states)/d
            target=float(np.sum(q**(1-t)))
            moments.append({"t":t,"matrix_moment":float(measured),"formula":target,
                            "relative_error":float(abs(measured/target-1))})
            assert abs(measured/target-1)<1e-10
        assert max(abs(x-C) for x in row_costs)<1e-12
        assert max_random_capacity<=C+1e-12
        records.append({"d":d,"capacity":C,"spectrum":q.tolist(),
                        "average_offdiagonal_norm":float(np.linalg.norm(sigma-np.diag(q))),
                        "max_equal_row_cost_error":max(abs(x-C) for x in row_costs),
                        "max_random_prior_information":max_random_capacity,
                        "moments":moments})
    return records


def bisect_mp(fun, lo, hi, iterations=430):
    flo=fun(lo)
    for _ in range(iterations):
        mid=(lo+hi)/2
        fmid=fun(mid)
        if fmid==0:
            return mid
        if (flo<0)==(fmid<0):
            lo, flo=mid,fmid
        else:
            hi=mid
    return (lo+hi)/2


def mp_entropy(q):
    return -sum(x*mp.log(x) if x else mp.mpf(0) for x in q)


def classical_endpoint_checks() -> list[dict]:
    mp.mp.dps=110
    out=[]
    m=2
    C=mp.log(m)  # Equality endpoint absent from the source theorem statement.
    for k in (10,30,100):
        eta=mp.exp(-k)
        def cost(e):
            first=(1-e)*mp.log((1-e)/(1-eta*e)) if e<1 else mp.mpf(0)
            return first+k*e
        e=bisect_mp(lambda z:cost(z)-C,mp.mpf(0),mp.mpf(1))
        c0=C+mp.log1p(-eta*e)
        def symmetric_capacity(u):
            row=[u+(1-u)/m]+[(1-u)/m]*(m-1)
            return mp.log(m)-mp_entropy(row)
        u=bisect_mp(lambda z:symmetric_capacity(z)-c0,mp.mpf(0),mp.mpf(1))
        W=[]
        for i in range(m):
            W.append([u*(i==j)+(1-u)/m for j in range(m)]+[mp.mpf(0)])
        W.append([(1-e)/m]*m+[e])
        prior=[(1-eta)/m]*m+[eta]
        output=[sum(prior[x]*W[x][y] for x in range(m+1)) for y in range(m+1)]
        row_costs=[sum(v*mp.log(v/output[y]) for y,v in enumerate(row) if v) for row in W]
        max_error=max(abs(z-C) for z in row_costs)
        assert max_error<mp.mpf('1e-95')
        moments=[]
        for t in (mp.mpf('1.25'),mp.mpf(2),mp.mpf(4)):
            total=sum(prior[x]*v*(v/output[y])**t
                      for x,row in enumerate(W) for y,v in enumerate(row) if v)
            rare=e*eta**(1-t)
            bound=C/k*mp.exp((t-1)*k)
            assert total>=rare>=bound
            moments.append({"t":str(t),"log10_moment":str(mp.log10(total)),
                            "log10_rare_cell":str(mp.log10(rare)),
                            "log10_lower_bound":str(mp.log10(bound))})
        out.append({"d":m+1,"capacity":str(C),"k":k,"rare_prior":str(eta),
                    "success_mass":str(e),"old_capacity":str(c0),
                    "max_row_divergence_error":str(max_error),"moments":moments})
    return out


def threshold_asymptotics() -> list[dict]:
    mp.mp.dps=110
    out=[]
    for d in (2,3,8):
        for power in (4,12,30,70):
            delta=mp.power(10,-power)
            C=mp.log(d-1)+delta
            def f(e):
                if e==0:
                    return -delta
                return mp_entropy([e,1-e])+(1-e)*mp.log(d-1)-C
            e=bisect_mp(f,mp.mpf(0),mp.mpf(1)/d,iterations=700)
            for t in (mp.mpf('1.25'),mp.mpf(2),mp.mpf(4)):
                Q=e**(1-t)+mp.power(d-1,t)*mp.power(1-e,1-t)
                leading=mp.power(mp.log(1/delta)/delta,t-1)
                Aupper=d*mp.power(-mp.expm1(-delta),1-t)
                out.append({"d":d,"delta_power":power,"t":str(t),
                            "epsilon_over_leading":str(e*mp.log(1/delta)/delta),
                            "Q_over_leading":str(Q/leading),
                            "Q_over_classical_upper":str(Q/Aupper)})
    return out


def classical_upper_side_checks() -> list[dict]:
    """Check actual globally optimal channels just above the rank threshold."""
    mp.mp.dps=110
    out=[]
    for d in (3,5,8):
        m=d-1
        Cstar=mp.log(m)
        for delta_text in ('1e-3','1e-6'):
            delta=mp.mpf(delta_text)
            z=-mp.expm1(-delta)
            C=Cstar+delta
            def binary_cost(e):
                common=(1-e)*mp.log((1-e)/(1-z)) if e<1 else mp.mpf(0)
                return common+e*mp.log(e/z)
            e=bisect_mp(lambda u:binary_cost(u)-C,z,mp.mpf(1))
            eta=z/e
            W=[[mp.mpf(i==j) for j in range(m)]+[mp.mpf(0)] for i in range(m)]
            W.append([(1-e)/m]*m+[e])
            prior=[(1-eta)/m]*m+[eta]
            output=[sum(prior[x]*W[x][y] for x in range(d)) for y in range(d)]
            row_costs=[sum(v*mp.log(v/output[y]) for y,v in enumerate(row) if v)
                       for row in W]
            max_error=max(abs(value-C) for value in row_costs)
            assert max_error<mp.mpf('1e-95')
            assert min(prior)>0 and min(output)>0
            assert max(abs(sum(row)-1) for row in W)<mp.mpf('1e-95')
            moments=[]
            for t in (mp.mpf('1.25'),mp.mpf(2),mp.mpf(4)):
                direct=sum(prior[x]*v*(v/output[y])**t
                           for x,row in enumerate(W) for y,v in enumerate(row) if v)
                rare=e**t*z**(1-t)
                expression=(1-eta)*(m/(1-z))**t+eta*(1-e)**(1+t)/(1-z)**t+rare
                leading=Cstar**t*delta**(1-t)/mp.log(1/delta)**t
                classical_upper=d*z**(1-t)
                relative_error=abs(direct/expression-1)
                assert relative_error<mp.mpf('1e-95')
                assert rare<=direct<=classical_upper
                moments.append({"t":str(t),"direct_moment":str(direct),
                                "closed_expression":str(expression),
                                "relative_formula_error":str(relative_error),
                                "rare_cell_moment":str(rare),
                                "asymptotic_expression":str(leading),
                                "moment_over_asymptotic":str(direct/leading),
                                "rare_cell_over_asymptotic":str(rare/leading),
                                "classical_upper_bound":str(classical_upper)})
            out.append({"d":d,"delta":str(delta),"capacity":str(C),
                        "rare_output":str(z),"new_row_success_mass":str(e),
                        "rare_prior":str(eta),
                        "channel":[[str(v) for v in row] for row in W],
                        "prior":[str(v) for v in prior],
                        "output":[str(v) for v in output],
                        "row_divergences":[str(v) for v in row_costs],
                        "max_row_divergence_error":str(max_error),
                        "moments":moments})
    return out


def main():
    rng=np.random.default_rng(2026121401)
    result={"status":"diagnostic_only_not_a_global_certificate",
            "versions":{"python":platform.python_version(),"numpy":np.__version__,
                        "scipy":scipy.__version__,"mpmath":mp.__version__},
            "seed":2026121401,
            "spectral_optimization":spectral_checks(rng),
            "actual_fourier_states":fourier_checks(rng),
            "classical_equality_endpoint":classical_endpoint_checks(),
            "critical_asymptotics":threshold_asymptotics(),
            "classical_upper_side_witness":classical_upper_side_checks()}
    print(json.dumps(result,indent=2,allow_nan=False))


if __name__=="__main__":
    main()
