"""Noncertifying global search of three-dimensional rare-block frontier.

For a two-level background in d=3, either the high or low eigenspace is
rank one. In an eigenbasis of L its unit vector can be chosen entrywise
nonnegative by diagonal phase conjugation. This parametrizes all complex
Hermitian d=3 blocks after the proved background-spectrum reduction.
"""
import json
import math
import numpy as np
from scipy.optimize import differential_evolution


def values(B, Delta, rank, x):
    fraction, middle, alpha, beta, shift_fraction = x
    delta = Delta * fraction
    shift = shift_fraction * (Delta-delta/2)
    ell = shift + delta * np.array([-.5, middle, .5])
    v = np.array([math.cos(alpha), math.sin(alpha)*math.cos(beta),
                  math.sin(alpha)*math.sin(beta)])
    P = np.outer(v, v)
    if rank == 2:
        P = np.eye(3)-P
    z = rank*math.exp(B)+(3-rank)
    omega = (np.eye(3)+math.expm1(B)*P)/z
    mu = float(np.dot(np.diag(omega),ell))
    nu = float(np.dot(np.diag(omega),ell*ell))
    h = B*P-np.diag(ell)
    eig = np.linalg.eigvalsh(h)
    logt = eig[-1]+math.log(float(np.exp(eig-eig[-1]).sum()))-math.log(z)
    denominator = mu+math.expm1(logt)
    if denominator <= 1e-11:
        return 0., ell, v, mu, nu, denominator
    return nu/denominator, ell, v, mu, nu, denominator


def solve(B, Delta, rank, seed):
    solution = differential_evolution(
        lambda x: -values(B,Delta,rank,x)[0],
        [(1e-3,1),(-.5,.5),(0,math.pi/2),(0,math.pi/2),(-1,1)],
        seed=seed,popsize=22,maxiter=1800,tol=2e-10,polish=True)
    ratio,ell,v,mu,nu,denominator = values(B,Delta,rank,solution.x)
    return dict(B=B,Delta=Delta,rank=rank,seed=seed,ratio=ratio,
                L_eigenvalues=ell.tolist(),rank_one_vector=v.tolist(),
                mean=mu,second=nu,denominator=denominator,
                coordinates=solution.x.tolist(),success=bool(solution.success))


if __name__ == '__main__':
    rows=[]
    for B,Delta in [(.5,2.),(2.,2.),(4.,2.),(8.,2.),(4.,8.),(8.,.5)]:
        for rank in [1,2]:
            row=solve(B,Delta,rank,2026121314)
            rows.append(row)
    print(json.dumps(rows,indent=2))
