"""Seeded finite-matrix diagnostics for the BMV atomic/cubic local bound.

These computations check examples and implementation. They are not a
certificate for the universal analytic statements in the accompanying note.
Run with Python, NumPy and SciPy; no network or private input is used.
"""

from pathlib import Path
import json

import numpy as np
from scipy.special import logsumexp
from scipy.optimize import brentq


def hermitian(rng, n):
    z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return (z + z.conj().T) / 2


def unitary(rng, n):
    q, _ = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q


def thermal_covariances(H, A, beta):
    e, u = np.linalg.eigh(H)
    log_z = float(logsumexp(-beta * e))
    log_p = -beta * e - log_z
    p = np.exp(log_p)
    a = u.conj().T @ A @ u
    mean = float(np.real(np.dot(p, np.diag(a))))
    centered = a - mean * np.eye(len(p))
    square = np.abs(centered) ** 2
    ordinary = (p[:, None] + p[None, :]) / 2
    gap = np.abs(log_p[:, None] - log_p[None, :])
    factor = np.ones_like(gap)
    np.divide(-np.expm1(-gap), gap, out=factor, where=gap > 1e-14)
    logarithmic = np.maximum(p[:, None], p[None, :]) * factor
    V = float(np.sum(ordinary * square))
    W = float(np.sum(logarithmic * square))
    T = float(np.sum(ordinary * gap**2 * square))
    return dict(V=V, W=W, T=T, mean=mean, log_z=log_z)


def kappa(x):
    return x*x / (x + np.expm1(-x)) if x else 2.0


def main():
    rng = np.random.default_rng(2026121407)
    records = []
    for d in (2, 3, 4, 5):
        for bath in (1, 2, 3):
            for x in (0.1, 1.0, 3.0):
                for shape in ("projection", "balanced", "sparse", "generic"):
                    beta = float(rng.choice([0.3, 1.0, 2.0]))
                    bath_scale = float(rng.choice([0.5, 5.0, 30.0]))
                    HE = bath_scale * hermitian(rng, bath)
                    U = hermitian(rng, d*bath)
                    U *= (x/beta) / np.max(np.abs(np.linalg.eigvalsh(U)))
                    H = np.kron(np.eye(d), HE) + U
                    if shape == "projection":
                        alpha = np.array([1.0] + [0.0]*(d-1))
                    elif shape == "balanced":
                        alpha = np.array([1.0]*(d//2) + [-1.0]*(d-d//2))
                    elif shape == "sparse":
                        alpha = np.array([-1.0, 1.0] + [0.0]*(d-2))
                    else:
                        alpha = np.linspace(-1, 1, d)
                    Q = unitary(rng, d)
                    AS = (Q*alpha) @ Q.conj().T
                    A = np.kron(AS, np.eye(bath))
                    values = thermal_covariances(H, A, beta)
                    width = float(np.ptp(alpha))
                    v0 = float(np.var(alpha))
                    chi = width*width / (4*v0)
                    atoms = []
                    for a in np.unique(alpha):
                        local_basis = Q[:, alpha == a]
                        basis = np.kron(local_basis, np.eye(bath))
                        compressed = basis.conj().T @ H @ basis
                        mass = float(np.exp(logsumexp(-beta*np.linalg.eigvalsh(compressed)) - values['log_z']))
                        rank = local_basis.shape[1]
                        mass_floor = np.exp(-2*x)*rank/d
                        assert mass >= mass_floor*(1-2e-10)
                        atoms.append(dict(value=float(a), mass=mass, rank=rank, floor=float(mass_floor)))
                    atomic_var = sum(q['mass']*(q['value']-values['mean'])**2 for q in atoms)
                    Wfloor = np.exp(-2*x)*v0
                    r = values['V']/values['W']
                    K = chi*x*x*np.exp(2*x)
                    upper = float(brentq(lambda z:z**3-z-K, 1, 1+np.cbrt(K)+1e-10))
                    assert sum(q['mass'] for q in atoms) <= 1+2e-10
                    assert values['W'] >= atomic_var*(1-2e-10)
                    assert atomic_var >= Wfloor*(1-2e-10)
                    assert values['T'] <= x*x*width*width*(1+2e-10)
                    assert r**3-r <= values['T']/(4*values['W'])+2e-10*max(1,r**3)
                    assert r <= upper*(1+2e-10)
                    perturbation = float(rng.choice([0.1, 0.4, 0.9]))
                    log_z_t = float(logsumexp(np.linalg.eigvalsh(-beta*H-perturbation*A)))
                    D = perturbation*values['mean'] + log_z_t-values['log_z']
                    VL = perturbation**2*values['V']
                    Delta = perturbation*width
                    bound = upper*(kappa(Delta)*D-D*D)
                    assert D > 0
                    assert VL <= bound*(1+2e-8)
                    records.append(dict(d=d, bath=bath, x=x, beta=beta, bath_scale=bath_scale,
                        shape=shape, chi=chi, **values, atoms=atoms, atomic_var=atomic_var,
                        Wfloor=float(Wfloor), ratio=r, cubic_upper=upper,
                        perturbation=perturbation, D=D, information_variance=VL,
                        information_variance_bound=bound))

    output = dict(
        purpose="Finite diagnostics; not universal proof or Lean certification",
        seed=2026121407,
        cases=len(records),
        all_assertions_passed=True,
        numpy_version=np.__version__,
        maximum_ratio=max(r['ratio'] for r in records),
        minimum_W_over_atomic_variance=min(r['W']/r['atomic_var'] for r in records),
        minimum_W_over_uniform_floor=min(r['W']/r['Wfloor'] for r in records),
        maximum_cubic_left_over_right=max((r['ratio']**3-r['ratio'])/(r['T']/(4*r['W'])) for r in records if r['T']>0),
        maximum_information_variance_fraction=max(r['information_variance']/r['information_variance_bound'] for r in records),
        records=records,
    )
    path = Path(__file__).with_name('bmv_local_diagnostics.json')
    path.write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps({k:v for k,v in output.items() if k!='records'},indent=2))


if __name__ == '__main__':
    main()
