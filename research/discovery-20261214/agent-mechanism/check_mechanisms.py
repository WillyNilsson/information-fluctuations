#!/usr/bin/env python3
"""Numerical diagnostics for new written deductions; no formal verification."""

import json
import math
from pathlib import Path
import platform

import numpy as np
import scipy
from scipy.special import logsumexp


def hermitian(n, rng):
    z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return (z + z.conj().T) / (2 * math.sqrt(n))


def gibbs(h):
    values, basis = np.linalg.eigh(h)
    logz = logsumexp(-values)
    p = np.exp(-values - logz)
    return (basis * p) @ basis.conj().T, -h - logz * np.eye(len(h)), p, basis


def cfun(x):
    return 1.0 if abs(x) < 1e-10 else 2 * math.tanh(x / 2) / x


def kappa(x):
    return 2.0 if abs(x) < 1e-7 else x * x / (x + math.expm1(-x))


def fb(w, j):
    return w if j < 1e-18 else 0.5 * math.sqrt(j * w) / math.tanh(0.5 * math.sqrt(j / w))


def trreal(a):
    return float(np.trace(a).real)


def comm(a, b):
    return a @ b - b @ a


def moments(h, k):
    rho, logrho, p, u = gibbs(h)
    sigma, logsigma, _, _ = gibbs(k)
    l = logrho - logsigma
    d = trreal(rho @ l)
    a = l - d * np.eye(len(h))
    v = trreal(rho @ a @ a)
    aa = u.conj().T @ a @ u
    lp = np.log(p)
    gap = lp[:, None] - lp[None, :]
    lm = np.empty_like(gap)
    mask = abs(gap) > 1e-10
    numer = p[:, None] - p[None, :]
    lm[mask] = numer[mask] / gap[mask]
    lm[~mask] = np.broadcast_to(p[:, None], gap.shape)[~mask]
    w = float(np.sum(lm * abs(aa) ** 2))
    j_spectral = float(np.sum(lm * gap**2 * abs(aa)**2))
    j = trreal(rho @ comm(a, comm(-logrho, a)))
    ca = comm(logrho, a)
    s = trreal(rho @ ca.conj().T @ ca)
    b_eff = math.sqrt(max(s / v, 0.0))
    eigl = np.linalg.eigvalsh(l)
    m = float(eigl[-1])
    delta = float(eigl[-1] - eigl[0])
    b = float(lp.max() - lp.min())
    k_bound = kappa(m) * d - d*d
    assert abs(j - j_spectral) < 2e-8 * max(1.0, abs(j))
    assert w + 2e-8 >= cfun(b_eff) * v
    assert b_eff <= b + 2e-8
    assert v <= fb(w, max(j, 0.0)) + 2e-8
    assert v*v <= w*w + j*w/4 + 2e-8
    assert w <= k_bound + 2e-8
    assert v <= fb(k_bound, max(j, 0.0)) + 2e-8
    return dict(D=d, V=v, W=w, J=j, B=b, Delta=delta, b_rms=b_eff,
                canonical_information_bound=k_bound,
                nonlinear_information_bound=fb(k_bound, max(j, 0.0)),
                variance_to_information=v/d)


def kron_all(items):
    out = np.array([[1.0]])
    for x in items:
        out = np.kron(out, x)
    return out


def single(op, site, n):
    return kron_all([op if i == site else np.eye(2) for i in range(n)])


def main():
    rng = np.random.default_rng(2026121401)
    generic = []
    for n in [2, 3, 4, 8]:
        for _ in range(25):
            h = 2.0 * hermitian(n, rng)
            k = h + 0.8 * hermitian(n, rng)
            generic.append(moments(h, k))

    local_random = []
    beta, j_loc = 0.6, 0.75
    b_star = 2 * beta * j_loc * math.exp(beta * j_loc)
    for env in [1, 2, 4, 8]:
        for _ in range(10):
            he = 1.5 * hermitian(env, rng)
            interaction = hermitian(2 * env, rng)
            interaction *= j_loc / np.max(abs(np.linalg.eigvalsh(interaction)))
            p_local = 0.2 * hermitian(2, rng)
            h = np.kron(np.eye(2), he) + interaction
            data = moments(beta*h, beta*(h + np.kron(p_local, np.eye(env))))
            assert data['b_rms'] <= b_star + 2e-8
            local_random.append(data)

    # Noncommuting interacting chains, with a fixed one-spin perturbation.
    x = np.array([[0., 1.], [1., 0.]])
    z = np.diag([1., -1.])
    h_field, g_field, coupling, beta, lam = 0.4, 0.2, 0.3, 0.7, 0.15
    j_loc = abs(h_field) + abs(g_field) + abs(coupling)
    b_star = 2 * beta * j_loc * math.exp(beta*j_loc)
    local_coefficient = kappa(2*beta*abs(lam)) / cfun(b_star)
    chain = []
    for n in range(2, 8):
        xs = [single(x, i, n) for i in range(n)]
        zs = [single(z, i, n) for i in range(n)]
        h = -h_field * sum(zs) - g_field * sum(xs)
        h -= coupling * sum(zs[i] @ zs[i+1] for i in range(n-1))
        data = moments(beta*h, beta*(h + lam*xs[0]))
        data.update(n_spins=n, b_star=b_star, local_coefficient=local_coefficient,
                    global_width_lower_bound=2*beta*h_field*n)
        assert data['B'] + 2e-8 >= data['global_width_lower_bound']
        assert data['b_rms'] <= b_star + 2e-8
        assert data['variance_to_information'] <= local_coefficient + 2e-8
        chain.append(data)

    # Exact analytic formulas evaluated in floating point; these do not
    # require constructing an exponentially ill-conditioned state matrix.
    j_target = 1.0
    sharp = []
    for b in [10., 30., 100., 300., 1000., 3000.]:
        a2 = j_target/(2*b)
        r = math.tanh(b/2)
        d = r*a2/b
        v = a2-d*d
        j = 2*b*r*a2*(1-a2/(b*b))
        sharp.append(dict(B=b, a=math.sqrt(a2), D=d, V=v, J=j,
                          V_over_sqrt_D=v/math.sqrt(d),
                          predicted_limit=math.sqrt(j_target/2)))
        assert j < j_target

    result = {
        'scope': 'numerical diagnostics only; proofs are in MECHANISM_CONNECTIONS.md',
        'seed': 2026121401,
        'versions': dict(python=platform.python_version(), numpy=np.__version__, scipy=scipy.__version__),
        'generic_matrix_cases_passed': len(generic),
        'local_random_cases_passed': len(local_random),
        'chain_cases': chain,
        'sharp_square_root_sequence': sharp,
        'all_checks_passed': True,
    }
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
