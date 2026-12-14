"""High-precision dilution diagnostics for DIMENSION_AND_SAMPLE_COST.md.

Numerical checks are not a proof of optimality of the selected block. The
written dimension-rate theorem uses the existing attained block maximum.
Only scalar calculations are needed for large total dimensions; small cases
are checked independently against direct matrix logarithms/exponentials.
"""

import json
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.linalg import block_diag, expm

mp.mp.dps = 70


def block(B, delta, t, c, gamma=1):
    b, a = B / 2, delta / 2
    ag, tg = gamma * a, gamma * t
    r = mp.tanh(b)
    q = mp.sqrt(b * b + ag * ag - 2 * b * ag * c)
    T = mp.exp(-tg) * mp.cosh(q) / mp.cosh(b)
    mu = tg + r * ag * c
    N = tg * tg + ag * ag + 2 * tg * r * ag * c
    G = mu + T - 1
    return dict(T=T, mu=mu, N=N, G=G, ratio=N / G, lo=tg-ag, hi=tg+ag)


def log_hermitian(A):
    vals, vecs = np.linalg.eigh(A)
    assert vals.min() > 0
    return (vecs * np.log(vals)) @ vecs.conj().T


def direct(B, delta, t, c, gamma, dimension):
    b, a = float(B / 2), float(delta / 2)
    t, c, gamma = float(t), float(c), float(gamma)
    log_omega = np.diag([b, -b]) - np.log(2 * np.cosh(b)) * np.eye(2)
    omega = expm(log_omega)
    L = gamma * np.array([[t+a*c, a*np.sqrt(1-c*c)],
                          [a*np.sqrt(1-c*c), t-a*c]])
    tau = expm(log_omega-L)
    w, n = 2/dimension, dimension-2
    rho = block_diag(w*omega, np.eye(n)*(1-w)/n)
    sigma = block_diag(w*tau, np.eye(n)*(1-w*np.trace(tau))/n)
    LL = log_hermitian(rho)-log_hermitian(sigma)
    D = float(np.trace(rho@LL).real)
    V = float(np.trace(rho@LL@LL).real)-D*D
    return D, V/D, np.ptp(np.linalg.eigvalsh(LL))


def chosen_block(B, delta, boundary, guesses):
    if boundary:
        t = delta / 2
        c = mp.findroot(lambda x: mp.diff(lambda y: block(B,delta,t,y)['ratio'],x), guesses[1])
    else:
        t,c = mp.findroot(lambda x,y:
            (mp.diff(lambda z: block(B,delta,z,y)['ratio'],x),
             mp.diff(lambda z: block(B,delta,x,z)['ratio'],y)), guesses,
             tol=mp.mpf('1e-60'))
    assert abs(t) <= delta/2 and abs(c) <= 1
    return t,c


def run_case(B, delta, boundary, guesses):
    B,delta=mp.mpf(B),mp.mpf(delta)
    t,c=chosen_block(B,delta,boundary,guesses)
    target=block(B,delta,t,c)
    rows=[]
    for d in [4,8,16,32,64,128,512,2048,8192,32768,131072]:
        w=mp.mpf(2)/d
        def values(gamma):
            z=block(B,delta,t,c,gamma)
            if w*z['T']>=1:
                return None
            ell=mp.log1p(-w)-mp.log1p(-w*z['T'])
            width=max(z['hi'],ell)-min(z['lo'],ell)
            return z,ell,width
        gamma=mp.mpf(1)
        z,ell,width=values(gamma)
        if width>delta+mp.mpf('1e-60'):
            low,high=mp.mpf(0),mp.mpf(1)
            for _ in range(250):
                mid=(low+high)/2
                if values(mid)[2]>delta:
                    high=mid
                else:
                    low=mid
            gamma=low
            z,ell,width=values(gamma)
        D=w*z['mu']+(1-w)*ell
        V=w*z['N']+(1-w)*ell*ell-D*D
        ratio=V/D
        # Q_{1/2} obtained directly from the 2x2 matrices at high precision.
        b,a=B/2,delta/2
        omega=mp.matrix([[mp.exp(b)/(2*mp.cosh(b)),0],[0,mp.exp(-b)/(2*mp.cosh(b))]])
        LL=gamma*mp.matrix([[t+a*c,a*mp.sqrt(1-c*c)],[a*mp.sqrt(1-c*c),t-a*c]])
        hh=mp.matrix([[b,0],[0,-b]])-mp.log(2*mp.cosh(b))*mp.eye(2)
        tau=mp.expm(hh-LL)
        product=mp.sqrtm(omega)*mp.sqrtm(tau)
        overlap=product[0,0]+product[1,1]
        Qhalf=w*overlap+mp.sqrt((1-w)*(1-w*z['T']))
        assert D>0 and V>0 and 0<Qhalf<1
        assert width<=delta+mp.mpf('1e-55')
        assert target['ratio']-ratio>0
        assert target['ratio']-ratio>=D-mp.mpf('1e-50')
        if d<=16:
            dd,rr,ww=direct(B,delta,t,c,gamma,d)
            assert abs(float(D)-dd)<2e-13
            assert abs(float(ratio)-rr)<2e-10
            assert abs(float(width)-ww)<2e-12
        rows.append(dict(d=d,gamma=float(gamma),D=float(D),variance=float(V),
                         ratio=float(ratio),block_gap=float(target['ratio']-ratio),
                         d_times_gap=float(d*(target['ratio']-ratio)),
                         contrast=float(width),sqrt_overlap=float(Qhalf),
                         copies_pinsker_lower_p01=int(mp.ceil(mp.mpf('1.28')/D)),
                         copies_chernoff_upper_p01=int(mp.ceil(mp.log(mp.mpf('.2'))/mp.log(Qhalf)))))
    coefficient=2*(target['G']+(target['ratio']/2-1)*(target['T']-1)**2/target['G'])
    if not boundary:
        assert abs(rows[-1]['d_times_gap']/float(coefficient)-1)<mp.mpf('.001')
    return dict(B=float(B),Delta=float(delta),block_shift=str(t),block_orientation=str(c),
                stationary_block_ratio=str(target['ratio']),
                block_is_numerically_optimal_not_globally_certified=True,
                straddling_unscaled_asymptotic_coefficient=float(coefficient) if not boundary else None,
                rows=rows)


def main():
    result=dict(status='passed',precision_decimal_digits=mp.mp.dps,
        scope='Numerical diagnostic; no global optimization certificate; no new Lean claims.',
        cases=[run_case(4,2,False,(mp.mpf('.833155'),mp.mpf('-.683638'))),
               run_case('.5',2,True,(mp.mpf(1),mp.mpf('-.132282')))])
    out=Path(__file__).with_name('dimension_cost_results.json')
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='cases'},indent=2))
    for case in result['cases']:
        print(json.dumps({k:v for k,v in case.items() if k!='rows'},indent=2))
        print(json.dumps({'first':case['rows'][0],'last':case['rows'][-1]},indent=2))


if __name__=='__main__':
    main()
