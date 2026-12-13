"""Random, noncertifying higher-dimensional comparison for rare-block quotient."""
import json, math
import numpy as np
from scipy.optimize import minimize_scalar


def best_shift(mu,nu,logt,delta):
    def fun(k):
        den=k+mu+math.expm1(logt-k)
        return -(k*k+2*k*mu+nu)/den if den>1e-12 else 0.
    sol=minimize_scalar(fun,bounds=(-delta/2,delta/2),method='bounded',options={'xatol':1e-10})
    ks=[-delta/2,delta/2,float(sol.x)]
    return max((-fun(k),k) for k in ks)


def main():
    rng=np.random.default_rng(2026121311)
    rows=[]
    for B,delta in [(.5,2.),(2.,2.),(4.,2.),(8.,2.),(4.,8.)]:
        for n in [3,4,6,8]:
            best=(-1,None)
            for _ in range(1500):
                # Include two-level spectra as well as spread-out spectra.
                levels=rng.uniform(0,B,n)
                levels[0]=0;levels[-1]=B
                if rng.random()<.5: levels=np.where(levels>B/2,B,0.)
                p=np.exp(levels-levels.max());p/=p.sum();h=np.log(p)
                aa=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
                u,_=np.linalg.qr(aa)
                lv=rng.uniform(-delta/2,delta/2,n)
                lv[0]=-delta/2;lv[-1]=delta/2
                if rng.random()<.5:lv=np.where(lv>0,delta/2,-delta/2)
                l=(u*lv)@u.conj().T
                mu=float(np.dot(p,np.diag(l).real))
                nu=float(np.dot(p,np.diag(l@l).real))
                eig=np.linalg.eigvalsh(np.diag(h)-l)
                logt=float(eig[-1]+math.log(float(np.exp(eig-eig[-1]).sum())))
                ratio,k=best_shift(mu,nu,logt,delta)
                if ratio>best[0]:best=(ratio,dict(shift=k,rho_log_levels=levels.tolist(),L_eigenvalues=lv.tolist()))
            rows.append(dict(B=B,Delta=delta,dimension=n,samples=1500,ratio=best[0],witness=best[1]))
    print(json.dumps(rows,indent=2))


if __name__=='__main__':main()
