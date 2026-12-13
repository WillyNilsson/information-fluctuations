"""Uncertified rare-block lower bounds on the dimension-unrestricted frontier."""
import json, math
from scipy.optimize import differential_evolution


def block_values(b,delta,q,k):
    r=math.tanh(b/2)
    c=math.sqrt(max(0.,b*b+delta*delta-2*b*delta*q))
    cdiff=delta*(delta-2*b*q)/(b+c) if b+c else 0.
    logt=-k+cdiff/2+math.log1p(math.exp(-c))-math.log1p(math.exp(-b))
    mean=k+r*delta*q/2
    second=k*k+k*r*delta*q+delta*delta/4
    den=mean+math.expm1(logt)
    if den<=1e-13: return 0.,mean,second,den,c,logt
    return second/den,mean,second,den,c,logt


def solve(bmax,dmax):
    def obj(x):
        b,delta,q,h=x
        k=h*(dmax-delta/2)
        return -block_values(b,delta,q,k)[0]
    sol=differential_evolution(obj,[(0.,bmax),(0.,dmax),(-1.,1.),(-1.,1.)],
         tol=1e-10,popsize=22,maxiter=1800,seed=20718,polish=True)
    b,delta,q,h=sol.x;k=h*(dmax-delta/2)
    ratio,mean,second,den,c,logt=block_values(b,delta,q,k)
    return dict(B=bmax,Delta=dmax,ratio=ratio,b=b,block_width=delta,q=q,scalar_shift=k,
                min_eig_L=k-delta/2,max_eig_L=k+delta/2,mean=mean,second=second,
                denominator=den,sigma_gap=c,log_trace_B=logt,success=bool(sol.success))


if __name__=='__main__':
    rows=[]
    for b in [.1,.5,1.,2.,4.,8.,12.]:
        for d in [.1,.5,1.,2.,4.,8.]:
            rows.append(solve(b,d))
    print(json.dumps(rows,indent=2))
