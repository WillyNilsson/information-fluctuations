"""Exploratory search for an asymmetric saturated competitor. No proof claims.

Each group has its own diagonal, off-diagonal and cross entry.
The group weights and off-diagonal/cross entries fix both diagonals
by balance. The two budget equations then determine both scales.
"""
from math import log, exp

def cost(t):
    return t*log(t)-t+1 if t else 1.

def profile(n, m, x):
    # Log odds relative to uniform, within-group lows, cross lows
    shift,b,c,f,g = x
    if not (0 <= min(b,c,f,g) and max(b,c,f,g) < 1 and abs(shift) <= 11):
        return None
    p = n/(n+m*exp(shift))
    q = 1-p
    h = n*(1-q*f)/p-(n-1)*b
    j = m*(1-p*g)/q-(m-1)*c
    if min(h,j) <= 1:
        return None
    a11 = cost(h)+(n-1)*cost(b)
    a12 = m*cost(g)
    a21 = n*cost(f)
    a22 = cost(j)+(m-1)*cost(c)
    det = a11*a22-a12*a21
    if abs(det) < 1e-10*max(1,a11*a22,a12*a21):
        return None
    a = (a22-a12)/det
    d = (a11-a21)/det
    if min(a,d) <= 0:
        return None
    checks = [p*(h+(n-1)*b)/n+q*f, q*(j+(m-1)*c)/m+p*g,
              a11*a+a12*d,a21*a+a22*d]
    if max(abs(r-1) for r in checks)>1e-10:
        return None
    v = p*(a*((h-1)**2+(n-1)*(1-b)**2)+d*m*(1-g)**2)
    v+= q*(d*((j-1)**2+(m-1)*(1-c)**2)+a*n*(1-f)**2)
    return v, max(a,d)/min(a,d)

def search(k):
    ref=(k-1-1/(k-1))/log(k-1)
    total=wide=0
    best=outside=-1
    for m in (1,2,5,20,50,k//4,k//2):
        n = k-m
        for z in (-6,-4,-2,-1,-.4,0,.4,1,2,4,6):
            e=1/(k-1)
            for lows in ((e,e,e,e),(.05,e,.2,e),(0,0,0,0),(e,.05,e,.65)):
                x=[z,*lows]
                base=profile(n,m,x)
                if base is None:continue
                if z==0 and lows==(e,e,e,e) and abs(base[0]-ref)>1e-10:
                    raise ArithmeticError('symmetric sanity check')
                for i in range(45):
                    for j in (0,1,2,3,4):
                        step=(.5 if j==0 else .15)*.73**i
                        trials=[]
                        for sign in (-1,1):
                            v=x.copy()
                            v[j]+=sign*step
                            t=profile(n,m,v)
                            if t is None:continue
                            total+=1
                            best=max(best,t[0])
                            if t[1]>1.30:
                                wide+=1
                                outside=max(outside,t[0])
                            if t[0]>base[0]:trials.append((t,v))
                        if trials:base,x=max(trials)
    print(f'd={k+1}  feasible evaluations={total}  ratio>1.30={wide}  '
          f'best minus B={best-ref:.4g}  best outside minus B={outside-ref:.8f}')
    if best-ref>1e-9:
        raise ArithmeticError('potential counterexample, inspect with higher precision')

if __name__=='__main__':
    for k in (422,423,424,425,426):
        search(k)
