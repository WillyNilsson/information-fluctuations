"""Numerical illustration of Theorem 1 at the ternary optimizer. No external packages."""
from decimal import Decimal as D, getcontext
getcontext().prec=85
if not __debug__: raise RuntimeError("Enable assert statements")
def phi(z):
    return z*z.ln()-z+1
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
H,L=D("14.129279050795"),D("0.004464443795")
a=1/phi(H)
v=(1-a*phi(L)).sqrt()
p=(1-L)/(H-L)
profile=[(p,H,D(0)), ((1-p)/2,L,v), ((1-p)/2,L,-v)]
for k in [4,8,12,16,24,32]:
    C=D(10)**(-k)
    s=C*(1+C**D("0.125"))
    q=[s*a,s.sqrt(),1-s*a-s.sqrt()]
    W=[]
    prior=[]
    for weight,r,u in profile:
        x=q[0]*(r-1)
        y=(2*s*q[1]).sqrt()*u
        delta=[x,y,-x-y]
        def row(theta):
            return [b+theta*z for b,z in zip(q,delta)]
        def kl(w):
            return dot(w,[(z/b).ln() for z,b in zip(w,q)])
        lo,hi=D(0),D(1)
        assert min(row(hi))>0 and kl(row(hi))>C
        for _ in range(195):
            m=(lo+hi)/2
            if kl(row(m))>C:hi=m
            else:lo=m
        W.append(row(m))
        prior.append(weight/m)
    prior=[x/sum(prior) for x in prior]
    assert all(abs(sum(w)-1)<D('1e-78') and min(w)>0 for w in W)
    assert max(abs(kl(w)/C-1) for w in W)<D('1e-45')
    assert all(abs(dot(prior,col)/b-1)<D('1e-65') for col,b in zip(zip(*W),q))
    moment=sum(p*sum(x*x/b for x,b in zip(w,q)) for p,w in zip(prior,W))
    print(f'C=1e-{k}  slope={(moment-1)/C:.12f}')
