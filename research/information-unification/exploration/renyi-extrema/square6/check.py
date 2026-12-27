"""Numerical diagnostics for one.md and small.md, not a proof."""
from math import log, isclose
from random import Random
rng = Random(425)
for j,b,r,c,h,d in [(3,.126,.129,.55,.361,1.01),(1.5,.008,.010,.18,.130,.34)]:
    y = r+c/6
    assert y*log((1+b)/y)<h
    assert c*(1-c/6)-c/6-h>.014
    assert c+c/6+h<=d+1e-14
    assert min(log(j),.673+.4*log(j))-.0175*(j+1)>d
    print('j',j,'entropy slack',h-y*log((1+b)/y))
def J(x,y):
    return x*log(x/y)-x+y if x else y
count=0
for k in (423,424,500,1000,10000,1000000):
    n,L,l=k+1,log(k),1/k
    B,T,G=(k-l)/L,(k-1)*L,(k-1)**2/k
    for m in (1.5,2,3,4,n/8,n,10*n):
        for i in range(1001):
            H,U,V=k,l,1
            if i:
                a,b=sorted([rng.random(),rng.random()])
                H,U,V=(n+m)*a,(n+m)*(b-a)/k,(n+m)*(1-b)/m
            X,Y,P=H-k,U-l,H+k*U-1-l
            rho=J(H,1)+k*J(U,1)+m*J(V,1)
            D=(H-1)**2+k*(U-1)**2+m*(V-1)**2-B*rho-G*(X+k*Y)
            rhs=k*n*L*Y**2+m*L*(V-1)**2-P*(J(H,k)+k*J(U,l)+m*J(V,1))
            assert isclose(L*D-(rho-T)*(X+k*Y),rhs,abs_tol=1e-12*(k+m)**2*L)
            if i==0: assert rhs==0
            if H>.26*k and (H+k*U)/k>.6 and V<=1+.269*k: assert rhs<=0
            count+=1
print(count,'identity checks passed')
