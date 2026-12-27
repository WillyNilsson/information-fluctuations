"""Independent finite-channel diagnostics at high precision, outside the proof.

Requires mpmath. Compare exact row divergences and the moment to the
asymptotic formulas. This program never constructs a large dense matrix.
"""
import mpmath as mp
import sys
mp.mp.dps = 85
Q = mp.mpf

def phi(x):
    return x*mp.log(x)-x+1

def h(x):
    return (x-1)**2-2*phi(x)

def check(test):
    if not test:
        raise ArithmeticError("diagnostic failed")

def stationary(k):
    # Solve the contact, low stationarity and weighted scale equations
    # directly, using minus the logs of the two lows as unknowns.
    def params(H,v,w):
        u,ell = mp.exp(-v), mp.exp(-w)
        lam = 2*(w+ell-1)
        X = (2*(H-1)-lam)/mp.log(H)-2
        M = k*(1-ell)/(H+(k-1)*u-k*ell)
        T = phi(H)+(k-1)*phi(u)
        return u,ell,lam,X,M,T
    def fun(H,v,w):
        u,ell,lam,X,M,T = params(H,v,w)
        def priced(x):
            return h(x)-lam*(x-1)
        return (2*(u-1)+(2+X)*v-lam,
                priced(H)+(k-1)*priced(u)-k*priced(ell),
                M*(h(H)+(k-1)*h(u))+(1-M)*k*h(ell)-X*M*T)
    H0=Q("1.25")*k+15
    H,v,w=mp.findroot(fun,(H0,mp.log(H0)-Q(".5"),H0/2-mp.log(H0)),tol=Q("1e-68"))
    u,ell,lam,X,M,T=params(H,v,w)
    check(max(map(abs,fun(H,v,w))) < Q("1e-55") and 0<M<1 and 0<ell<u<1<H)
    return H,u,ell,X,M,1/T

def example(k):
    H,u,ell,X,M,a=stationary(k)
    rho=1-M
    E=2+M*X
    S=1-k*a*phi(ell)
    A=k*a*(1-ell)
    Gamma=2*rho*(S*S/3-A*S+rho*X*A*A/(4*M))
    D=2*(1/ell-1)
    G=(S*S*(rho-M/X)-2*rho*S*k*a*mp.log(ell)**2/D)/9
    check(Gamma>0 and G>0)
    print("d",k+2,"E",mp.nstr(E,15),"Gamma",mp.nstr(Gamma,14),"penalty",mp.nstr(G,12))
    for theta in [Q(".5"), Q(".2")]:
        beta=(1-2*theta)/mp.sqrt(theta*(1-theta))
        t1=mp.sqrt((1-theta)/theta)
        t2=-1/t1
        for C in map(Q,["1e-5","1e-10","1e-16"]):
            B=1-C*k*a
            t=mp.sqrt(2*C/B)
            # Directly solve for high contact likelihood and two
            # distinct common likelihoods on each slack row.
            def r0(x):
                return 1-C*a*(x+(k-1)*u-k)/B
            def high(x):
                return C*a*(x*mp.log(x)+(k-1)*u*mp.log(u))+B*r0(x)*mp.log(r0(x))-C
            x=mp.findroot(high,H)
            m=k*(1-ell)/(x+(k-1)*u-k*ell)
            def r1(y):
                return 1+C*A/B+t*y*t1
            def r2(y):
                return 1+C*A/B+t*y*t2
            def ordinary(y,fn):
                return theta*fn(r1(y))+(1-theta)*fn(r2(y))
            def low(y):
                return C*a*k*ell*mp.log(ell)+B*ordinary(y,lambda r:r*mp.log(r))-C
            y1=mp.findroot(low,mp.sqrt(S))
            y2=mp.findroot(low,-mp.sqrt(S))
            h1=-y2/(y1-y2)
            check(y1>0>y2 and 0<h1<1 and 0<m<1 and r0(x)>0)
            for y in [y1,y2]:
                check(r1(y)>0 and r2(y)>0)
            def mean(fn):
                return m*r0(x)+(1-m)*(h1*fn(y1)+(1-h1)*fn(y2))
            err=max(abs(high(x)),abs(low(y1)),abs(low(y2)),
                    abs(C*a*(x+(k-1)*u)+B*r0(x)-1),
                    abs(C*a*k*ell+B*ordinary(y1,lambda r:r)-1),
                    abs(C*a*k*ell+B*ordinary(y2,lambda r:r)-1),
                    abs(m*(x+(k-1)*u)/k+(1-m)*ell-1),
                    abs(mean(r1)-1),abs(mean(r2)-1))
            check(err<Q("1e-60"))
            # Evaluate the uncentered order-two moment directly.
            mh=C*a*(x*x+(k-1)*u*u)+B*r0(x)**2
            def ml(y):
                return C*a*k*ell*ell+B*ordinary(y,lambda r:r*r)
            moment=m*mh+(1-m)*(h1*ml(y1)+(1-h1)*ml(y2))
            curvature=(1+C*E-moment)/(C*C)
            # The intentionally unoptimized asymmetric example has
            # w_high=0 and identical rare lows. Both squares remain.
            target=Gamma+2*beta**2*rho*S*S/9
            delta=abs(curvature-target)
            if C<Q("1e-12"):
                check(delta<Q("1e-12"))
            print("  split",mp.nstr(theta,2),"C",mp.nstr(C,2),"curvature",
                  mp.nstr(curvature,15),"error",mp.nstr(delta,4))

if __name__=="__main__":
    for d in list(map(int,sys.argv[1:])) or [3,4,8,9,25,100,222,424]:
        check(3<=d<=424)
        example(d-2)
    print("PASS direct finite-channel diagnostics")
