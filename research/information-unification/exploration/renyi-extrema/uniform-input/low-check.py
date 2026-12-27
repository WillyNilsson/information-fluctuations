"""Directed rational checks for nonpositive strong highs. Python 3."""
from fractions import Fraction as Q
from math import log

def logbounds(r):
    assert r>0
    k=0
    while r<1:
        k-=1
        r*=2
    while r>=2:
        k+=1
        r/=2
    def series(v):
        z=(v-1)/(v+1)
        return 2*sum(z**(2*j+1)/(2*j+1) for j in range(9))
    term=k*series(Q(2))+series(r)
    err=(abs(k)+1)*Q(2*9,8*19*3**19)
    return term-err,term+err

def upper_guess(f,a,b):
    # The proposal uses untrusted native arithmetic.
    for _ in range(55):
        m=(a+b)/2
        if f(m)>0:b=m
        else:a=m
    return Q(int(b*10**7)+2,10**7)

def check(t,T):
    H=upper_guess(lambda y:y-1-float(T)*log(y), float(T),7)
    u=upper_guess(lambda y:float(t)*(log(float(t))-1)-y*(log(y)-1),0,1)
    U=upper_guess(lambda y:1-y+float(u)*log(y),0,float(u))
    assert H>T and H-1>T*logbounds(H)[1]
    assert 0<u<1 and t*(logbounds(t)[0]-1)>u*(logbounds(u)[1]-1)
    assert 0<U<u and U-1<u*logbounds(U)[0]
    D=H-U
    if D*D < 2*t*(D-U*logbounds(H/U)[1]):
        return 1
    assert T-t>Q(1,10**5)
    m=(t+T)/2
    return check(t,m)+check(m,T)

if __name__=="__main__":
    print("Checked slabs", check(Q(11,10),Q(12,5)))
