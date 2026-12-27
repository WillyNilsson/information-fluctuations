from fractions import Fraction as Q
from math import factorial as fac

def multiply(a,b):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(min(len(a),len(b)))]

def divide(a,b):
    c=[]
    for i in range(len(a)):
        c.append((a[i]-sum(c[k]*b[i-k] for k in range(i)))/b[0])
    return c

def exponential(a):
    assert a[0]==0
    q=[Q(1)]+[Q(0)]*(len(a)-1)
    ret=q.copy()
    for i in range(1,len(a)):
        q=multiply(q,a)
        ret=[v+w/fac(i) for v,w in zip(ret,q)]
    return ret

def sub(a,b):
    return [x-y for x,y in zip(a,b)]
def scale(a,t):
    return [v*t for v in a]

# Directly in w, evaluating H=exp(1-w/(exp(w)-1)), B=H exp(-w).
O=10
e1=[Q(1,fac(i+1)) for i in range(O)]
one=[Q(1)]+[Q(0)]*(O-1)
a=divide(one,e1)
l=sub(one,a)
lm=l.copy()
lm[1]-=1
H=exponential(l)
B=exponential(lm)
p=divide(sub(one,B)[1:],sub(H,B)[1:])
q=sub(one,p)
D=sub(one,multiply(H,a))
assert D[:2]==[0,0]
for t in list(map(Q,range(-1,8)))+[Q(5,3),Q(5,2),Q(1,1000),Q(-1,1000)]:
    N=sub(multiply(p,exponential(scale(l,1+t))),sub(one,multiply(q,exponential(scale(lm,1+t)))))
    assert N[:2]==[0,0]
    k=divide(N[2:],D[2:])
    assert k[0]==t*(1+t) and k[1]==k[3]==k[5]==0
    assert k[2]*4==t*t*(1+t)*(3*t-5)/36
    assert k[4]*16==t*t*(t+1)*(18*t**3-108*t*t+33*t+143)/6480
print("PASS direct-w Taylor through w^5 at 9 integer points and 4 rational probes")
def ub_s(x):
    # S(x) with x >= 0
    return sum(x**n/fac(2*n+1) for n in range(20))+x**20/fac(41)/(1-x/(42*43))
def ub_a(x):
    return sum(2*n*x**n/fac(2*n+1) for n in range(20))+40*x**20/fac(41)/(1-x*21/(20*42*43))
def ub_exp(x):
    return sum(x**n/fac(n) for n in range(20))+x**20/fac(20)/(1-x/21)
assert 2-ub_s(Q(2))>Q('.63')
assert ub_a(Q(2))<Q('.82')
assert ub_exp(Q(4,3))<4 and ub_exp(Q(10,3))<29
assert Q(7,2)*ub_s(Q(49,2))<51 and Q(5,2)*ub_s(Q(25,2))<13
assert 10**4*(65**2+2*65+3)<2**28
assert sum(Q(16**n,fac(n)) for n in range(25))>8*10**6
print('PASS Cauchy constants and tail by geometric factorial remainders')
