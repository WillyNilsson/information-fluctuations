"""Exact coefficient test for the order-8/3 Hessian inside v <= 3/4.
P maps bidegrees (degree in v, degree in m) to rational coefficients.
All products truncate in v only. Nothing above n can affect a test.
"""
from fractions import Fraction as Q
n=71
class P(dict):
 def __init__(s,r=0):
  if isinstance(r,dict):super().__init__(r)
  else:super().__init__({(0,0):Q(r)})
 def __add__(s,x):
  ans=P(s)
  for k,v in P(x).items(): ans[k]=ans.get(k,0)+v
  return ans
 __radd__=__add__
 def __neg__(s):return P({k:-v for k,v in s.items()})
 def __sub__(s,x):return s+(-x)
 def __rsub__(s,x):return x+(-s)
 def __mul__(s,x):
  ans={}; X=P(x)
  for (i,j),r in s.items():
   if not r:continue
   for (k,l),w in X.items():
    if i+k<=n and w:ans[i+k,j+l]=ans.get((i+k,j+l),0)+r*w
  return P(ans)
 __rmul__=__mul__
 def __truediv__(s,x):return s*Q(1,x)
 def __pow__(s,x):return P(1) if x==0 else s*(s**(x-1))
v=P({(1,0):Q(1)});m=P({(0,1):Q(1)});a=1-m;b=1+m;t=Q(5,3);U=1-m*v;w=a*b
h=m+(1-2*m*m)*v
def powr(q,i,j):
 # Coefficients of (1-v**i*m**j)**q.
 r=Q(1);f=P()
 for k in range(n+1):
  f[k*i,k*j]=r
  r*= (k-q)/(k+1)
 return f
l=P({(i,0):Q((-1)**(i-1),i) for i in range(1,n+1)})+P({(i,i):Q(1,i) for i in range(1,n+1)})
z=P({(i,0):Q(1,i) for i in range(1,n+1,2)})
r=l-2*z;g=powr(t,1,0);f=P({(i,0):(-1)**i*g[i,0] for i in range(n+1)})
f=f*powr(-t,1,1);g=g*powr(-t,1,1)
D=h*z-m*v
A=w*(f-g)/(2*t)-t*m*(b*l+a*r)
B=w*((1+v)*f-(1-v)*g)/(2*(t+1))-t*(b*(1+v)*l-a*(1-v)*r-2*v*w)
L=h*A-m*B;K=z*B-v*A
R0=w*(b*(1-v)*f+a*(1+v)*g)/2-t*m*(b*b*(1-v)-a*a*(1+v))
S0=w*(b*f+a*g)/2-t*(b*b*l+a*a*r+m*(b*b-a*a))
T0=w*(b*(1+v)*f+a*(1-v)*g)/2-t*(b*b*(1+v)*(2*l+m)+a*a*(1-v)*(2*r-m))
R=U*L-D*R0; S=L+w*K-D*S0; T=(1+m*v)*L+2*U*w*K-D*T0
F=R*T-(1-v*v)*S*S

# Verify powers, then enclose each v coefficient over intervals of m.
def test(condition):
 if not condition: raise ArithmeticError
for (i,j),x in F.items():
 if x:test(i>=6 and i+j>=10 and (i+j)%2==0)
def quartic(c):
 # lower bound for all u>=0 using Bernstein on dyadic translates.
 # At u>=1 expand in (u-1). On [0,1] map each slab
 # by u=(k+(k+1)s)/(8(1+s)) for s>=0.
 from math import comb
 if any(sum(c[j]*comb(j,r) for j in range(r,5))<=0 for r in range(5)):return False
 for k in range(8):
  for r in range(5):
   b=sum(c[j]*8**(4-j)*comb(j,a)*k**(j-a)*(k+1)**a*comb(4-j,r-a)
      for j in range(5) for a in range(j+1) if 0<=r-a<=4-j)
   if b<=0:return False
 return True
def certify(lo,hi):
 P=[lo**i for i in range(n+10)]
 Qs=[hi**i for i in range(n+10)]
 l=[Q(0)]*(n+1);h=l[:]
 for (i,j),x in F.items():
  if x:
   d=j-max(0,10-i)
   if d<0: raise ArithmeticError
   if x>0:l[i]+=x*P[d];h[i]+=x*Qs[d]
   else:l[i]+=x*Qs[d];h[i]+=x*P[d]
 for i in range(12,n,2):
  test(l[i]>Q(3,4)*max(abs(h[i+1]),abs(l[i+1])))
 c=[l[i] if i%2==0 else -max(abs(h[i]),abs(l[i])) for i in range(10,5,-1)]
 c[0]-=Q(3,4)*max(abs(h[11]),abs(l[11]))+Q(1,10)
 test(quartic(c))
for j in range(64):
 certify(Q(17*j,64**2),Q(17*(j+1),64**2))
test(1000000*(Q(3,4)/Q(99,100))**(n+1)<Q(1,10)*Q(3,4)**10)
print('PASS degree',n,'on 64 prior intervals')
