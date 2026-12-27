"""Candidate generation only. Verification is separate."""
from math import log,exp,sinh,tanh
def choose(n):
 d=n+1
 def binary(x,z):
  return x*log(x/z)+(1-x)*log((1-x)/(1-z))
 a=.1;b=22
 for _ in range(70):
  s=(a+b)/2; h=exp(2*s);L=1/tanh(s)-1/s;G=(sinh(s)/s)**2-1;X=h*(1-L)/(1+L);r=L*L/((1-L*L)*G)
  if X<n+(n*n-1)*r:a=s
  else:b=s
 h*=1.00000001
 a=(h-1)/log(h);f=a-1;b=h-a;U=d/(h+n);v=h/(h+n);C=binary(v,1/d)
 M=d*(h*h+n)/(h+n)**2
 diff=1+(n-1)*C/log(n)-M
 if diff>1e-8 and C<log(n):return (diff,h)
 dy=U*(1+f/n**2+(b-f)*(1-1/n**2)/(2*f))
 def solve(z,c):
  a=z;b=1
  if c<=0 or c>=-log(z):return 0
  for _ in range(60):
   u=(a+b)/2
   if u==1:return 0
   if binary(u,z)<c:a=u
   else:b=u
  return u
 best=(-1,h)
 for r in [.1,.06,.03,.01,.003,.001,.0003,.0001,.00003,.00001,.000003]:
  for j in [-1,1]:
   z=(1+j*r)/d;y=1/(h+n)+dy*(z-1/d)
   if not 0<y<z:continue
   x=solve(z,C);t=solve(1/n,(C-binary(y,z))/(1-y))
   if not x*t:continue
   p=(z-y)/(x-y)
   score=p*(x*x/z+(1-x)**2/(1-z))+(1-p)*(y*y/z+n*(1-y)**2/(1-z)*(t*t+(1-t)**2/(n-1)))
   best=max(best,(score-M,h,z,y,x,t))
 return best
if __name__=='__main__':
 data=[(choose(n),n) for n in range(2,225)]
 print(sorted(data)[:4]);print([x for x in data if x[1] in (2,3,7,10,30,70,100,150,210,220)])
