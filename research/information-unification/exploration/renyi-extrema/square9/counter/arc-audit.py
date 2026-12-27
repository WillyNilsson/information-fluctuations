"""Independent exact checks for ../root/arc.md. No imports from ../root."""
from fractions import Fraction as Q
from functools import lru_cache
from pressure import lo, up, need
from audit import log, I, lt, exp

def f(a):
    return Q(str(a))

@lru_cache(maxsize=4096)
def ln(a):
    b=log(a)
    return b.lo,b.hi


def positive(A,B,C,U):
    """Check C+B*t+A*t^2 on 0 <= t <= U by testing endpoint and discriminant."""
    need(A>=0 and U>=0)
    if C<=0 or C+U*(B+A*U)<=0:
        return False
    return B>=0 or B+2*A*U<=0 or 4*A*C>B*B


def low(L,H,s,t,depth=0):
    if H<s:
        return 0
    Y=min(Q(1), (up(t)-1)*up(-L))
    R=min(Q(1), up(t-L))
    m=s/(1-lo(-s))-1
    j=min(Q(1), Y*(H-m))
    A=f(.14)*(1-R)/Y
    B=m-f(.015)*Y-H+f(.9999)
    C=m-f(.015)*Y-f(.9)*Y*(H-m)**2*(1+j/f(1.28))**2
    if positive(A,B,C,f(1.1)):
        return 1
    need(depth<50)
    if (H-L)*4>(t-s)*3:
        g=(H+L)/2
        return low(L,g,s,t,depth+1)+low(g,H,s,t,depth+1)
    g=(s+t)/2
    return low(L,H,s,g,depth+1)+low(L,H,g,t,depth+1)


def lower_ratio(x):
    if x==1:
        return Q(1,2)
    return (x*ln(x)[0]-x+1)/(x-1)**2


def below(a,b,depth=0):
    p=f(.99998)*lower_ratio(b)
    t=-ln(a)[0]
    u=1+t/((1-a)*(f(5.04)-t))
    if b<1:
        u=min(u,f(1.1)*b/(1-b))
    loss=(f(.14)+f(.00047)/a)*u**2/a
    y=p*(a+u*(1-b))
    if a*p>f(.228) and y>max(f(.228)+loss, f(1.4)*loss):
        return 1
    need(depth<30)
    c=(a+b)/2
    return below(a,c,depth+1)+below(c,b,depth+1)


def above(a,b,depth=0):
    r=f(.99995)*lower_ratio(b)
    u=5+ln(b)[1]
    t=f(1.14)/(a-1) if a>1 else Q(1)
    w=ln(a)[1]/(a-1) if a>1 else Q(1)
    b0=f(.06)*(1+w/5)**2/a
    if positive(f(.896),-1,r-b0,t) and positive(f(.896),-1+r*(a-1)/u,5*r/u-b0,t):
        return 1
    need(depth<30)
    c=(a+b)/2
    return above(a,c,depth+1)+above(c,b,depth+1)


def endpoints():
    k=I(423)
    L=log(k)
    a=I(6.04)
    lt(a,L)
    lt((1+L)/k**2,.00004)
    lt((a-1+.00004)/(a-1-.60),1.136)
    lt(exp(.60)*1.136,2.1)
    lt((L+1+2+4.8)/k,.034)
    lt(4.3,I(4.8)*.995*(a-1-I(.388)*1.003)/(a-1+.034))
    lt(.548,exp(-.60))
    lt(.60/I(4.3),.14)
    lt(-1.97,log(.14))
    lt((.14+1/k)*a/((1-1/k**2)*(a-2.97)),.38)
    lt(I(1.003)/k+1.136/(k*a)+I(.18)*1.136*1.21/(a*2.1),.023)
    lt(.115,.18-(I(.18)+.17+.00004+2.1/k**2)/a-2.1/k)
    lt(2.1*(1+L)/k+.388,.424)
    lt(.31,(a-1-I(.424)*1.003)/(2.1*(a+1)))
    lt(.023,(.115-2.1/k)*.31)
    lt(1.136-I(.60),.5361)
    lt(.115,1-1.17/a-.536)
    lt(.545,.548-1/k)
    lt(.995,1-1/(.548*k))
    lt(.438,.545-.63765/a)
    lt(-.384,-.545+.995*((1-1/k**2)/a-1/k))
    lt(.63765-I(.995)*.64*(1-1/k**2),.00086)
    lt(.00086/a+I(.995)*.8/k,.003)
    def cost(h):
        return .023+(I(1.136)-h)**2/4.3
    for h in [I(0),I(.64)]:
        lt(cost(h),.438-.384*h)
    for h in [I(.64),I(.8)]:
        lt(cost(h),.545*(1-h)-.003)
    lt(cost(.8),I(.115)*.545)
    lt(5,(a-1)*(1-1/k))
    lt(.90*I(2.1)**2,5)
    lt(2*L/(k**2-1),.0001)
    lt((I(.62)*.32*I(1.1)**2-I(.62)**2/4.4)/I(1.1)**2,.127)
    lt(.36*k,k/2-.015-1.1*(L+1)**2)
    lt((L-.9999)**2,4*I(.36)*.059*.75*k)
    lt((L-.9999)/k,.013)
    lt(.013,I(.059)*.25)
    lt(.25*k,k/2-.015-I(1.1)*1.9*(L+1)**2)
    lt(I(.704)*.9*1.9,1.204)
    lt(.048,.14*(1-1/k)-I(1.1)*I(.32)**2*I(.9)**2)
    lt((.204*L+2.204)**2,.048*k)
    lt(.0126,.14*(1-1/k)-.127)
    lt((I(.62)*1.9*(L+1)-.9*(L-1))/k,I(.0126)*I(.9)**2)
    lt(.396,I(.127)/.32)
    lt(I(.65)/1.65,.396)
    lt(.015,(I(.9999)*.1-.14*I(.1)**2)/1.1)
    lt(.0032,.0126*I(.65)**2/1.65)
    lt(I(1.1)/2.1-.396,.128)
    lt(.32,(.9999*I(.65)-.14*I(.65)**2)/1.65-.015)
    lt(.302*exp(-(1-I(.128)/.302)*a-I(.32)/.302-1),.0013)
    lt(I(.90)*(1+1/I(1.28))**2,2.86)
    lt(2*(exp(.5)-1),1.3)
    lt(exp(.5)/k,.004)
    lt((1.3/k)*(.015+2.86*L**2+(L-.9999)**2/(I(.56)*.996)),.5)
    lt(4.66*I(32)**2/exp(4.8)**2,.5)
    lt(I(1.1)*32/2.1,I(.70)*32-1-.015-I(2.86)*4/exp(1))
    lt(.99998,1-1/(k**2*.39))
    lt(I(.62)*.32/k,.00047)
    lt(I(2.1)*.39,.82)
    lt(I(2.1)*(1+L)/k**2+.388/k, (.82-I(2.1)*.39)*(a-1))
    lt(.61,I(.99998)*.62)
    lt(1/(4*I(.99998)*1.1),.228)
    lt(1/(I(5.04)+log(.39)),.25)
    lt(I(3.5)*I(.25)**2*(.14+I(.00047)/.39)/.39,.08)
    lt(.819,.82-.18*(1+L)/(k**2*(a-1)))
    lt(.181+I(.012),I(.99998)*.31)
    lt(.20+(I(.14)+.00047)/25,I(.99998)*.90)
    lt(.06,I(.99998)*1.1*(I(.62)/2.2)**2)
    lt(.943,1-(I(.62)/2.2)/5.04)
    lt(I(.06)*2*I(1.2)**2,I(.99998)*.943/(2*I(1.2)))
    lt(.896,I(.99998)*.90-I(.06)*I(.2)**2)
    lt(.252,.99995*log(8)/(5+log(8))*(1-1/(5+log(8))))
    lt(I(1.14)+.064,.252*(5+I(1.14)))
    lt(I(.06)*(1+I(.2)/8)**2,.064)


def example():
    # The original .013 coefficient fails for these rational inputs.
    k=I(423)
    l=1/k
    L=log(k)
    B=(k-l)/L
    tau=(k+l-B)/B
    r=I(.013123)
    e=I(.5)
    a=1+e
    Y=r-l
    J=r*log(r/l)-r+l
    M0=J/Y
    c=.32*e**2+a*(J-L*Y)
    diff=(a*(J-Y*Y/B)-tau*e*Y+.14*e**2*(1-r)-1.1*c**2)/a
    remainder=(.396*L+.604*M0-.015*Y-((L-.9999)*e+.14*e**2)/a)*Y
    lt(0,c)
    lt(c,.000006)
    lt(diff,.013*e**2/a+remainder-.000006)
    lt(.0126*e**2/a+remainder,diff)
    print('example, actual',diff,'former bound',.013*e**2/a+remainder)


if __name__=='__main__':
    endpoints()
    example()
    import audit
    print(audit.checks,'endpoint checks passed')
    cuts=list(map(f,[.5,2,6.04,12,24,32]))
    print(sum(low(l,h,s,t) for l,h in zip(cuts[2:],cuts[3:])
              for s,t in zip(cuts,cuts[1:])),'low cells')
    print(below(f(.39),Q(1)),'below-one cells')
    print(above(Q(1),Q(8)),'above-one cells')
