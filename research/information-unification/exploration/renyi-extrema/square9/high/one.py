"""Directed rational checks for one.md. Run python3 -B one.py."""
from fractions import Fraction as F
from functools import lru_cache
from extension import loglower,logupper
from capped import xlow
from owner import expneg
from eight import tangent

@lru_cache(None)
def loglo(x):
    return loglower(x)
@lru_cache(None)
def loghi(x):
    return logupper(x)

def qmin(a,b,c,l,h):
    if b+2*a*l>=0:return c+l*(b+a*l)
    if b+2*a*h<=0:return c+h*(b+a*h)
    return c-b*b/(4*a)

def prior(Q,J,cap):
    def g(z,t):
        return Q*(z+1-t)/(F('5.083')+loghi(1/t)+z)-1-J
    l,h=map(F,('.415','.416') if cap==F('.34') else ('.430','.431'))
    assert xlow(l)>1-cap and expneg(h)[1]<1-cap
    m=min(F('.5')-2*z/3+g(z,F('.12')) for z in [0,h])
    target=F('.209')*cap**2
    assert m>F('.209') and g(4,F('.2'))-1>target
    cells=[(l,F(4))]
    n=0
    worst=F(1)
    while cells:
        a,b=cells.pop()
        v=max(g(a,F(t)) for t in ('.12','.16','.20','.24'))
        val=v-1+xlow(b)*(1+(1+cap)*(a-v))
        if val>target:
            n+=1
            worst=min(val,worst)
        else:
            assert b-a>F('.000001'),(a,b)
            cells.extend([(a,(a+b)/2),((a+b)/2,b)])
    print('prior',n,'boxes',float(min(m,worst/cap**2)))

def removal():
    # r=x/m in [0,2.719]. m is the assigned posterior maximum.
    def k(x):
        if x<=1:return F('.115')*min(1-x,F('.35'))**2
        return F('.225')*(x-1)**2/x
    cells=[(F(0),F(1),F(0),F('2.719'))]
    n=0
    worst=F(1)
    while cells:
        a,b,l,h=cells.pop()
        z=max(F(0),2*(F('2.225')-h)/(F('2.225')+h))
        f=max(F(0),z-F('.02'))/(F('8.2')+z)
        v=qmin(F('1.042')*l*(1-f),F('5.95')*f-F('.458')*h-F('1.2'),
               F('.6')-max(k(a*l),k(b*h)),a,b)
        if v>F('.054'):
            worst=min(worst,v); n+=1
        else:
            assert h-l>F('1e-6'),(a,b,l,h,v)
            if 3*(b-a)>h-l:
                m=(a+b)/2
                cells.extend([(a,m,l,h),(m,b,l,h)])
            else:
                r=(l+h)/2
                cells.extend([(a,b,l,r),(a,b,r,h)])
    print('removal boxes',n,'margin over affine',float(worst))

def entropy():
    for hi,y,eta in [('.25','1.5','.13'),('.45','4','.16'),('.5','6','.18'),
                      ('.55','12','.22'),('.575','14','.24'),('.633','24','.29')]:
        hi,y,eta=map(F,(hi,y,eta))
        j=(1+y)/y*loglo(1+y)-1
        gamma=1-F('.015')*y/j
        b=F('1.003')
        assert j-F('.015')*y>hi/(1-hi)*b
        assert b*b/(2*gamma*(1-hi)+hi*b)<eta*loglo(F(424)/(1+y))

def run():
    assert __debug__
    entropy()
    removal()
    d=F(425)
    n=d-1
    Llo,Lhi=loglo(d),loghi(d)
    R=F('2.719')
    grid=list(map(F,['0','.25','.35','.45','.50','.55','.575','.60','.615','.625','.633']))
    charges=list(map(F,['.13','.16','.16','.18','.22','.24','.29','.29','.29','.29']))
    rows=[('1','6.04','.012','.34','.030','.180','.104','.105','.081808',
           ['3.527896','7.367073','15.429839','21.615555','31.736699','36.995774',
            '44.941448','49.266913','52.459403','55.400617']),
          ('1.2','5.95','.015','.35','.124','.184','.125','.115','.077049',
           ['3.664161','7.745783','16.835420','23.853627','36.539915','42.474917',
            '53.110366','58.016302','61.690768','65.313987'])]
    for row in rows:
        A,Q,J,cap,D,sig,tau,K0,s0=map(F,row[:-1])
        print('A',A)
        r=A/d
        q=(Lhi-loglo(A)/2)/(1-A/n)
        B=q*d/n
        F0=F('.003') if A==1 else F('.094')
        assert Q<Llo-loghi(A)/2-(1/n+A/(d-A))/2
        assert F0>loghi(A)/2+(1/n+A/(d-A))/2
        assert r*(B-1)<J and F0+r*(B-1)+q/n<D
        assert cap*(R-1)**2/(R*(R-1+cap))<sig
        neg=r*(B-1)**2/(2*(1-2*B*r))/(1-r)
        assert neg<(F('.032') if A==1 else F('.037'))
        prior(Q,J,cap)
        if A>1:
            gap=-q*(F('1.003')-F('1.98')/Lhi-A*A/n)-A+(
                1-q/Llo*(1-F('1.65')/d))*d*F('.8')+(A+A*A/2)/d
            assert gap>F('.25')
            print('support gap',float(gap))
        def drift(e):
            return tau*(e*loglo(e/r)-e+r-(B-F('.5'))*(e-r)**2)-sig*(
                F('1.003')*e*(D+loghi(1/e))-F('.11'))
        slope=tau*(loglo(s0/r)-2*(B-F('.5'))*(s0-r))-sig*F('1.003')*(
            D+loghi(1/s0)-1)
        slope_hi=slope+F('1e-10')
        margin=drift(s0)-F('.2')*max(abs(slope),abs(slope_hi))
        print('drift',float(margin))
        assert margin>0 and drift(F('.2'))>0
        for lo,hi,eta,z0 in zip(grid,grid[1:],charges,map(F,row[-1])):
            K=hi/(1-tau)*(B-1)
            h=r*(B-F('.5'))*(1-F('.997')*lo/(1-tau))
            e=F('.2')
            psi=K+h*(e/r-1)-e/(e-r)*loglo(e/r)+1
            H=sum(lo**i/((i+1)*(i+2)) for i in range(8))
            target=H-F('.11')-K0-eta*(1-loglo(1/(1-lo)))
            assert psi<F('.8') and (1-tau)*(e-r)*psi<target*F('.8')*lo**2
            price=(1-tau)*tangent(K,h,z0)*r/hi**2/F('.8')
            assert price<target
            cells=[(F('.2'), F('.70') if A==1 else F('.72'))]
            count=0
            tiny=1
            while cells:
                a,b=cells.pop()
                t=a-r
                Z=(1+r/b)*loglo(a/r)-1-hi*(B-1)-(B-F('.5'))*(1-F('.997')*hi)*(b-r)
                gain=min(t*Z,b*Z)+(1-hi)*(t**3/6+t**4/12+t**5/20)
                debit=sig*max(0,F('1.003')*b*(D+loghi(1/a))-F('.11'))
                v=gain-debit+(1-b)*lo**2*target
                if v>0:
                    count+=1
                    tiny=min(tiny,v)
                else:
                    assert b-a>F('1e-6'),(a,b,v)
                    m=(a+b)/2
                    cells.extend([(a,m),(m,b)])
            print('peak',float(hi),round(float(price),6),'limit',round(float(target),6),
                  'middle cells',count,'margin >',int(tiny*10**10),'*10^-10')
        if A>1:
            e=F('.72')
            p=F('.633')
            t=1-R*(1-e)
            b=Q*e-F('.515')-F('1.5')*t-F('.21')
            c=Q-F('1.5')*R
            coeffs=[t*t*b+R*(-F0*e+(1-p)*Q*e*(1-e)-F('.437')),
                    2*R*t*b+c*t*t+R*(-F0+(1-p)*Q*(1-2*e)),
                    R*R*b+2*c*R*t-R*(1-p)*Q, R*R*c]
            assert min(coeffs)>F('.007')
            print('broad',*(round(float(x),6) for x in coeffs))

if __name__=='__main__':run()
