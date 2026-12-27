"""Directed rational checks for eight.md. Use python3 -B eight.py."""
from fractions import Fraction as F
from extension import loglower,logupper
from capped import xlow
from owner import expneg

def prior_check(Q,J,cap):
    def g(z):
        return Q*(z+F('.7'))/(z+F('7.386'))-F('.8')-J
    l,h=map(F,('.356','.357') if cap==F('.3') else ('.415','.416'))
    assert xlow(l)>1-cap and expneg(h)[1]<1-cap
    m=min(F('.5')-2*z/3+g(z) for z in [0,h])
    target=F('.24')*cap**2
    assert m>F('.24') and g(4)-1>target
    cells=[(l,F(4))]
    n=0
    worst=F(1)
    while cells:
        a,b=cells.pop()
        v=g(a)-1+xlow(b)*(1+(1+cap)*(a-g(a)))
        if v>target:
            n+=1
            worst=min(v,worst)
        else:
            assert b-a>F('.000001'),(a,b)
            cells.extend([(a,(a+b)/2),((a+b)/2,b)])
    print('prior',n,'boxes',float(min(m,worst/cap**2)))

def tangent(K,h,z0):
    end=1/(2*h)-1
    assert 0<z0<end
    val=(1+K)*z0+h*z0*z0-(1+z0)*loglower(1+z0)
    slope=max(abs(K+2*h*z0-u) for u in (loglower(1+z0),logupper(1+z0)))
    return val+slope*end

def check():
    assert __debug__
    d=F(425)
    n=d-1
    Llo,Lhi=loglower(d),logupper(d)
    R=F('2.226')
    p=F('.551')
    assert R*(1/d+F('.8')/Llo)-(R-1)*F('.7')/(Lhi+F('1.333'))<F('.184')
    tab=[('1','6.04','.012','.3','.03','.133','.10','.085','.122','.07052',
          ['5.038291','9.999344','17.674281','22.91282','28.478877']),
         ('1.28','5.92','.015','.34','.157','.147','.11','.105','.147','.07619',
          ['5.272759','10.571733','19.357682','25.291036','32.019412'])]
    for row in tab:
        A,Q,J,cap,D,sig,mu,tau,pay,s0=map(F,row[:-1])
        print('A',A)
        r=A/d
        q=(Lhi-loglower(A)/2)/(1-A/n)
        B=q*d/n
        F0=F('.003') if A==1 else F('.127')
        assert Q<Llo-logupper(A)/2-(1/n+A/(d-A))/2
        assert F0>logupper(A)/2+(1/n+A/(d-A))/2
        assert r*(B-1)<J and F0+r*(B-1)+q/n<D
        assert cap*(R-1)**2/(R*(R-1+cap))<sig
        assert r*(B-1)**2/(2*(1-2*B*r))/(1-r)<F('.039')
        prior_check(Q,J,cap)
        if A>1:
            gap=-q*(F('1.003')-F('1.98')/Lhi-A*A/n)-A+(
                1-q/Llo*(1-F('1.65')/d))*d*F('.6')+(A+A*A/2)/d
            assert gap>F('.14')
            print('support gap',float(gap))
        def drift(e):
            return tau*(e*loglower(e/r)-e+r-(B-F('.5'))*(e-r)**2)-sig*(
                F('1.003')*e*(D+logupper(1/e))-mu)
        slope=tau*(loglower(s0/r)-2*(B-F('.5'))*(s0-r))-sig*F('1.003')*(
            D+logupper(1/s0)-1)
        slope_hi=slope+F('1e-10')
        margin=drift(s0)-F('.2')*max(abs(slope),abs(slope_hi))
        assert margin>F('.00044') and drift(F('.2'))>0
        print('drift',float(margin))
        grid=list(map(F,['0','.3','.4','.48','.52','.551']))
        for lo,hi,z0 in zip(grid,grid[1:],map(F,row[-1])):
            K=hi/(1-tau)*(B-1)
            h=r*(B-F('.5'))*(1-F('.997')*lo/(1-tau))
            e=F('.2')
            psi=K+h*(e/r-1)-e/(e-r)*loglower(e/r)+1
            target=pay+lo/6+lo**2/12
            assert psi<F('.4') and (1-tau)*(e-r)*psi<target*F('.8')*lo**2
            price=(1-tau)*tangent(K,h,z0)*r/hi**2/F('.8')
            assert price<target
            print('peak',float(hi),round(float(price),6),'limit',round(float(target),6))
        def Z(e,p):
            return (1+r/e)*loglower(e/r)-1-p*(B-1)-(B-F('.5'))*(1-F('.997')*p)*(e-r)
        def ratio(e):
            return sig*(F('1.003')*e*(D+logupper(1/e))-mu)/(e-r)
        if A==1:
            assert min(Z(F(e),p) for e in ['.2','.65'])>F('.19')
            assert ratio(F('.2'))<F('.16')
            w=F('1.226')
            price=tangent(w,F('.0132'),F('2.65'))/w**2
            print('flat test',float(price))
            assert price<F('.91')
        else:
            assert Z(F('.2'),F('.439'))>F('.3')
            assert Z(F('.3'),F('.439'))>F('.3')
            assert Z(F('.2'),p)>0
            ee=list(map(F,['.3','.5','.6','.65']))
            for a,b in zip(ee,ee[1:]):
                assert min(Z(a,p),Z(b,p))>ratio(a)
            assert ratio(F('.2'))<F('.19')
            e=F('.65')
            t=1-R*(1-e)
            b=Q*e-F('.8')-J-t-F('.192')
            c=Q-R
            coeffs=[t*t*b+R*(-F0*e+(1-p)*Q*e*(1-e)-F('.513')),
                    2*R*t*b+c*t*t+R*(-F0+(1-p)*Q*(1-2*e)),
                    R*R*b+2*c*R*t-R*(1-p)*Q, R*R*c]
            assert min(coeffs)>F('.14')
            print('broad',*(round(float(x),6) for x in coeffs))

if __name__=='__main__':check()
