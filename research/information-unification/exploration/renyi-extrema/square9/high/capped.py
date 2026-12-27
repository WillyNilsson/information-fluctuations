"""Directed rational checks for capped.md. Run from this directory.
All printed floats are summaries of completed exact checks.
"""
from functools import lru_cache
from extension import loglower, logupper
from owner import prior, expneg, exppos, fval
from fractions import Fraction as F

@lru_cache(None)
def xlow(z):
    return expneg(z)[0]

def check_prior(Q,dt,J):
    # For 0<=z<=.357 use H>=.5-2z/3 and concavity.
    def g(z):
        return Q*(z+dt-F('.1'))/(z+F('7.386'))-dt-J
    h=min(F('.5')-2*z/3+g(z) for z in [0,F('.357')])
    assert h>F('.26') and g(4)-1>F('.0234')
    assert xlow(F('.356'))>F('.7') and expneg(F('.357'))[1]<F('.7')
    cells=[(F('.356'),F(4))]
    n=0
    worst=F(1)
    while cells:
        a,b=cells.pop()
        # z>=-log(.7) gives x<=.7. The expression increases in g,
        # x and z, taking g=g(a) before the x and z substitutions.
        v=g(a)-1+xlow(b)*(1+F('1.3')*(a-g(a)))
        if v>F('.0234'):
            n+=1
            worst=min(v,worst)
        else:
            assert b-a>F('.000001'),(a,b)
            cells.extend([(a,(a+b)/2),((a+b)/2,b)])
    print('negative prior cells',n,'minimum / .09',float(worst/F('.09')),'small',float(h))

def small_negative():
    # y/F * exp(-F) on [0,4], F=j_0(y)-.0081y
    margin=10
    for i in range(400):
        a,b=F(i,100),F(i+1,100)
        t=fval(a,F('.0081'))
        v=b/(fval(b,F('.0081'))*exppos(t))
        margin=min(margin,F('2.04')-v)
    assert margin>0
    print('400 small-coordinate cells, minimum margin',float(margin))

def data():
    assert __debug__
    small_negative()
    rows=[('2','.25','.38','1.463','.317','5.70','.023','.096','.351','.389','.058','.03242','.171'),
          ('1.5','.38','.60','1.823','.452','5.84','.018','.186','.207','.240','.100','.05328','.192'),
          ('1',None,'.60','1.823','.452','5.84','.018','.186','.003','.030','.100','.03620','.202')]
    d=F(425)
    n=d-1
    Llo,Lhi=loglower(d),logupper(d)
    for row in rows:
        A=F(row[0])
        dt,R,p,Q,J,V,F0,D0,sig,s0,kappa=map(F,row[2:])
        r=A/d
        q=(Lhi-loglower(A)/2)/(1-A/n)
        B=q*d/n
        assert Q < Llo-logupper(A)/2-(1/n+A/(d-A))/2
        assert r*(B-1)<J
        assert R*(1/d+dt/Llo)<V
        assert F0 > logupper(A)/2+(1/n+A/(d-A))/2
        assert F0+r*(B-1)+q/n<D0
        assert F('.3')*(R-1)**2/(R*(R-1+F('.3')))<sig
        print('A',A)
        if A>1:
            h=F(row[1])
            gap=-q*(F('1.003')-F('1.98')/Lhi-A*A/n)-A+(
                1-q/Llo*(1-F('1.65')/d))*d*h+(A+A*A/2)/d
            assert gap>F('.03')
            print('support gap',float(gap))
            check_prior(Q,dt,J)
        # Lower bound for .1 G/lambda - sig * (mu-.09)
        def drift(e):
            return (e*loglower(e/r)-e+r-(B-F('.5'))*(e-r)**2)/10-sig*(
                F('1.003')*e*(D0+logupper(1/e))-F('.09'))
        slope=F('.1')*(loglower(s0/r)-2*(B-F('.5'))*(s0-r))-sig*F('1.003')*(
            D0+logupper(1/s0)-1)
        slope_hi=slope+F('1e-10')
        margin=drift(s0)-F('.2')*max(abs(slope),abs(slope_hi))
        assert margin>F('.00019') and drift(F('.2'))>0
        print('drift margin',float(margin))
        for end,want in [('.2','.19'),('.6','.19'),('.65','.12')]:
            e=F(end)
            Z=(1+r/e)*loglower(e/r)-1-p*(B-1)-(B-F('.5'))*(1-F('.997')*p)*(e-r)
            assert Z>F(want)
        if A>1:
            # Polynomial for the assigned broad output at e0=.65.
            e0=F('.65')
            t=1-R*(1-e0)
            b=Q*e0-dt-J-t-kappa
            c=Q-R
            coeffs=[t*t*b+R*(-F0*e0+(1-p)*Q*e0*(1-e0)-F('.758')),
                    2*R*t*b+c*t*t+R*(-F0+(1-p)*Q*(1-2*e0)),
                    R*R*b+2*c*R*t-R*(1-p)*Q, R*R*c]
            assert min(coeffs)>F('.04')
            print('broad coefficients',*(round(float(x),6) for x in coeffs))
        neg=r*(B-1)**2/(2*(1-2*B*r))/(1-r)
        assert neg<F('.057')
        for lo,hi,s in {
            F('2'):[('0','.30','5.329015'),('.30','.317','5.346679')],
            F('1.5'):[('0','.30','5.208633'),('.30','.4','10.414965'),('.4','.452','14.94481')],
            F('1'):[('0','.30','5.241504'),('.30','.4','10.497904'),('.4','.452','14.967255')]
        }[A]:
            lo,hi,z0=map(F,(lo,hi,s))
            K=hi/F('.9')*(B-1)
            h=r*(B-F('.5'))*(1-F('.997')*lo/F('.9'))
            end=1/(2*h)-1
            assert 0<z0<end
            e=F('.2')
            assert e/(e-r)*loglower(e/r)-1-K-h*(e/r-1)>F('.06')
            v=(1+K)*z0+h*z0*z0-(1+z0)*loglower(1+z0)
            slope=max(abs(K+2*h*z0-u) for u in (loglower(1+z0),logupper(1+z0)))
            price=F('.9')*(v+slope*end)*r/hi**2/F('.8')
            limit=F('.1') if A==1 and lo==0 else F('.14') if A==1 else F('.192')
            assert price<limit
            print('peak',float(hi),float(price))

if __name__=='__main__':data()
