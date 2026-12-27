"""Finite rational checks for extension.md. Run from this directory.
All printed floats are diagnostics after exact rational assertions.
"""
from fractions import Fraction as F
from owner import prior, loglower

def logupper(x):
    assert 1 <= x <= 512
    # At most ten copies of the 12-term atanh tail at 1/3.
    return loglower(x) + F('1e-10')

def test():
    assert __debug__
    d=F(425)
    n=d-1
    Llo,Lhi=loglower(d),logupper(d)
    pars={5:('.16','.174','.051','.068','.813'),
          4:('.18','.198','.042','.077','.702'),
          3:('.25','.285','.033','.113','.558'),
          1:('.25','.285','.012','.113','0')}
    prior_bounds=[prior(F(i+1,250)) for i in range(1000)]
    for A,row in pars.items():
        dt,p,theta,ex,loss=map(F,row)
        A=F(A)
        q=(Lhi-loglower(A)/2)/(1-A/n)
        B=d*q/n
        assert A/d*(B-1)<theta
        assert 2*(1+p)*(1/d+dt/Llo)<ex
        assert (A/d)*(B-1)**2/(2*(1-2*A/d*B))/(1-A/d)<{
            5:F('.128'),4:F('.104'),3:F('.081'),1:F('.032')}[A]
        for e,want in [(F('.2'),F('.18')),(F('.5'),F('.13'))]:
            r=A/d
            factor=1 if e==F('.2') else 1-F('.997')*p
            x=(1+r/e)*loglower(e/r)-1-p*(B-1)-(B-F('.5'))*factor*(e-r)
            assert x>want
        def prior_tangent(z):
            data=[('.02','3.773'),('.05','2.856'),('.1','2.163'),('.2','1.470')]
            return max((z+dt-F(t))/(1+(z+F(b))/F('5.23')) for t,b in data)
        low=min(prior_bounds[i]+prior_tangent(F(i,250)) for i in range(1000))-dt-theta
        assert low>F('.33') and prior_tangent(F(4))-1-dt-theta>F('.33')
        print('A',A,'prior lower',float(low))
        if A==1:continue
        H=F('.955')*Llo
        entropy=H*(2*Llo+1-logupper(F('.955')*Lhi)-F('.017')) if A==5 else d*{4:F('.16'),3:F('.18')}[A]
        gap=-q*(F('1.003')-F('1.98')/Lhi-A*A/n)-A+(
            1-q/Llo*(1-F('1.65')/d))*entropy+(A+A*A/2)/d
        assert gap>F('.019'),(A,float(gap))
        print('A',A,'support gap',float(gap))
        # Polynomial coefficients at e=1/2 for the broad case.
        R=1+p
        u=1-R/2
        Q=F('5.23')
        t=Q/2-1-dt-theta-F('.122')-ex
        coeffs=[u*u*t+R*(-loss/2+(1-p)*Q/4-F('.717')),
                2*u*R*t+u*u*Q-R*loss, R*R*t+2*u*R*Q-R*(1-p)*Q,Q*R*R]
        assert min(coeffs)>F('.06')
        print('A',A,'broad coefficients',*(round(float(x),6) for x in coeffs))
    for A,a,floor,z0,target in [(5,'.174','0','1.52118','.214'),
                                (4,'.198','0','1.84927','.187'),
                                (3,'.18','0','1.53273','.147'),
                                (3,'.285','.18','3.49433','.184'),
                                (1,'.285','0','3.6872','.075')]:
        p=F(pars[A][1])
        a,floor,z0,target=map(F,(a,floor,z0,target))
        A=F(A)
        B=d*(Lhi-loglower(A)/2)/(d-1-A)
        K=a*(B-1)
        h=A/d*(B-F('.5'))*(1-F('.997')*floor)
        end=1/(2*h)-1
        assert 0<z0<end
        left=loglower(1+z0)
        right=logupper(1+z0)
        val=(1+K)*z0+h*z0*z0-(1+z0)*left
        slope=max(abs(K+2*h*z0-u) for u in (left,right))
        bound=(val+slope*end)*A*(1+p)/d/a**2
        assert bound<target
        print('A',A,'peak',float(a),float(bound))

if __name__=='__main__':test()
