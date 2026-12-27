"""Independent rational checks of auxiliary constants in ../high/extension.md.

This complements owner.py and extension.py. It does not import their routines.
"""
from fractions import Fraction as F
import sys

if not __debug__:
    sys.exit("Run without -O")


def log_bounds(x):
    """Positive series after reduction to [1,2], with an explicit tail."""
    def reduced(a):
        u=(a-1)/(a+1)
        assert 0<=u<=F(1,3)
        floor=sum(2*u**j/j for j in range(1,32,2))
        return floor, floor+2*u**33/(33*(1-u*u))
    x=F(x)
    assert x>0
    if x<1:
        low,high=log_bounds(1/x)
        return -high,-low
    count=0
    while x>2:
        x/=2
        count+=1
    return tuple(a+count*b for a,b in zip(reduced(x),reduced(F(2))))


def lo(x):
    return log_bounds(x)[0]


def hi(x):
    return log_bounds(x)[1]


def verify():
    d=F(425)
    n=d-1
    L,U=log_bounds(d)
    assert F('6.052')<L<U<F('6.053')
    assert (F('.955')*U+1)/d+1/(n*d)<F('.017')
    assert (F('.955')*U/d)*(2*U+1-lo(F('.955')*L))<F('.155')
    assert F('1.003')+25/n*(F('5.55')*d/n-F('.9'))<F('1.279')
    assert (5+F(25,2))/d<F('.042')
    pars=[(5,'.16','.174','.051','.068','.813','.96'),
          (4,'.18','.198','.042','.077','.702','.86'),
          (3,'.25','.285','.033','.113','.558','.75'),
          (1,'.25','.285','.012','.113','0','0')]
    for A,delta,p,J,E,F0,N in pars:
        A=F(A)
        delta,p,J,E,F0,N=map(F,(delta,p,J,E,F0,N))
        assert lo(1+p)>delta
        q=(U-lo(A)/2)/(1-A/n)
        qlow=(L-hi(A)/2)/(1-A/n)
        B=d*q/n
        Bl=d*qlow/n
        Q0=L-hi(A)/2-(1/n+A/(d-A))/2
        assert Q0>F('5.23')
        assert Bl>F('5.32') and q/n<F('.015')
        assert q/L<F('1.014')
        assert A/d*(B-1)<J
        assert 2*(1+p)*(1/d+delta/L)<E
        assert (B-F('.5'))*A/d<F('.057')
        # q' = (1 - (A/n)B)/(1-A/n), B' = [d/(d-A-1)](1 - (A+1)B/d)
        assert 1-A*B/n>F('.9') and 1-(A+1)*B/d>F('.9')
        required=F('.75') if A in (4,5) else F('1.29')
        assert p*(Bl-1)>required
        if A==3:
            assert F('.18')*(Bl-1)>F('.75')
        if A==1:
            z=d/2-1
            assert (1+1/z)*lo(1+z)-1-(B-F('.5'))*z/d>F('.40')
            continue
        assert q<F('5.55') and (hi(A)+1/n+A/(d-A))/2<F0
        assert (q+p*U)/n<F('.019')
        assert -lo(N-F0-F('.023'))<(1-p)*F('5.23')/2
        pair=F('5.23')-2*(1+delta+J+F('.366'))-N*F('2.1')
        assert pair>0
        G=lo(A)/2-q*(A/n-F('1.65')/d)
        if A==5:
            D=F('.955')*L*(2*L+1-hi(F('.955')*U)-F('.017'))
            derivative=F('.955')*G*(2-1/L)
        else:
            D=d*F('.16' if A==4 else '.18')
            derivative=(1-1/L)*G*D/U
        assert derivative>F('1.33')
        assert (1-2/d)*D/U>10
        gap=-q*(F('1.003')-F('1.98')/U-A*A/n)-A+G*D/U+(A+A*A/2)/d
        assert gap>F('.019')
        print("A",A,"support gap >",round(float(gap),7)-1e-7,
              "derivative >",round(float(derivative),4)-1e-4,
              "pair margin",float(pair))
    assert 1+F('1.003')**3/(4*F('.715')*F('.34'))<3
    assert F('.285')*F('1.003')<F('.715')*F('.40')
    for s,target in [('1.2','.4'),('6','.4')]:
        y=F(s)
        assert (1+1/y)*lo(1+y)-1-F('.015')*y>F(target)
    assert lo(6)-1-F('1.014')*U*6/(n+6)>F('.40')
    assert lo(n)-1-F('1.014')*U/2>F('.40')
    assert F('1.003')/(2*(F('.997')*F('.715')+F('.285')*F('2.11')/3))<F('.55')
    assert F('1.003')/(2*F('.9988'))<F('.504')
    for bound,want in [('2.138','3.2'),('1.445','2')]:
        b=F(bound)
        assert F('1.003')*b*b/(2*(F('.97')*F('.715')+F('.285')*b/3))<F(want)
    assert F('.04')*(F('.55')*(-F('.19')-lo('.04'))**2-F('3.6'))<F('.058')
    # The maximum occurs at b=1+sqrt(1+3.84/.504), giving 2*.504*b*exp(-.19-b).
    b=F('3.935')
    assert (b-1)**2<1+F('3.84')/F('.504')
    assert hi(2*F('.504')*b/F('.065'))<b+F('.19')
    for B0,slack in [('.75','.328'),('1.29','.50')]:
        K=F(B0)
        assert hi(1+K/(1-F(slack)))<K
    assert F('.160')+lo('1.18')/6>F('.184')
    assert F('.743')**2*(F('5.23')*F('.8')-1-F('.25')-F('.051')-F('.235'))>1
    assert -lo('.003')<1+F('.94')*F('5.23')
    for R,k,b in [('1.285','.235','.366'),('1.168','.186','.334')]:
        R,k,b=map(F,(R,k,b))
        assert k+R*(1-2*k)**2/(4*(1-R*k))<b
    assert F('5.16')-2*(1+F('.155')+F('.059')+F('.334'))-F('1.95')*F('1.04')>0
    print("Independent auxiliary checks passed")


if __name__=="__main__":
    verify()
