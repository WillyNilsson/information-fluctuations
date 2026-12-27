"""Exact scalar bounds for posterior.md, supplemental to the arc checks."""
from fractions import Fraction as R


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)
    print("PASS", label)


def exp_bounds(x):
    x = R(x)
    if x < 0:
        a, b = exp_bounds(-x)
        return 1/b, 1/a
    if x > 8:
        raise ValueError("outside range")
    s = t = R(1)
    for k in range(1, 41):
        t *= x/k
        s += t
    return s, s+t*x/41/(1-x/42)


def hi(x):
    return exp_bounds(x)[1]


def lo(x):
    return exp_bounds(x)[0]


n = R(73)
d = n+1
c = R('1.014')
z = R('.001') / R('4.29')
rho = R('1.0025')
check(R(3, 7)-R('.06') > R('.36')
      and R('.5')-4*R('.06') == R('.26')
      and R('.26')*R('.75')**2 == R('.14625')
      and R('.56')*R('.75') == R('.42')
      and R('.378') > R('.163') > R('.14625'), "unweighted remainders")
check(2/(R('1.5')-1/d)<R('1.4') and R('.10')*R('1.4')<R('.14625')
      and 1/R('.18')+1/R('.10')<16, "triangular discrimination")
check(hi('4.29') < n < lo('4.291') and hi('4.3') < d < lo('4.305')
      and 1/n+2*R('4.291')/d+z<R('.13')
      and rho*(d/n*hi(2*R('4.291')/d+z)-1)<R('.139'),
      "inflated weight cap")
check(n/(n-1)<c and
      rho*(c*(R('.507')*R('8.61')-1)*R('1.07')*R('9.61')/d
           +c*c*R('1.14')/1000)<R('.48'), "inflated slope cap")
check(1/rho>R('.99') and lo('2.303')>10
      and R('1.99')*R('.75')>R('2.303')-1+R('.048'),
      "large positive deviation above .1")
check(lo('1.8') > 6 and
      -R('.99')+R('1.99')*(R('1.8')/5+R('.009')*5)<0
      and 5*hi(-R('1.99')*R('1.1'))<R('.6')
      and R('1.99')*R('.9')>R('1.79') and R('1.99')*R('1.21')<R('2.42')
      and hi(R('2.42')-R('.79')*R('4.29'))<R('.6'),
      "large positive deviation up to .1")
b = R(3,8)-z-rho*(R('.12')*R('1.14')/(1-4/d)+R('.12')
                  +R('.68')*R('1.14')*(2/d+z/4))
a = 1+rho*R('.68')*R('1.14')*R('.14')/4
check(b/a>R(1,12) and (1-1/rho)/a>R(1,420) and 420*16==6720,
      "prior and posterior constants")
check(R('.5')-2/d>R('.47') and 4*420/R('.47')<3600, "arc interior")
check(R('1.014')+2+R('.06')/R('4.29')<4 and 4**2*8*32==4096,
      "straight-line reduction")
m = R('4.3')
check(2*(m*m+2*m+3)<4*m*m and
      (1-2/d)*R('4.29')>R('.96')*R('4.305') and R('.96')*m>4,
      "entropy and capacity constants")
check(R('1.415')**2>2 and 2*R('1.415')+4/R('.96')<R('7.1')
      and 82**2>6720 and R('3.5')**2>12
      and R('7.1')*82+R('1.5')*R('3.5')<600 and R('7.1')*4<29,
      "transport bounds")
