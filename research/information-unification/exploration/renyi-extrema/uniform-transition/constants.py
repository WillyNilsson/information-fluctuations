"""Exact rational bounds for the scalar comparisons in full.tex.
No numerical optimization or sampling. Standard-library Python only.
"""
from fractions import Fraction as R


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)
    print("PASS", label)


def log_lo(y):
    # Split off powers of two before summing 2 atanh(z).
    y = R(y)
    if y < 1:
        raise ValueError("outside range")
    if y > 2:
        return log_lo(2) + log_lo(y / 2)
    z = (y - 1) / (y + 1)
    return 2 * sum(z**i / i for i in range(1, 41, 2))


def exp_lo(x):
    x = R(x)
    term = total = R(1)
    for i in range(1, 36):
        term *= x/i
        total += term
    return total


def check_precision():
    d = R(74)
    c = R('1.014')
    T = R('8.61')
    q = R('.507')*T
    P = R('1.07')*(1+T)/d
    check(log_lo(73)>4 and 2*log_lo(74)>R('8.6') and exp_lo('4.305')>74,
          "logarithm endpoints")
    check(d/73<c and R(73,144)<R('.507') and (1+T)/d<R('.13'),
          "parameter envelopes")
    h = R('.13')
    check(1+h+h*h/2/(1-h/3)<1+R('1.07')*h and P<R('.14'),
          "exponential bound on the positive prior deviation")
    check(c*q/d<R('.06') and c*(q-1)*P<R('.48')
          and (c*(q-1))**2/d<R('.16') and (c*q-1)**2/d<R('.17'),
          "four parameter estimates")
    # These are upper bounds for logarithmic derivatives wrt T on T>=8.6.
    h = R('8.6')
    check(2*R('.507')/(R('.507')*h-1)<R('.5') and 2/(1+h)<R('.5'),
          "envelopes decrease after multiplication by exp(-T/2)")
    check(2*R(72,73)*3>c and R('.88')>2*(c-1)
          and 4*R('.86')>2+2*R('.48')/R('.88'), "strict comparison transfer")
    check(R('.8')-R('.25')-R('1.25')/73>0 and
          R('.17')/(2*R('.88'))<R('.12') and R('.12')/R('.16')==R('.75'),
          "dominant coordinate near a vertex")

    def j_lo(x):
        x = R(x)
        return ((1+x)*log_lo(1+x)-x)/x

    check(j_lo('.72')/R('.72')>R(1,3)+R('.06'),
          "quadratic loss before the constrained minimum")
    h = log_lo('1.8')
    check(R('1.8')*h-R('1.48')*R('.8')-R('.06')*R('.64')+R('.1728')>R('.008')
          and h>R('.576') and exp_lo('.589')>R('1.8')
          and R('.008')-R('.08')*R('.013')>0,
          "tangent at 0.8 is strictly positive")
    check(j_lo('.45')-R('.06')*R('.45')>R('.163')
          and j_lo('.45')/R('.45')-R('.06')>R('.378')
          and j_lo(3)-R('.18')>R('.56') and R(74,72)<R('1.028')
          and log_lo(37)-1-(R('1.028')*R('4.305')-R('.5'))/2>R('.56'),
          "dominant coordinate at the join")
    check(R('.48')<R('.86')*R('.56') and R('.14')<R('.86')*R('.163')
          and R('1.45')/74<R('.02') and 4*R('.86')*R('.378')*R('.78')>1,
          "tangent comparisons and completed square")
    check(R('.12')+R('.68')*R('.98')>R('.78')
          and R(3,8)-R('.12')*(1+R('1.14')/(1-4/d))-R('.68')*R('2.28')/d>R('.089')
          and 1+R('.68')*R('1.14')*R('.14')/4<R('1.028')
          and R('.089')*12>R('1.028'), "stability coefficient exceeds 1/12")


if __name__ == "__main__":
    check_precision()
