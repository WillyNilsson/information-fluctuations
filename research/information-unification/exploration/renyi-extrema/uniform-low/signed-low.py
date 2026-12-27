"""Small rational checks for signed-low.md. No third-party dependencies."""
from fractions import Fraction as Q


def check(ok):
    if not ok:
        raise ArithmeticError("failed margin")


def exponential(x):
    """Lower and upper bounds from the degree-80 Taylor polynomial."""
    x = Q(x)
    check(0 <= x < 82)
    term = total = Q(1)
    for j in range(1, 81):
        term *= x / j
        total += term
    return total, total + (term*x/81)/(1-x/82)


def lo(x):
    return exponential(x)[0]


def hi(x):
    return exponential(x)[1]


check(1/lo(15)**2+300/lo(15)<Q('.001'))
check(hi('3.6')<37 and hi('3.5')<36)
check(hi('5.5')<10*Q('5.5')*Q('4.5') and lo(6)>300)
check(60*Q('3.5')/(Q('5.5')*Q('4.5')**2*Q('.999'))<Q('1.89'))
check(3*(2-120/hi(6))**2/(Q('.999')*Q('4.75'))<Q('1.84'))
check(Q('.68')**2*Q('1.9')<Q('.9'))
check(Q('.9')*Q('.999')>Q('.899'))
a=Q('9.24')
check(8**2<1+60/Q('.899')<(a-1)**2)
check(2/(Q('.899')*8)<Q('.28'))
check(15/(Q('.999')*lo(15-a))<Q('.2'))
check(2*15**2/(9*Q('.999')*lo(16-a))<Q('.06'))
check(Q('.899')*(1-2/Q('3.6'))>Q('.63')**2)
check(2/Q('.63')<Q('3.2'))
check((Q('3.2')*Q('.06')/2)**2<15*Q('.025')**2)
check(37*Q('.6')/Q('4.6')+2>Q('6.82'))
check(Q('.1')*Q('6.82')*Q('.6')*Q('2.6')>1)
print('PASS: signed low-row bounds for L >= 15')
