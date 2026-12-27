"""Enclose the unique positive crossing for d = 425 using rational endpoints."""
from counter.audit import I, log, f

def compare(A):
    d, k, n = 425, 423, 424
    B = (k-1/I(k))/log(k)
    e = I(A)/d
    C = log(d)+(1-e)*log(1-e)+e*log(e/n)
    return C, 1+B*C-d*((1-e)**2+e**2/n)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    a,b = '5.70376501227','5.70376501228'
    l,u = '5.899712004849','5.899712004850'
    c_hi,g0 = compare(a)
    c_lo,g1 = compare(b)
    assert g0.hi < 0 < g1.lo, (g0,g1)
    assert f(l) < c_lo.lo < c_hi.hi < f(u), (c_lo,c_hi)
    print('d = 425, the gap line minus symmetry changes from negative to positive')
    print(a, '< A_cross <', b)
    print(l, '< C_cross <', u)
