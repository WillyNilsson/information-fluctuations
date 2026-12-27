"""Exact endpoint signs for the price-independent close pair."""
from fractions import Fraction as Q


def phi(x, upper):
    y = (x - 1) / (x + 1)
    log = 2 * sum(y ** j / j for j in range(1, 21, 2))
    error = 2 * abs(y) ** 21 / (21 * (1 - y * y))
    return x * (log + (error if upper else -error)) - x + 1


h, R, r = Q('.29'), Q('.028'), Q('.54')
assert phi(1+r, False) > phi(1-r/Q('1.21'), True)
for q, margin in [(Q('1.21'), Q('.0004')), (Q('1.4'), Q('.0008'))]:
    lower = (r*r - (2 + q*(h-R) - R) * phi(1+r, True)
             + r*r/q - q*(2-h) * phi(1-r/q, True))
    assert lower > margin
    print('PASS q', q, 'lower bound', margin)

