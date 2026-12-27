"""Directed ancillary checks for higher.tex. From an extracted archive, run
python3 -B higher/inputs.py. Both sibling programs are part of the proof.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"generalization"))
from examples import check, cases, upper, dimensions
from verify import D, up, gain, cost
from transfer import log_bounds
from fractions import Fraction as F

def need(ok):
    if not ok:
        raise ArithmeticError("initial box bound")

# Ternary gain upper bound and the order-two four- and five-symbol witnesses.
check(*cases[-1])
dimensions()
need(91991*10 - 2*32283*10 > 274000)
need(62816*10 - 32283*10 > 274000)
# s>=1/5 gives H<5.6. For H<=11/8 use the written cubic estimate.
need(cost(23*D//5)[0] > 5*D)
upper(256,274*D//1000,3*D//8,up(23*D,5))
# Bound on a high contact, price floor and coarse upper cutoff.
def phi(r):
    return r*log_bounds(r)[1]-r+1
need(phi(F(4))<3)
need(phi(F(3))<F('1.3'))
Y=F('4.2')
need(phi(Y)<3 and (Y-1)**2-2*phi(Y)>Y)
need(4*log_bounds(100)[1]**2 < 98)
need(log_bounds(4)[0] > 1)
need(log_bounds(100)[0] > 2)
need(4*log_bounds(4)[1]<F('6.25'))
print("PASS: initial scale, ratio, price and value cutoffs for both stationary systems.")
