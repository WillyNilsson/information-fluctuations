"""Evaluate actual erasure channels in compressed form, with 90-digit decimals."""
from decimal import Decimal as D, localcontext


def run(k, target):
    # One row, with the wrong-label entries stored by multiplicity.
    k = D(k)
    dmax = (1-2/k)*(k-1).ln()
    rho = target/dmax
    if not 0 < rho < 1:
        raise ArithmeticError("target outside channel family")
    correct = rho*(1-1/k)
    wrong = rho/(k*(k-1))
    erased = 1-rho
    output = (correct+(k-1)*wrong)/k
    cells = [(1, correct, output), (k-1, wrong, output), (1, erased, erased)]
    if not all(x > 0 and q > 0 for _, x, q in cells):
        raise ArithmeticError("nonpositive probability")
    mass = sum(n*x for n, x, _ in cells)
    divergence = sum(n*x*(x/q).ln() for n, x, q in cells)
    moment = sum(n*x*x/q for n, x, q in cells)
    slope = (moment-1)/target
    predicted = (k-1-1/(k-1))/(k-1).ln()
    # This is a numerical diagnostic. The analytic proof is in exact-large.pdf.
    errors = [abs(mass-1), abs(k*output+erased-1),
              abs(divergence/target-1), abs(slope/predicted-1)]
    if max(errors) > D('1e-50'):
        raise ArithmeticError(errors)
    print(f"d={k+1}, C={target} nats, observed slope={slope:.15f}")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 90
        for k in (3, 4, 423, 424, 1000, 1000000):
            for target in (D('0.01'), D('1e-30')):
                run(k, target)
    print("PASS: 12 positive-capacity witnesses, relative slope errors below 1e-50.")
