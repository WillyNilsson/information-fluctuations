"""Direct finite differences on exact-capacity levels. Diagnostic only."""
from decimal import Decimal as D, getcontext

getcontext().prec = 128


def parameters(z, t):
    e = (-z).exp()
    u = 1 - e
    a = z * e / u
    k = a + z
    s = (-k).exp()
    h = (1 - s) / k
    n = 1 + u * (-a).exp()
    p = (-a).exp() / n
    y0 = u * p
    w = (-a * t).exp()
    v = (-k * t).exp()
    j = (1 - (-z * t).exp()) / (z * t)
    f = h - 1 + (1 - w) / t + (1 - s) * w + (1 - s - a) * w * j - (h - s) * v
    d0 = n ** (t - 2) * (-a).exp() * u * t * f / w
    d1 = y0 * (1 - p) * n**t * (1 / w + 1 + t - (1 - e ** (1 + t)) / u)
    return n.ln(), y0, u, d0, d1


def direct(capacity, y0, u0, t, rho=None):
    """Solve both binary divergence constraints and sum the four atoms."""
    eta = (y0 / (1 - y0)).ln()
    y, u, v = y0, u0, D(0)
    if rho is not None:
        for _ in range(6):
            y = 1 / (1 + (-eta).exp())
            v = 1 / (1 + (rho - eta).exp())
            error = (1 - v).ln() - (1 - y).ln() - rho * v - capacity
            eta -= error / (y - v - rho * v * (1 - v))
        for _ in range(6):
            error = u * (u / y).ln() + (1 - u) * ((1 - u) / (1 - y)).ln() - capacity
            u -= error / ((u / (1 - u)).ln() - eta)
    p = (y - v) / (u - v)
    total = D(0)
    for row_weight, row in ((p, u), (1 - p, v)):
        for mass, output in ((row, y), (1 - row, 1 - y)):
            if mass:
                total += row_weight * output * (mass / output) ** (1 + t)
    return eta, v, total


def derivative(args, rho):
    step = D("1e-18")
    a, _, f = direct(*args, rho - step)
    b, _, g = direct(*args, rho + step)
    return (g - f) / (b - a)


for z0, t0 in [(".1", "2.48"), (".35", "2.48"), (".75", "2.48"),
               ("2.25", "3"), ("2.3", "3"), ("6", "5.5")]:
    z, t = D(z0), D(t0)
    capacity, y0, u0, d0, d1 = parameters(z, t)
    args = (capacity, y0, u0, t)
    rho = D(80)
    observed = derivative(args, rho)
    discrepancy = abs(observed - (d0 - d1 / rho))
    if discrepancy >= D("1e-26"):
        raise ArithmeticError("derivative mismatch")
    print(f"PASS z={z} t={t} D0={d0:.10f} residual at rho=80 {discrepancy:.3E}")
    if z in (D("2.25"), D("2.3")):
        boundary = d1 / d0
        if not derivative(args, boundary - D("1e-14")) < 0 < derivative(args, boundary + D("1e-14")):
            raise ArithmeticError("stationary point bracket")
        _, v, value = direct(*args, boundary)
        endpoint = direct(*args)[2]
        gain = value - endpoint
        relative_error = abs(gain / (capacity.exp() * d0 * (-boundary).exp()) - 1)
        if relative_error > D("1e-16"):
            raise ArithmeticError("gain mismatch")
        print(f"PASS rho≈{boundary:.8f} v≈{v:.6E} gain≈{gain:.6E} relative error {relative_error:.3E}")
