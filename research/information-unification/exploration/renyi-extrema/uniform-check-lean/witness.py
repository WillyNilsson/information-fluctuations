"""Independent fixed-point interval check of all 423 proposed relaxed witnesses.

Only the proposal step uses floating point. The proof uses integer endpoints
scaled by 2**180 for all arithmetic, including log and exp. A certified
contraction in five variables replaces the two-variable witness solver.
"""

from math import exp, factorial, isfinite, log
from pathlib import Path
import sys

ONE = 1 << 180
N = 5


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


class Box:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        check(type(lo) is int and type(self.hi) is int and self.lo <= self.hi, "endpoints")

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        y = exact(other)
        return Box(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, other):
        y = exact(other)
        return Box(self.lo - y.hi, self.hi - y.lo)

    def __rsub__(self, other):
        return exact(other) - self

    def __mul__(self, other):
        if type(other) is int:
            a = self.lo * other
            b = self.hi * other
            return Box(min(a, b), max(a, b))
        y = exact(other)
        p = self.lo * y.lo, self.lo * y.hi, self.hi * y.lo, self.hi * y.hi
        return Box(min(p) // ONE, -(-max(p) // ONE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = exact(other)
        check(y.lo > 0, "positive divisor")
        a = self.lo * ONE
        b = self.hi * ONE
        return Box(min(a // y.lo, a // y.hi), -min(-b // y.lo, -b // y.hi))

    def __rtruediv__(self, other):
        return exact(other) / self

    def mag(self):
        return max(abs(self.lo), abs(self.hi))

    def point(self):
        return Box((self.lo + self.hi) // 2)

    def thick(self, radius):
        return Box(self.lo - radius, self.hi + radius)


def exact(x):
    if type(x) is int:
        return Box(x * ONE)
    check(type(x) is Box, "no floats in interval arithmetic")
    return x


def proposal(x):
    check(isfinite(x), "proposal")
    a, b = x.as_integer_ratio()
    return Box((a * ONE) // b)


# For 0 <= t <= 1/3, the unused part of 2 atanh t is below one unit.
terms = 64
check(18 * ONE < 8 * (2 * terms + 1) * 3 ** (2 * terms + 1), "log remainder")


def lseries(t):
    step = t * t
    z = t
    inc = exact(0)
    for i in range(terms):
        inc += z / (2 * i + 1)
        z *= step
    return 2 * inc + Box(0, 1)


LOGTWO = lseries(exact(1) / 3)


def logpoint(a):
    check(a >= ONE, "log argument")
    m = (a // ONE).bit_length() - 1
    base = ONE << m
    check(base <= a < 2 * base, "log normalization")
    return m * LOGTWO + lseries(Box(a - base) / Box(a + base))


def ln(t):
    t = exact(t)
    return Box(logpoint(t.lo).lo, logpoint(t.hi).hi)


degree = 36
check(ONE < 8 ** (degree + 1) * factorial(degree + 1), "exp remainder")


def decay(v):
    check(0 <= v.lo <= v.hi <= 512 * ONE, "exp argument")
    t = v / 4096
    val = exact(1)
    for i in range(degree, 0, -1):
        val = 1 - t * val / i
    val = val.thick(1)
    for _ in range(12):
        val *= val
    return Box(max(0, val.lo), min(ONE, val.hi))


# Coordinates are H, s, price, v=-log(u), w=-log(ell).
# The residuals are three entry equations, the equality of priced row
# gains, and the column scale equation with the mass denominator cleared.
def residual(k, x, rigorous):
    H, s, price, v, w = x
    Z = ln(H) if rigorous else log(H)
    u = decay(v) if rigorous else exp(-v)
    ell = decay(w) if rigorous else exp(-w)
    high = H * Z - H + 1
    low = 1 - u * (1 + v)
    small = 1 - ell * (1 + w)
    cost = high + (k - 1) * low
    sq = (H - 1) * (H - 1) + (k - 1) * (u - 1) * (u - 1)
    gain = (ell - 1) * (ell - 1) - 2 * small
    displacement = H + (k - 1) * u - k
    F = [
        2 * (H - 1) - s * Z - price,
        2 * (u - 1) + s * v - price,
        2 * (ell - 1) + 2 * w - price,
        sq - 2 * cost - price * displacement - k * (gain - price * (ell - 1)),
        (1 - ell) * (sq - s * cost) + displacement * gain,
    ]
    J = [[] for _ in F]
    for i in range(N):
        dh, ds, dl, dv, dw = [int(i == j) for j in range(N)]
        du, de = -u * dv, -ell * dw
        dt = Z * dh - (k - 1) * v * du
        da = 2 * ((H - 1) * dh + (k - 1) * (u - 1) * du)
        dg = 2 * (ell - 1 + w) * de
        dd = dh + (k - 1) * du
        J[0].append(2 * dh - ds * Z - s * dh / H - dl)
        J[1].append(2 * du + v * ds + s * dv - dl)
        J[2].append(2 * de + 2 * dw - dl)
        J[3].append(da - 2 * dt - dl * displacement - price * dd
                    - k * (dg - dl * (ell - 1) - price * de))
        J[4].append(-de * (sq - s * cost) + (1 - ell) * (da - ds * cost - s * dt)
                    + dd * gain + displacement * dg)
    return F, J


def approximate_inverse(A):
    work = [list(row) + [float(i == j) for j in range(N)] for i, row in enumerate(A)]
    for i in range(N):
        m = max(range(i, N), key=lambda j: abs(work[j][i]))
        work[i], work[m] = work[m], work[i]
        p = work[i][i]
        work[i] = [t / p for t in work[i]]
        for j in range(N):
            if i != j:
                v = work[j][i]
                work[j] = [a - v * b for a, b in zip(work[j], work[i])]
    return [row[N:] for row in work]


def mul(A, v):
    return [sum(a * b for a, b in zip(row, v)) for row in A]


def seed(k):
    H = 1.25 * k + 15
    s = 2 + (H - 1.2) / log(H)
    price = H - 2 * log(H) - .8
    x = [H, s, price, (price + 2) / s, (price + 2) / 2]
    for _ in range(16):
        F, J = residual(k, x, False)
        B = approximate_inverse(J)
        x = [a - b for a, b in zip(x, mul(B, F))]
    c = [proposal(t) for t in x]
    A = [[proposal(t) for t in row] for row in B]
    for _ in range(3):
        F, _ = residual(k, c, True)
        c = [(a - b).point() for a, b in zip(c, mul(A, F))]
    return c, A
# The two contraction balls have radii 2**-20 and 2**-116.
# The same center and preconditioner work for both.
OUTER = ONE >> 20
INNER = ONE >> 116


def proofbox(k):
    c, B = seed(k)
    F, _ = residual(k, c, True)
    _, J = residual(k, [z.thick(OUTER) for z in c], True)
    shift = max(t.mag() for t in mul(B, F))
    rows = []
    for i in range(N):
        row = []
        for j in range(N):
            row.append(int(i == j) - sum(B[i][m] * J[m][j] for m in range(N)))
        rows.append(sum(t.mag() for t in row))
    check(max(rows) * 1000 < ONE, ("Jacobian", k))
    check(2 * shift < INNER, ("center shift", k))
    return c, [z.thick(INNER) for z in c]


def symmetric(n):
    if n == 2:
        return exact(2)
    k = n - 1
    return (k - exact(1) / k) / ln(k)


def coefficients(k, box):
    H, s, price, v, w = box
    Z = ln(H)
    X = s - 2
    ell = decay(w)
    u = decay(v)
    high = H * Z - H + 1
    low = 1 - u * (1 + v)
    small = 1 - ell * (1 + w)
    D = high + (k - 1) * low
    a = 1 / D
    p = (1 - ell) / (H + (k - 1) * u - k * ell)
    M = k * p
    rho = 1 - M
    S = 1 - k * a * small
    displacement = k * a * (1 - ell)
    check(H.lo > 12 * ONE and X.lo > 4 * ONE and price.lo > 3 * ONE, ("roots", k))
    check(v.lo > 0 and w.lo > 0 and M.lo > 0 and rho.lo > 0 and S.lo > 0, ("law", k))
    E = 2 + M * X
    gamma = 2 * rho * (S * S / 3 - displacement * S
                       + X * rho * displacement * displacement / (4 * M))
    G = ((rho - M / X) * S * S - rho * S * k * a * w * w * ell / (1 - ell)) / 9
    A = 1 / (2 - s / H)
    g = u / (s - 2 * u)
    j = ell / (2 - 2 * ell)
    D1 = A * Z * Z - (k - 1) * g * v * v
    D2 = A - (k - 1) * g - rho * j / p
    L = A * Z - g * v
    # In the mean block use the other off-diagonal entry (the mass equation).
    radial = L + k * g * v - (H - u + k * (u - ell)) / X
    diff = L - (high - low) / (H + u - s)
    blocks = [D1, D2, D1 * D2 - radial * radial, D1 * D2 - diff * diff]
    check(min(t.lo for t in [gamma, G] + blocks) > 0, ("strictness", k))
    return E, gamma, G, blocks


def lower(v, n):
    return v.lo * (10**n) // ONE


def upper(v, n):
    return -((-v.hi * (10**n)) // ONE)


def ints(file, count):
    lines = file.read_text().splitlines()
    out = {}
    for line in lines:
        fields = line.split()
        if fields and fields[0].isdigit():
            index = int(fields[0])
            check(index not in out, "duplicate row")
            out[index] = list(map(int, fields[1:1+count]))
    return out


# The extra comparison, if requested, reads native binary64 endpoint boxes
# in the five coordinates above. Neither these data nor the archived logs
# are used to construct the independent root.
def native(path):
    out = {}
    for line in Path(path).read_text().splitlines():
        terms = line.split()
        k = int(terms[0])
        check(k not in out and len(terms) == 1 + 2*N, "hull format")
        out[k] = [float.fromhex(t).as_integer_ratio() for t in terms[1:]]
    check(sorted(out) == list(range(1, 424)), "native coverage")
    return out


def inside(hull, c):
    for j in range(N):
        a, b = hull[2*j]
        d, e = hull[2*j+1]
        check(a*e <= b*d, "native interval")
        check((c[j].lo - OUTER)*b <= a*ONE and d*ONE <= (c[j].hi + OUTER)*e,
              ("native containment", j))


def main():
    directory = Path(__file__).resolve().parent.parent
    slopes = ints(directory / "uniform-small" / "all.log", 2)
    curv = ints(directory / "uniform-finite" / "curvature.log", 5)
    mats = ints(directory / "uniform-finite" / "blocks.log", 4)
    check(sorted(slopes) == list(range(1, 424)), "slopes")
    check(sorted(curv) == sorted(mats) == list(range(3, 425)), "finite coverage")
    hulls = [native(path) for path in sys.argv[1:]]
    for k in range(1, 424):
        c, box = proofbox(k)
        for data in hulls:
            inside(data[k], c)
        E, gamma, G, blocks = coefficients(k, box)
        e = [lower(E, 9), upper(E, 9)]
        check(slopes[k][0] <= e[0] <= e[1] <= slopes[k][1], ("table", k, e))
        if k <= 422:
            ec = curv[k+2]
            check(ec[0] <= e[0] <= e[1] <= ec[1], ("curvature slope", k))
            check(ec[2] <= lower(gamma, 9) <= upper(gamma, 9) <= ec[3], ("decay", k))
            check(ec[4] <= lower(G, 9), ("imbalance", k))
            check(all(a <= lower(t, 6) for a, t in zip(mats[k+2], blocks)), ("blocks", k))
        gap = E - symmetric(k+1)
        extra = E - symmetric(k+2)
        check(lower(gap, 10) > 1175000 if k <= 422 else
              lower(-gap, 10) > 391800 and upper(-gap, 10) < 391900, ("main gap", k))
        check(lower(extra, 10) > 7198790 if k <= 71 else lower(-extra, 10) > 7304820,
              ("other ordering", k))
        if k in [1, 2, 3, 71, 72, 422, 423]:
            for t in (E, gamma, gap, extra):
                check(lower(t, 20) == t.hi * (10**20) // ONE, ("printed floor", k))
            print(f"k={k}, floor(10^20 * E)={lower(E, 20)}, "
                  f"floor(10^20 * Gamma)={lower(gamma, 20)}, "
                  f"floor(10^20 * (E-B_(k+1)))={lower(gap, 20)}, "
                  f"floor(10^20 * (E-B_(k+2)))={lower(extra, 20)}")
    print("PASS 423 independently certified five-variable witnesses")
    print("PASS 422 curvature/imbalance and block logs, both order changes")
    if hulls:
        print(f"PASS enclosed {len(hulls)} sets of 423 native root boxes in uniqueness neighborhoods")


if __name__ == "__main__":
    main()
