"""Exact scalar bounds for lower.md. Run with Python 3, no dependencies."""

from fractions import Fraction as R
from math import comb, factorial

checks = 0


def check(ok, claim):
    global checks
    checks += 1
    if not ok:
        raise ArithmeticError(claim)


def exp_pos(x):
    """Bounds by the first 49 terms and a geometric tail."""
    if not 0 <= x <= 6:
        raise ValueError(x)
    term = total_first = R(1)
    for k in range(1, 49):
        term = term * x / k
        total_first += term
    tail = term * x / 49 / (1 - x / 50)
    return total_first, total_first + tail


def exp_low(x):
    return exp_pos(x)[0] if x >= 0 else 1 / exp_pos(-x)[1]


def exp_high(x):
    return exp_pos(x)[1] if x >= 0 else 1 / exp_pos(-x)[0]


def check_positive_on_interval(p, end):
    """Apply (1+v)^n p(end v/(1+v)) and check every coefficient."""
    n = len(p) - 1
    for j in range(n + 1):
        coeff = sum(p[i] * end**i * comb(n - i, j - i) for i in range(j + 1))
        check(coeff > 0, ("polynomial coefficient", j, coeff))


def run():
    T = R(33)
    t = T - 1
    m = R(".265")
    upper = R(".46")
    L = R("3.49")
    # Log bounds, prior and the basic order assumptions.
    check(exp_high(L) < 33 < exp_low(R("3.50")), "log 33")
    check(exp_high(R("4.17")) < 65, "log 65")
    check(exp_high(R(".776")) * upper < 1, "-log .46")
    check(exp_low(R(".694")) > 2, "log 2")
    check(exp_low(R(".917")) > R("2.5"), "log 2.5")
    check(exp_high(R(1)) * (1-m) < 2, "prior")
    check(exp_high(-R(".08")) < 1-m*m, "Jm derivative")
    check(2**32 > 1+R(".694")*T*t, "erasure threshold")
    check(R(1)/t + R(1)/T < R(".69") and exp_high(R(".69")) < 2,
          "monotonicity beyond threshold")

    # Section 3, elementary contacts.
    tz = upper/T
    check(T/t < R("1.032") and t/(2*T) > R(".484"), "T/t and t/(2T)")
    check(1-tz/(2*(1-tz)) > R(".986"), "lower eta on .46 cutoff")
    check(1+tz/(2*(1-tz)) < R("1.008"), "derivative of b")
    check(1/(1-tz) < R("1.015"), "contact endpoint power")

    def U(w):
        return R(1, 2)-w/3+w*w/8-w**3/30

    check(upper/4 < R(1, 3), "U decreasing")
    for w in (R(0), upper):
        f_hi = 1-R(".484")*w+upper*w/6
        b_lo = L+R(".776")+1-w/upper+R(".986")
        check(R("1.032")*f_hi < R(".166")*b_lo, "a/t upper comparison")
    check(upper*U(upper) > R(".166")*R("1.008"), "derivative at .46")
    check(U(upper) > R(".34")*R("1.008"), "a/t lower comparison")
    U_coeffs = [R(1, 2), -R(1, 3), R(1, 8), -R(1, 30)]
    N_coeffs = [R(1), -R(".484"), R(1, 6), R(0)]
    check_positive_on_interval([R("2.23")*c - R("1.008")*d
                                for c, d in zip(U_coeffs, N_coeffs)], upper)
    check(1-exp_high(-R(".4"))-(R(".4")/T)**33 > R(".3296"), "trial at .4/T")
    check(T*R(".3296")/(R(".4")*(R("3.50")+R("1.917"))) > 5, "a > 5")
    check(1-tz**32 > R(".999"), "1-z^t lower")
    check(2*(1-R(".999")/(R(".166")*64)) < R(".56")*(L+R(".776")-1),
          "B/a ratio below order 65")
    check(2 < R(".56")*(R("4.17")+R(".776")-1), "B/a ratio from order 65")

    # Section 2, terminal comparison.
    check(R("2.23")/t < R(".07"), "h* upper")
    check(R(".69")*R(".34") > R(".234"), "signed mean term")
    check(R(".5")-(R(".5075")-R(".234"))*upper > R(".155")*R("2.23"),
          "available allowance")

    # Section 4, cancellation at the double zero.
    def curvature(w):
        # y(1-wy) exp(-wy) integrated from 0 to 1 after truncation.
        return sum((-w)**n*(n+1)/(factorial(n)*(n+2)) for n in range(8))

    check(curvature(upper) > R(".261"), "curvature at .46")
    check(curvature(R(1)) > R(".1036"), "curvature at 1")
    check(R(".166")/(2*T*(1-1/T)**2) < R(".0027"), "eta debit")
    check(2*32*31*R(2)**(-30) < R(".001"), "R1 concavity")
    check(R(1, 32)+R(1, 31) < R(".69"), "monotone R1 curvature debit")
    check(R(".56")/2+(2+R(".56"))/T*R(2)**(-31) < R(".281"), "R2 slope")
    check(L+1-R(1, 64) > R("4.46"), "b for w at most 1")
    check(L+R(".776")+R(".986") > R("5.25"), "b for w at most .46")
    check(R(".166")/4 < R(".155"), "nonpositive D above contact")
    check(R(".281")**2/(4*R("4.46")*R(".05")) < R(".155"), "positive D")
    check(R("1.56")**2*R(".166")/(4*R(".7")) < R(".155"), "negative D far")
    check(R(".7")*R(".166") < R(".341")**2, "first square root")
    check(2*upper/(R(".25")*R("5.25")) < R(".838")**2, "second square root")
    check((R("1.56")*R(".341")+R(".281")*R(".838"))**2/4 < R(".155"),
          "negative D near")

    # Section 5, two large-w comparisons.
    for w, Fhi, logw, dh, q0 in (
        (R(1), R(".638"), R(0), R(".016"), R(".94")),
        (R(2), R(".874"), R(".694"), R(".033"), R(".77")),
    ):
        check(1-exp_low(-w-w*w/(2*(T-w))) < Fhi, ("F at w", w))
        check(w/(2*(T-w)) < dh, ("eta at w", w))
        check(R(".4")*Fhi/(w*R(".3296"))*(L+R("1.917"))/(L-logw+1-dh) < q0,
              ("q0 at w", w))
    check(R(".166")*R(".77")**2/(4*(1-R(".77"))) < R(".155"), "w >= 2")
    check(R(".166")*(R(".94")-1+2/(L-R(".694")+1))**2/(4*(1-R(".94"))) < R(".155"),
          "w in [1, 2]")
    print(f"PASS {checks} exact scalar checks for all real t >= 32")
    print("contact: w_* < .46, .34 w_* < a/t < .166, a > 5, 1 < B/a < 1.56, t h_* < 2.23")
    print("squared bound: D^2 <= 4(.155t) H Q")


if __name__ == "__main__":
    run()
