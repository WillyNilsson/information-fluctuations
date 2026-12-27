# Independent audit of the order-two slopes for 6, 7 and 8 symbols

**Finding.** I found no error that changes the three conclusions in [the root proof](cutoff-roots/roots.tex), [the saturated-profile proof](cutoff-bands/README.md) or the separate [single-outlier estimate](cutoff/outlier.tex). The two new C++ certificates and both rational Python checks passed locally. The two component SHA-256 manifests matched.

The result concerns the limiting coefficient at a Shannon-optimal prior. The proof uses the earlier channel reduction and previously established small-alphabet estimates. I checked how those results enter, including the normalizations and hypotheses, and did not rerun every earlier certificate or the Lean suite. This is a mathematical and code review by an AI agent.

## Independent lower bounds

The following ratios already suffice for all three claimed lower endpoints. Every entry in the three ratio columns is an exact decimal. The last column is a lower bound rounded down.

| \(d\) | \(H\) | \(B\) | \(L\) | Lower bound on \(K_1(d)\) |
|---|---:|---:|---:|---:|
| 6 | 19.03591531 | .15578565 | .00057572 | 3.20079741653784 |
| 7 | 20.67032133 | .14339105 | .00028494 | 3.47277911473625 |
| 8 | 22.29791743 | .13251751 | .00014021 | 3.73732834095493 |

Set \(k=d-2\), \(\phi(x)=x\log x-x+1\), \(h(x)=(x-1)^2-2\phi(x)\),
\(C_*=\phi(H)+(k-1)\phi(B)\) and \(p=(1-L)/(H+(k-1)B-kL)\).
Use scale \(1/C_*\) on every column. Each permutation of \((H,B,\ldots,B)\) receives mass \(p\). The all-\(L\) row receives the rest. The means equal one. Each high row has cost one and the last row has strictly positive slack. Splitting its mass equally at the two opposite square roots of that slack gives a feasible profile on \(d\) rows. Its coefficient is
\[
 2+\frac{k}{C_*}\left[p\{h(H)+(k-1)h(B)\}+(1-kp)h(L)\right].
\]
The following independent standard-library check uses 24 positive terms of the logarithm series and a geometric tail. It bounds the positive numerator from below and the denominator from above. It requires no solution of stationarity equations.

~~~python
from fractions import Fraction as R


def log_unit(r):
    assert 1 <= r <= 2
    z = (r - 1) / (r + 1)
    lo = 2 * sum(z**i / i for i in range(1, 48, 2))
    return lo, lo + 2*z**49 / (49*(1-z*z))


def log_bounds(x):
    m = 0
    while x < 1:
        x *= 2
        m -= 1
    while x >= 2:
        x /= 2
        m += 1
    a, b = log_unit(x)
    c, d = log_unit(R(2))
    return a + min(c*m, d*m), b + max(c*m, d*m)


def ph(x, side):
    return x*log_bounds(x)[side] - x + 1


def hlow(x):
    return (x-1)**2 - 2*ph(x, 1)


for k, row in enumerate([
    ('19.03591531', '.15578565', '.00057572', '3.20079741653784'),
    ('20.67032133', '.14339105', '.00028494', '3.47277911473625'),
    ('22.29791743', '.13251751', '.00014021', '3.73732834095493')], 4):
    H, B, L, T = map(R, row)
    Cmin = ph(H, 0) + (k-1)*ph(B, 0)
    Cmax = ph(H, 1) + (k-1)*ph(B, 1)
    p = (1-L)/(H+(k-1)*B-k*L)
    assert 0 < k*p < 1 and 0 < L < B < 1 < H and 0 < k*ph(L, 1) < Cmin
    num = k*(p*(hlow(H)+(k-1)*hlow(B))+(1-k*p)*hlow(L))
    assert num > 0 and 2 + num/Cmax >= T
    print(k+2, "PASS")
~~~

As a separate numerical check, I applied Newton's method directly to the gradient of the displayed three-variable objective with Python Decimal at 85 digits, using centered finite differences of step \(10^{-20}\). The starting triples were \((19,.16,.0006)\), \((21,.14,.0003)\), \((22,.13,.00015)\). Seven iterations recovered \(H,B,L,p,a,\epsilon,V\) strictly inside all 21 recorded intervals, with \(a=1/C_*\), \(\epsilon=H-2\log H-h'(L)\) and \(V\) the gain above two. This tests the final equations independently. Global optimality relies on the arguments below.

## Unrestricted relaxed optimum

- **Reduction and induction.** At order two the objective in [Theorem 1](optimum/optimum.tex) reduces exactly to two plus the expected gain, by the row budget. [Theorem 4](generalization/orders.tex) gives attainment, supporting prices and the shape conditions. The first inductive inputs are \(R(1)<.32283\) and \(R(3)<.91992\), the latter from [the five-symbol result](higher/higher.tex). The checks for \(k=5,6\) use the preceding completed relaxed upper bound. The direct saturated proof needs only explicit feasible lower witnesses, so there is no cycle.
- **Slack and differentiability.** The tangent envelope for \(v_i\) only needs the largest high in that column. The separate chord estimate treats the possible second high in one column. The resulting total-high probability bounds are all below one, including the tightest bound \(0.994692\) at \(k=6\). A low row must therefore be present. Since the weights are extreme, the \(k+1\) columns of the normalization and means matrix associated with the positive masses are independent. This justifies local variation of the scales with positive probabilities. It would be insufficient to invoke the support count alone.
- **The shared functions.** Replacing the high \(H\) by its auxiliary low root \(u\) gives \(P'=p_i(H-u)\) and \(Q'=a_i(\phi(H)-\phi(u))\) at the corresponding parameters. These yield both residuals in Section 5. The two-point mixture uses weights \(p_i m_i/V\), which sum to one. The quotient for \(\Lambda\) is bounded by the extreme component quotients because every denominator is positive.
- **Enclosures and symmetry.** In [roots.cpp](cutoff-roots/roots.cpp), the corner rule for updating the two opposing terms in \(\epsilon\) uses \(\Lambda'\le1/2<1-1/\log 12\). The intervals for other columns include the same slice as the test column. The derivative test holds with \(P,Q\) fixed along the entire joining segment. Thus the four directional signs distinguish any two candidate column parameters before the code imposes symmetry.
- **Isolation.** The interval Jacobian uses \(dD=(B-L)d\lambda-m\log B\,dB\). The inverse formula encloses the average Jacobian along a segment. Failure to exclude zero from the determinant only skips a contraction. The final hull has regular interval Jacobian. Root existence here follows from attainment plus the necessary reductions. A surviving numerical box alone would give no existence proof.

## Saturated profiles

I checked [bands.cpp](cutoff-bands/bands.cpp) against Section 4 of [higher.tex](higher/higher.tex), including signed tangent rounding, high-root directions, low-endpoint floors, negative tilts, and the analytic ray at \(v\ge50\). The finite marker for the ray only affects the tree. Each search node accepts a direct bound after a full pass with unchanged price levels and a successful all-low test. For a row with multiple highs, allocating their entire cost to each high in turn and using convexity works because the other high coordinates can be replaced at zero cost and gain. Each corresponding low allowance includes zero. Prices stay fixed when averaging over rows.

The sorted-tree recursion visits every left-prefix length in a repeated band, and the children share the splitting endpoint. The transfer branch bounds the remaining scales upward. I checked the new slack estimate and the revised constants against [the original transfer proof](higher/transfer.tex). The exact one-high residuals over the 403 intervals have lower bounds \(0.000850772,\ 0.000925237,\ 0.002412125\). The all-low residuals pass the common \(3/16000\) threshold. The exclusion of each finite saturated candidate is strict. The transfer loss can tend to zero when the omitted scale grows.

| \(d\) | Minimum derivative margin, rounded down | Surviving root boxes | Direct leaves | Transfer leaves |
|---|---:|---:|---:|---:|
| 6 | .03928197 | 1 | 1,536 | 206 |
| 7 | .03279943 | 1 | 10,618 | 1,862 |
| 8 | .01894673 | 1 | 115,498 | 17,366 |

## Separate outlier estimate

The slack estimate in [outlier.tex](cutoff/outlier.tex) uses the decreasing function \(\log T/\phi(T)\). The smallest allowed \(T\) occurs at the largest allowed scale and is less than 550. For smaller scales, \(T\) itself can exceed 550, while \(s\log T\) still satisfies the bound. The all-low residuals exceed .0124289 and .0532466. In the retained-high case the unspent chord term has coefficient above .4998, which dominates \(W\le2/9\). The last comparison leaves at least \(229729/155925000>.0014733\) in \(S(R_s-T)\). This supports the stated loss of \(.001/S\) with up to 424 retained scales within the stated cap. It leaves the other unequal configurations open.

## Local replay

I ran these checks from the directory containing this file, using Apple clang 17, MPFR 4.2.2 and GMP 6.3.0.

~~~sh
(cd cutoff-roots && shasum -a 256 -c SHA256SUMS)
(cd cutoff-bands && shasum -a 256 -c SHA256SUMS)
sh cutoff-roots/replay.sh
sh cutoff-bands/replay.sh
python3 -B cutoff/outlier.py
~~~
