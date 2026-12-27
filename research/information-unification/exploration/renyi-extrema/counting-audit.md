# Independent review of the counting argument at 425 symbols

**Finding.** I found no blocking mathematical or implementation error in the 425-symbol argument in [counting.tex](unequal/counting.tex). In particular the repeated-column count, the two distinct averages over row pairs, the finite grids and their infinite tails fit together. A direct extension of the saturated pair inequality to arbitrary alphabet size fails. An exact example appears at the end of this review.

The proof excludes the smaller count of rare outputs at an unrestricted optimum. It proves equality with the permutation witness under the stated conditions on a global maximizer. The unrestricted value at 425 remains open. The bound \(2+R(423)<69.94731\) requires a maximizing law of the relaxation with a slack row. The unconditional comparison is \(2+R(423)<K_1(425)\).

## Checks of the mathematical reductions

1. **Counting.** Replacing each high by its auxiliary low increases the priced scalar objective after subtracting the cost multiplier by \((H-u)(H+u-s)\). The mean before the replacement is zero in each column by balance and scale stationarity. Summing the increments in a column and dividing by \(P(\lambda)>0\) contributes one, even when two distinct rows are high in that column. The argument uses the earlier compatible-price and support results. I checked the way the proof uses them and did not independently reconstruct every earlier theorem.
2. **All rows high.** For \(T_i=c\Delta_i/P_i\) the count gives \(\mathbb E T=B\). The error in the square inequality is \((T_i-f_i)^2/T_i\). Independence of the two row samples turns the beta term after symmetrization into \(\mathbb E[\beta(s)(s-B)]\,(\bar s-B)\). Its first factor is at most \(.00095B<d_*\). Equality in the bound therefore requires the central pair. There the score has a unique maximizing price and the cost and balance equations fix the scales and masses.
3. **One slack row.** The reweighted law \(\pi_i=p_i(s_i-2)/v\) has unit mass on high rows. The substitution of \(b\) for \(v\ge b\) in the formula for \(P\) gives an upper bound because \(W\) decreases in its second argument. After averaging, \(\mathbb E_\pi[(B-t)/(t-2)]=b\sum_{\rm high}p_i/v-1\le0\). The strict slack-pair inequality gives the needed contradiction. The price floor for \(s\ge50\) follows from \(H>2s\) and \(H\ge 2+u+s(\log H-1)\), which imply \(H>3.6s\). The separate [small-high proof](unequal/small.md) provides the lower cutoff for every other high.
4. **Scale conditions.** I checked both uses of the scale bounds, including the derivative of the upper-scale envelope, the bound on negative shifted multipliers in the repeated column, the monotonicity of its high term, and the two cost derivative bounds. In the lower-scale argument one must use the nonpositive sign of \((r-1)^2-G\phi(r)\) on lows before replacing \(a_j\) by its floor. The proof does this. The rational checks in [scale.py](unequal/scale.py) passed, including 2,698 intervals for the lower-scale bound.

## Corner and interpolation checks

- **Directed arithmetic.** The low-root map contracts by at most \(1/3\), so multiplying its interval residual bound by \(3/2\) encloses the root even when the native exponential underflows. The multiplication by two in the native expression involving its proposal is exact for a binary64 value in \([0,1]\). The native subtraction \(y=t-2\) in the slack certificate was exact at every visited corner, also checked with directed subtraction. The binary64 constants for .01 and .20 round upward. The first enlarges the central box and the second conservatively increases the nonnegative correction. The tail start represented by 1.09 is strictly below the proven lower bound 1.1.
- **Interpolation.** For a nonnegative factor \(C\) and affine \(a(s)\), the function \(J=C a^2/\Delta\) satisfies \(J''+J\Delta_{ss}/\Delta=2C(a'-a\Delta_s/\Delta)^2/\Delta\ge0\). Thus the error estimate applies pointwise at a fixed price. The factor \(1/(1-\epsilon)\) is needed when passing from corner bounds to the interval supremum and appears in both grid checks. I independently checked \(\log(z_0s_0)>2z_0-2/s_0\) at the four lower endpoints. The smallest excess exceeds .0204. The grids split at the required knots. At each beta discontinuity the adjacent closed rectangles cover the appropriate one-sided coefficients. The slack grid includes both corrections for interpolating \(xg(s)(B-t)\) and its transpose.
- **Saturated corners.** In [pair.cpp](unequal/pair.cpp) the score is \((1-U(\lambda,t))A-W(\lambda,t)\). The increasing ratio \(W/(\lambda W_\lambda)\) and decreasing ratio \(A/\lambda\) ensure uniqueness, so the two directed bracket signs suffice. At the root, \(W/\Delta=(1-U(\lambda,t))/(H-u)\). The code uses an enclosure of this expression over the entire bracket.
- **Central square.** The score derivatives certify the peak stays in the stated price interval. I differentiated \(c\Delta D-s^2 W\) separately, including the mixed entries \(\Delta_{s\lambda}=\log H/(2-s/H)-u(-\log u)/(s-2u)\) and \(W_{t\lambda}=-v(-\log v)/(t-2v)\). The implemented Hessian agrees. The last pivot, first Schur diagonal and Schur determinant exceeded \(6.12,\ 6.53,\ 46.56\), respectively. With \(p=s-B,\ q=t-B\), the difference between the requested right side and the two central quadratic bounds is \(.00035(p^2+q^2)-.00057pq\), at least \(.000065(p^2+q^2)\).
- **Slack corners.** In [slack.cpp](unequal/slack.cpp) the nonnegative correction to the surrogate is constant in the price for a fixed corner. Its derivative is zero. The second derivative \(b v/(t-2v)\) decreases, so the second divided difference for the lower residual increases. The discriminant check covers the entire right ray. I checked the ordering of the comparison points, the chord and tangent directions on the remaining left interval, and the fallback cutoff. The fallback uses \(K\le y\lambda\) on the true surrogate. The slight outward increase of its constant in the finite checks is safe.
- **Tails.** [tail.cpp](unequal/tail.cpp) uses the bound \(\Delta\ge H(H-s)\) and normalizes the saturated term by \(s\) and the slack term by \(xy\). For \(z\ge40\) the bound \(2/(z-1)\) decreases. For \(s\ge16384\) dropping \(2/s\) from the subtraction and replacing \(\log(sz)\) by \(\log(16384z)\) both enlarge the numerator. The finite tail estimate uses upper bounds for the increasing function \(g\). The possible loss from the beta term is below \(.056t\) when \(t\ge16384\), and \(.105\cdot16384>1700\).

## Replay

From the directory containing this file, the following produced an empty diff.

~~~sh
(cd unequal && sh replay.sh | diff -u checks.txt -)
~~~

| Check | Accepted intervals or rectangles | Cached ordered corners | Lower margin |
|---|---:|---:|---:|
| Small high | 548 | — | \(2\cdot10^{-6}\) |
| Saturated outside center | 5,673 | 11,322 | \(2.2\cdot10^{-10}\) |
| Slack at \(B_{424}\) | 2,424 | 4,238 | .0002769 |
| Tail at \(B_{424}\) | 3,217 | — | .0000048 |
| Slack at 69.94731 | 2,672 | 4,520 | .0000021 |
| Tail at 69.94731 | 3,217 | — | .0000039 |

I also ran temporary copies of the pair, slack and tail files under the undefined-behavior sanitizer, including both slack constants. The copies added checks on midpoint separation, slab boundaries, exact subtraction, the order of the divided-difference points and the reported Hessian margins. They used a directed lower endpoint for 1.09 in the tail. All passed with the same counts. These margins belong to the certificate inequalities. They do not measure an improvement in the channel slope. This AI review and the arithmetic checks are outside the Lean formalization.

## Obstruction to a direct uniform extension

Consider replacing 424 by a variable \(n\), keeping the same saturated comparison, with \(r=n-1,\ B=(r-1/r)/\log r,\ c=B/n\) and \(d_*\) defined at that center. Take \(n=3000,\ s=B,\ t=6,\ H=2600\) and \(\lambda=2(H-1)-B\log H\). The beta term vanishes. Since \(W(\lambda,6)\ge\lambda-5\) and \(\Delta\le H(H-B)+B\),
\[
 M(B,6)\ \ge\ \frac{Bn(\lambda-5)}{H(H-B)+B}>436.480683 .
\]
The right side of the proposed pair comparison is \(B+7.6+d_*(B-6)<434.662613\), even before adding \(M(6,B)\ge0\) to the left side.

The following exact check uses [the rational logarithm routine](all-d/crossover.py). Run it from the directory containing this file.

~~~python
import sys
sys.path.insert(0, "all-d")
from crossover import Q, lo, hi, pot

n, H = 3000, 2600
r = n-1
l = Q(1, r)
B, U = pot(n)
lam = 2*(H-1) - U*hi(H)
W = (1-l)*(r+l-U)
d = U*(1-l-l*lo(r))/W
assert 14 < B <= U < H and lam > 5 and W > 0
assert B*n*(lam-5)/(H*(H-B)+U) > Q("436.480683")
assert U + Q("7.6") + d*(U-6) < Q("434.662613")
~~~

This is an obstruction to the pair inequality with these parameters. It gives no feasible channel counterexample. A possible next step is to bound the smallest shifted multiplier at a true optimizer before attempting a uniform pair estimate. Altering the beta coefficient alone cannot repair the pair \((B,6)\).
