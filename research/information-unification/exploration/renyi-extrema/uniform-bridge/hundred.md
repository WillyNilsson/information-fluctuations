# Centered exclusion from 100 through 129

**Claim.** For \(100\le k=d-2\le129\), a reduced saturated optimizer in \(k+1\) columns has no supported all-low row. We use [the bridge](bridge.md) and its [first extension](small.md), keeping their notation. The two main changes are a chord depending on the supporting line and a second pass in which the moment loss pays for an affine increase in the per-row ceiling. After the extra highs have been removed, the two omitted rows must have negative combined shifted weight.

## Prices and the pair comparison

For this range the [finite mass bounds](../uniform-mass/bounds.md) give
\[
 E\le.30,\qquad
 p_0\le \begin{cases}
 (.29+\sigma)/(4.4-.19\sigma)&\sigma>0,\\
 (.29-.10w)/(4.4+w)&\sigma=-w\le0 .
 \end{cases}
\]
The Jensen upper bound for \(\bar s\) is \(130^2/\varphi(131)<33.5\). For \(\sigma\le0\), use \(J\le(1+w)p_0/(p_0+.87\lambda/(34+\lambda))\). The discriminant test now gives \(J<1.50\) from price .718 and \(J<1\) from price 1.5. For \(\sigma\ge0\), \(J\le1\) as before. Thus \(s\ge6\) gives \(\lambda>.7\). Testing \(J(8,1.5)>1.50,\ J(8,6)>1\) excludes \(s_a\ge8\) at \(\lambda_a\le6\). Otherwise \(H_a>14.5\) and \(J\ge H_a(\log H_a-3)/(\log H_a+1)+2+u_a>1\), again impossible. Hence \(x_a<6\). For \(s\ge17\) the tests with ratios 2.65 and 2.95 give \(\lambda>32\). At \(s\ge24\) use \(H>3.45s,\ \lambda>57.8\), giving \(x^2/(c\Delta)<.72\) since \(c>.19\).

Keep the centered inequality (2) with the following choices, tested by [hundred-pair.cpp](hundred-pair.cpp).

* Use \(.30\,\mathbf1_{x\le22}\) for the addition in \(F\). Take \(\eta=.005\), with .0051 for the central Taylor polynomial, and \(\kappa=.006\) for the crossing of \(x\le15\) with \(.75\le t\le1.5\) or its reverse.
* Multiply the unscaled \(z\) by .880 below \(k=115\) and .845 otherwise. Use the same \(g\) knots as before, with coefficient .165 except .184 at 2.5 and .202 at the three intermediate knots from 3.75 through 8.75. Its value from 16 onward is .165.
* We also use \(g(r)\le.21f(r)\) on the full domain. After changing variables to \(w=1/r\), test the nonnegativity of \(.21(1-w)^2-g(1/w)\) on each interval of affinity, including the end at zero. Below the first knot \(g=0\). [hundred.py](hundred.py) checks these quadratics exactly.

In the secant estimate of Section 4, the small-price error is bounded by \(.30(1-\bar D)+(2/9)\bar D\), since \(x_a<6\). At \(s\ge24\) the aggregate error is bounded by \(.0005+.72(-\delta)_+\), using
\(.72(2/3)(8/6)e^{-57.8/8}<.0005\). Consequently
\[
 U_*+e_0+Nc+G(bq+e_0-\delta)
 \ \le\ \delta+.0005+.72(-\delta)_+ . \tag{H}
\]

## Two ceilings for extra highs

Write \(Z=bG\). Use (S) of the first extension with the two following ceilings. The first is \(C_p\) without restriction on \(Z\). The second is \(C+.016Z\) when \(0\le Z\le.54\). In the table \(b_0,\beta,X_0\) are strict lower bounds on \(b,b/X,X\) as before.
\[
 \begin{array}{c|rrrrr}
 k&b_0&\beta&X_0&C_p&C\\ \hline
 100\text{–}104&19.8&.693&28.6&.197&.189\\
 105\text{–}109&20.6&.700&29.5&.195&.187\\
 110\text{–}114&21.5&.706&30.4&.194&.186\\
 115\text{–}119&22.3&.712&31.3&.192&.185\\
 120\text{–}129&23.1&.718&32.2&.190&.183
 \end{array}
\]

The [checker](hundred-extra.cpp) uses the entire proof of (S), except that each supporting line has its own radius. For a slope \(j>0\) let \(L\) be a positive lower bound on \(\inf_{r>0}\{1/r+jg(r)\}\), obtained at reciprocal knots and infinity. It is at most \(16/17\). Set \(R=X/L\) for this line. Then
\[
 \min(X/R,1/r)\ge L-jg(r),\qquad
 d_0=\sum_{\rm high}p_i\min(1,x_i/R)\ge \beta L-\beta j Z/b_0.
\]
Use \(X_0/L\) as lower bound for \(R\), or the weaker \(17X_0/16\) in the two basic denominator estimates. Since the inequalities being certified involve only the original law, a different \(R\) can be used for each line. The proof of (S) applies with the same \(p_0\) grid. In the first pass it suffices to cover \(0\le Z\le5\). Indeed \(b<25\) by the root enclosures, and \(g\le.165\) by its knot values and affine interpolation. In the refined pass use the left endpoint of each subinterval of \(Z\) for the increasing ceiling.

## Negative weight after the second pass

Put \(A_{\rm loss}=U_*+e_0+.28(-\delta)_+\). From (H), the shared charge argument and \(c>C_p\) we get
\[
 A_{\rm loss}+N(c-C_p)\le .0005+.16I .
\]
Start at \(U=.05\), using \(I\le1/4\). Iterate sixteen times exactly as in the first extension, with \(m=4,\ V_0=b-6\), \(\sigma_c\) equal to one fourth of the scaling factor and the new update \(U\gets.0005+.16I_0\). At each update \(U\) bounds both the left side and the actual right side at the current law. In particular
\[
 U\ge D_1\ge \frac{\eta(b-6)}{.21b}\,Z>.016 Z
\]
when \(Z>0\), with the corresponding weak inequality at zero. The rational checks give \(U<.016(.54)\) and \(c-C>U\).

Thus the refined pass is applicable. If \(N\ge1\), use the better ceiling \(\min(C_p,C+.016Z)\) in (H). Since this ceiling is strictly below \(c\), the left side including the extra-high cost is at least
\[
 D_1+c-\min(C_p,C+.016Z)\ge c-C>U,
\]
a contradiction. Hence \(N=0\).

Now \(\delta\le.16 I\) by the strict charge estimate, so \(v\ge b-U\). Continue updating sixteen times, using the improved lower bound on \(v\) after each step. This gives \(q>4I\). By the equal-cost comparison \(z_0=1-U(\lambda_a,\sigma)\le r_a\). Indeed all other entries on row \(a\) have lower cost than on row zero, so \(\varphi(H_a)\ge\varphi(1-z_0)\), and a negative displacement costs more than an equal positive displacement. By balance,
\[
 p_ar_a\le p_0z_0+\lambda_a I,\qquad
 q\le 2p_0+I
\]
since \(\lambda_a\le x_a<r_a\). Therefore \(p_0>1.5I\). The [strict charge inequality](../uniform-low/strict-charge.md) gives \(\delta\le F_0(1.5I-p_0)<0\). Returning to (H) now gives \(A_{\rm loss}\le.0005\), without an inverse-moment term.

As in the first extension, \(\min(\eta V_0/12,c\kappa(1-\kappa/4))>.0005\) excludes every remaining \(x_i\le15\). With \(m=15\) the moment estimates give \(q>4.3I,\ \gamma_i>.11\). At \(s\ge17\) the same ratio tests with \(X>28.6\) give \(x/\varphi(H)\le.080+.100(1-x/X)_+\) and \(x/\varphi(H)\le.108\). The scale sum is below .46. The deletion argument at prices above 32 in the first extension applies unchanged and finishes the proof.

## Replay

~~~sh
shasum -a 256 -c SHA256SUMS
./replay-hundred.sh > /tmp/bridge-hundred.log
# Optional alternate arithmetic
./replay-hundred.sh --mpfr > /tmp/bridge-hundred-mpfr.log
~~~

The [default replay](hundred-replay.log) covered all 30 integers, 116,186 finite noncentral rectangles, 1,500 one-sided tail intervals and 98,902 extra-high leaves across both passes. The minimum checked difference between the second intercept allowance and the first budget exceeds .000066. All decisions use enclosing endpoints. The log conventions and dependencies match those in the first extension.
