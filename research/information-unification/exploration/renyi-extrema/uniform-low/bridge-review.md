# Audit of the all-low comparison for 50 through 422

**Verdict.** I found no gap that changes the claimed exclusion in [bridge.md](../uniform-bridge/bridge.md) or its four extensions. The scope at \(k=50,\ldots,69\) is \(1\le s_0<2\). The bridge alone leaves \(s_0<1\) at those integers to the separate low-multiplier proof. For \(70\le k\le422\) the inputs and bridge cover every supported all-low multiplier. The independent computation below checks the changes of normalization and several sensitive constants.

This is an adversarial review within the project. I read the main proof, the four extensions, the signed inputs and the relevant C++ and rational tests. I checked the bridge file hashes against the supplied manifest, reran all five rational closure scripts and [the mass consequences](../uniform-mass/consequences.py), and ran [bridge-check.py](bridge-check.py). I used the recorded logs for the large interval grids. I did not repeat those C++ runs or reprove the profile theorem, the existence of compatible prices, or the relaxed optimum.

| Input | SHA-256 prefix |
|---|---|
| [Signed comparison](../uniform-sub/comparison.md), [verifier](../uniform-sub/sub.cpp) | 30da1402542a, 1ab596bb8d8d |
| [Finite mass bounds](../uniform-mass/bounds.md), [verifier](../uniform-mass/floors.cpp) | 63ef2c1334f9, 8b26c5cd746a |
| [220–422](../uniform-bridge/bridge.md) | 1ef7e86566a4 |
| [130–219](../uniform-bridge/small.md) | c2e1852d1547 |
| [100–129](../uniform-bridge/hundred.md) | 56d7a3e0a15c |
| [70–99](../uniform-bridge/seventy.md) | 283c50b67f4a |
| [50–69](../uniform-bridge/fifty.md) | 26b531b78572 |

## 1. Signed inputs

The signed count uses the downward witness slope \(K\), including the additive two, and \(K/(k+1)\). The centered count after removing the smallest-price high uses the exact relaxed gain \(b\) without the two, and \(b/k\). The distinction matters in both the tangent identity and the final square. I checked the six integers per PARAM line against the independent witness enclosures for all 373 integers. The lower slope fed to the 203 signed subcomparison rows agrees with the witness log.

On high pairs the antisymmetric part cancels even with the original high masses summing to less than one. The pressure denominator still averages over all rows. For the finite mass bounds write \(\sigma=s_0\) and \(w=(-\sigma)_+\). The resulting condition is
\[
 0\ge-\sigma+\eta p_0(K-\sigma)-(1-p_0)(C+.90w).
\]
In the upper range the subcomparison adds \(.33\sigma_+\) to \(C+.90w\) in this formula. Thus the positive-\(\sigma\) denominator is \(C+\eta K-\eta\sigma\) in the finite mass method and \(C+\eta K+(.33-\eta)\sigma\) in the subcomparison. The negative-\(\sigma\) numerator is \(C-.10w\) in both. The independent script minimizes the exact quadratic differences after cross multiplication, checking every required mass envelope and every \(p_0(2-\sigma)\) bound directly from the actual constants and \(K\). At the excluded endpoint \(w=10C\), two numerators can vanish together, so weak comparison is appropriate there.

* In [floors.cpp](../uniform-mass/floors.cpp), the floor row adds \(C+\eta(K-s)+\beta(s)(K-t)\) to \(2f-s-d_sJ_t\) before the free coefficient \(a=\alpha-\beta(s)\). This is the correct sign. Both tests at \(t=2\) are retained. The tiny-price mesh starts below the admissible partner range, using floor knots through 2 and high knots starting at 2. At larger prices the partner interpolation adds enough for the positive part of the second derivative of \(U\), including the transitions between mesh widths. In the origin case the cost-mate cut cannot exclude zero since \(\lambda\ge e-2\). The signed coefficient test pays the extra debit for \(t<0\). The native elimination proposes \(f\), and the subsequent directed intersection checks the coefficient inequalities. [fifty-mass.cpp](../uniform-bridge/fifty-mass.cpp) changes only the integer range and constants.
* In [sub.cpp](../uniform-sub/sub.cpp), the coefficient clipped from below gives a maximum when \(t<B\), a minimum when \(t>B\). Thus it is safe to choose a passing alternative entirely below \(B\), whereas both must pass on a crossing rectangle. The residual chords, positive loss envelopes and multiplier curvature allowance have the correct directions. The adjusted high carries its shift to the negative companion. The shift is then fixed in differentiating the negative-row residual. A supported nonpositive low row permits the same adjustment since every high column is then a singleton.
* The four negative-axis intercepts satisfy \(.94-.47^2 M/.165>C_t\) with \(C_t=.13,.31,.60,.67\) respectively, including the last range where \(M\le.2\). The derivative debit is below .10. In the small-price check the strengthened deficit bound results from the smaller root of \((4-n_0)y^2+2(n_0-2+l)y-2l\ge0\), including the linear case \(n_0=4\). The two large-multiplier debits of .71 and .53 follow from \(c>.165\) and the inherited logarithm bounds. Their sum leaves \(.14t-.04s-3000\ge.10t-3000>0\). I checked these estimates against the signed comparison and its axis argument.

## 2. Centered comparison and the additional high rows

The pressure difference is exactly
\[
 P-W_2+b\bar D=-e_0\bar D+E(D_\sigma-\bar D)
       +\sum_{j\notin M,\ j\ne0}\gamma_j(\bar D-D_{s_j}).
\]
Thus extra highs below the retention threshold contribute nonpositively. At larger prices the net term involving the removed highs and the low row is bounded above by \(\tfrac23\rho_{\rm cut}+(-\delta)_+\), where \(\rho_t=1-D_t\). In fact when \(\bar\rho>\rho_{\rm cut}\), summing all the removed terms before bounding gives \(E\rho_{\rm cut}+\delta(\rho_{\rm cut}-\bar\rho)\). Keeping the sign of \(\delta\) is essential. The resulting coefficients on \((-\delta)_+\) left in the budget are .28, .24 and .10 in the respective methods.

The following points were especially sensitive in the two lowest ranges.

1. For 50–69, \(U(\lambda,1)\le.21e^{-\lambda}\) follows by integrating the implicit derivative or comparing the fixed-point equation at zero price. The nontrivial low root there is below .21. The lower bound on \(H-\lambda\) requires both interval endpoints, since \(H\) is concave in price. This gives \(s\ge4.8\Rightarrow\lambda>2\). At 70–99, the tests starting at \(s=5.34\) separate the positive and origin cases. A price below .718 cannot occur in the latter.
2. The large-price error at 50–69 is bounded piecewise through \(x=17\). Beyond 17 the extra .007 is needed *through price 60*. In [fifty-pair.cpp](../uniform-bridge/fifty-pair.cpp) the finite corner test adds this amount on the closed interval \([2,60]\) using the separate chord comparison. The center proof first proves the uncharged estimate, with the lower face above 60. At price 60 its corrected residual has positive value and negative price derivative. The downward quadratic extrapolation stays positive to price 2, using **test60**. If the quadratic coefficient is negative, use the two positive endpoint values. If nonnegative, the positive first derivative in distance below 60 suffices. The memoization key includes the charge slab.
3. In the 70–99 proof, \(W_2+.401\le\lambda\) is unnecessary near .7. The one-sided ray uses \(\lambda+.03\), while the direct price fallback uses the stronger bound only from price 4. The central slopes of \(z\) for the two lowest ranges follow from \(.75(-.0714)=-.05355\) and \(1.25(.042)=.0525\). Thus the frozen slope range is \([.21,.2142]\), covered by the Hessian test with scaling .84.
4. The crossing sets are disjoint in every band, so the two ordered probabilities add to twice their product. The independently checked \(X\) intervals place each centered square above its last flat charge cutoff, with the separate price-dependent treatment just described for the lowest band. For interpolation the loss \(r\ell(r)\) is convex on each side of one, with matching derivative there. The separate slab closures ensure the stronger boundary test is included.

For the additional-high checks the affine lower bound on \(d_0\) can be negative, but it is used only after checking the direction of the chord slope. At a positive supporting intercept \(L\), the choice \(R=X/L\) satisfies \(R\ge17X/16\) by the knot at \(17/16\). The radii may vary between lines. The independent lower bounds on \(d_0\) and on the pressure denominator do not require a fixed radius throughout the proof.

In the two lowest ranges the refinement \(p_a\ge r_*p_0\) can be assigned separately to each extra high. Every chosen \(r_*,u_*\) is simultaneously valid for the actual minimum-price column, and the shares \(p_i/Y\) sum to one. The term \(1+r_*(1-u_*/R)\) divides the chord adjustment \(\tau\), while the envelope at the low row still subtracts the full \(\tau\). This is consistent with the separate bounds on \(p_0\). The code uses the lower \(R\) to bound that divisor from below. The extra-high denominator corrections use the larger of the basic and refined lower bound. The quadratic maximum on each \(bG\) interval uses a clamped trial point and the exact quadratic difference to cover an enclosed interior vertex.

## 3. Moment budget and deletion

The identity before averaging is
\[
 b-Nc=2v-v\mathbb E_\pi[xP/(c\Delta)]+\sum_M c(1-\gamma_i/c)^2 .
\]
In particular the square is positive on the left of the resulting loss bound. At 70–99 one has \(.16I=(.16/X^2)v\,\mathbb E_\pi w^2\) for \(w=X/x\). At 50–69 one may increase the coefficient to \(.16/X_-^2\). Young's inequality charges the centered product square, with \(D_+\) retaining its own smaller coefficient. This matters when \(N>0\). After retaining just one copy of \(c-C'\), the remaining \(D_+\) pays for the increase of \(C'\) above \(C\), since \(g=0\) on \(x\le X\). The strict numerical test \(c-C>U_0\) then forces \(N=0\). The subsequent refinement at 50–69 uses
\(p_0\ge q/2-I/4\), so \(I-2p_0/3\le7I/6-q/3\). The update uses a lower bound for \(q\) and an upper bound for \(I\) as required.

In the other intervals the repeated budget step uses upper-rounded inverse moments. At 100–129 the improvement \(v\ge b-U\) only follows after excluding the extra highs. The script starts using it after that step. I checked the separate uniform \(x/\varphi(H)\) caps .108 and .110 by the same ratio tests in the independent script, including the first intervals where the affine comparison alone is weaker. With \(\gamma_i>.11\), the inequality \(\sum 1/x_i^2\le I/.11\) follows termwise. Finally \(q>4.3I\) and \(q\le2p_0+1.73I/3\) give \(I/p_0<.54\). The cost difference ceiling .009 is admissible in [the deletion inequality](../low/deletion.md).

| \(k\) | Smallest reported extra-high budget gap | Upper scale sum |
|---|---:|---:|
| 50–69 | .0000429851439 | .331518058 |
| 70–99 | .0000490249406 | .347499884 |
| 100–129 | .000066662 | .342194396 |
| 130–219 | .000234578 | .426326307 |
| 220–422 | .000304984 | .388512294 |

The table gives rounded diagnostics. The strict comparisons use the exact rational bounds internally. To reproduce the light checks from this directory, use

~~~sh
set -eu
python3 -B bridge-check.py
python3 -B ../uniform-mass/consequences.py
cd ../uniform-bridge
shasum -a 256 -c SHA256SUMS
for src in closure small hundred seventy fifty; do
    python3 -B "$src.py"
done
~~~
