# Independent review of the order \(8/3\) threshold

I found no blocking issue in [the proof](threshold.tex), [the local calculation](local.py), [the outer certificate](outer.cpp) or [the arithmetic](directed.hpp). The SHA-256 prefixes reviewed were **d2121d173aef**, **871f856dd15f**, **f59c561c42c2** and **69f75ac98ae5**, respectively.

This result concerns a Shannon-capacity-achieving input on a binary-input channel with a finite output alphabet. The likelihood moment uses the product of those channel marginals as reference. I checked the symmetric upper bound through \(8/3\), its strictness and failure above that order, and the erasure lower bound through 3. I used the two supplied outer runs for numerical coverage. I also made an independent exact-rational check of the local coefficients.

## Capacity, comparison and the example above the threshold

* For \(0<C<\log 2\) the prior is interior. Equality of the two row divergences follows by varying that probability. The curvature of the difference of the two posterior costs has sign \(q-z\). At \(p=1/e\) the extra zero at 1 cannot carry mass, by the mean. This gives the strict prior bound used by both arguments. At zero capacity the rows coincide, and at \(\log 2\) the prior is uniform and the rows have disjoint support.
* The counterexample takes \(a\) fixed before shrinking the rare probability scale. The expansion of the row-cost difference is uniform over \(M\in[1-b,1+a]\), giving \(M=1+O(u)\). The common output contributes \(O(u^2)\) to the normalized moment. The cubic and quartic coefficients of \(f_t-\varphi\) at one are \(t/6\) and \(t(t-3)/24\), with lower terms zero. The rare-output mean-zero law has third moment \(ab(a-b)\), so the coefficient of \(a^4\) is \(t(3t-5)/72\). The excess is strict on an interval of positive scales. The intermediate value theorem suffices for the claimed interval in capacity.
* The expected positive-part difference is convex between the two symmetric atoms, nonnegative outside, and integrates to zero against \(dv/v\). Its negative set is therefore one interval unless it vanishes identically. On that interval the chord in \(v^{5/3}\) is below the curvature function and the comparison reverses off the interval. The chord slope is positive for strictly increasing curvature functions. For \(0<\alpha<1\) the curvature function is a negative multiple of a negative power, still increasing and concave in the prescribed coordinate. The one-sided integral remainder from 1 is legitimate even with an atom at zero by continuity and the fixed sign of the curvature near zero.
* Averaging the scalar tilt uses exactly the equal row costs, posterior mean and fixed capacity. At critical equality the uniform prior and mean force equal masses at the symmetric posteriors, and merging equal posteriors gives the claimed BSC. The order-one moment is constant.

## The local zero directions

I expanded the scalar inequality a second way. In coordinates \(s,m\), take \(k+l=2j>0\), \(H_n=\sum_{i=1}^n1/i\), and \(\sigma_l=[s^l](1+s)\log(1+s)\). The coefficients of \(m^k s^l\) in \(C_m,F_m,mG_m\) are
\[
 \begin{split}
 C_m &: \ \sigma_l\quad(k=0),\qquad \mathbf 1_{l<2}/k\quad(k>0),\\
 F_m &: \ \binom{1+t}{l}(-1)^k\binom{-t}{k}/[t(1+t)],\\
 mG_m &: \ 0\quad(k=0),\qquad
 2[\sigma_l+\mathbf 1_{l<2}(H_{k-1}-1)]\quad(k>0).
 \end{split}
\]
The harmonic number comes from multiplying \(-\log(1-m)\) by the geometric series. I used these formulas and the scalar \(x\)-series with exact fractions and checked every homogeneous part of degrees 4 through 54 against the script after expanding \(y=s+m\). I also multiplied out the script's three polynomials against \(Z_0^2,myZ_0,(my)^2\) and recovered each original homogeneous part exactly.

After substituting \(X=Y\), vanishing at \(m=0\) and vanishing of the first derivative give the two required factors of \(m\). The factors of \(y\) follow directly from the monomials. The geometric coefficient bound has constant \(10/(1-4/7)=70/3<24\). Using the larger ratio \(1/2\) for the radial tail, I obtain the three bounds
\[
 \frac{1029}{2097152},\qquad \frac{4263}{2097152},\qquad
 \frac{17703}{2097152},
\]
in the order \(C_*,B_*,A\) and with the normalizations in the proof. All fit their allowances.

The finite check handles odd powers of the signed \(y\) by absolute values for \(A\). The four normalized faces cover every \(\rho>0\), with the exact radial coefficient one at \(n=3\). The determinant test uses the upper radial bound only for the squared off-diagonal term after division by \(\rho^2\). At \(\rho=0\) the positive \(A\) suffices. If \(my=Z_0=0\) and \(x>0\), \(y=0\) is impossible and \(m=0,\ s^2=x^2\) follows. When \(x=0\), \(y=0\) genuinely gives equality for arbitrary permitted \(m\).

## Outer boxes and arithmetic

1. Direct expansion gives \(C_m=c(s)+s\operatorname{atanh}m-\log(1-m^2)/2\). The remainder from the unweighted difference of row costs contributes \(w\log(w)/(1-\eta m)+w d(\eta m)\) for \(w=1+\eta s\). This verifies both signs in \(U\). The bound \(\ell+sn<0\), increasing \(h\) and decreasing \(\beta\) permit the lower \(x\) endpoint throughout the lower estimate of \(U\).
2. The monotone endpoint enclosures include the values at zero for \(d,q_0,\ell,n\) and their derivatives. I checked the two partial derivatives in the midpoint enclosure for each choice of sign. The minimum of \(w\log w\) is included when needed. At \(a_+=1\) the program keeps only the direct bound and never needs the singular derivative. Choosing the better of the two lower bounds elsewhere is valid.
3. For disjoint intervals the symmetric tangent gap is smallest at the nearest endpoints, by the signs of its two derivatives. In the near-one test the lower bound on \(-\beta'/c'\) at \(v=3.1\), even using 480 instead of \(e^{6.2}\), exceeds 3.52. Also \(h_j/c_j\le 2t\) by the binomial recurrence. These certify the comparison in the capacity coordinate up to and including the corner at 1.
4. For the other boxes the second divided difference increases in both coordinates and in its coefficient \(b\). The constant lower bound used in the code is \(b/12+1/108\). At \(x=1\) the lower bound for \(J\) follows by continuity from \(x<1\). Equivalently, with \(b=0\) the omitted first-order term there is \(-\widetilde f'(1)(a^2-1)\ge0\). The code uses finite lower endpoints in the second divided difference and skips the infinite first divided difference when both upper endpoints equal 1.
5. The final three quadratic tests bound \(v\) below on its positive half-line or \(-v\) on a monotone side of the vertex. In the last test a successful value on the decreasing side forces \(u_0>0\), so a box straddling zero is covered. Division by the lower multiplier endpoint is used only when it is positive. Boxes incident to \(m=0\) use the analytic symmetric inequality on that face. The local stopping test needs no extra check of \(m\) because \(17/64<4/15\).
6. The root boxes cover both signs up to \(a=x=1\) and split at shared dyadic endpoints. The signed interval products, reciprocal tests and directed logarithms and cube roots have the required directions. The default operations assume the stated IEEE conditions and disabled contraction. Each of the [default](default.log) and [full MPFR](mpfr.log) logs has the leaf count required by its two binary subdivision trees. I did not repeat the large outer grids.

## Erasure comparison

The representation by capped squares follows by integrating the right derivative in the squared coordinate. After subtracting the value at one the kernels have a fixed sign on either side of one. This justifies the exchanges at zero and the strict comparison for a nonzero representing measure.

For the constants, \(A'/b'\) increases on \([1,2)\) because \(\log(2/v)/(2-v)\) decreases. Its initial value exceeds \(A(1)/b(1)\). Even using \(L=.6932,\ e=2.719\) in the upper estimate gives \(c_0(1-2/e)<.9958\). The terms \(bw/p,b(1-w)/q\) are both below \(v^2\) by the two stated ranges. Differentiating \(pD(1)\) twice gives the displayed piecewise formula, continuous also at \(pv=1\). Its sign is strict on the entire prior range, including the reflected prior. In the four-way minimum for \(z(1-z)D''\), the uncapped cubic is negative at both ends and positive at \(p\), so two simple crossings exhaust the possible sign changes and no extra interior tangency can split its positive interval. The one-cap alternatives are increasing after division and reflection as appropriate. The strict interior result and endpoint equality therefore force exactly the three BEC posteriors with their stated masses.

## Possible simplification

A direct proof by positivity of each homogeneous term of \(B\mathcal D\) fails. For instance \(P_3\) is negative at \((x,m,s)=(1/2,1/4,1)\), and scaling all three variables transports that sign into the local box. The positive quartic square and higher terms must be used together. I found no shorter complete replacement for the scalar certificate. This review is mathematical and computational, outside a proof assistant.
