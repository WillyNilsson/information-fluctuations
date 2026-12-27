# Independent review of the pressure, effective cutoff and outlier arguments

**Verdict.** I found no error invalidating the three theorems as stated. The near-equality theorem concerns an unrestricted optimizer whose scales happen to satisfy the ratio bound. The outlier theorem requires its lower bound on the omitted scale. Neither argument establishes the unrestricted transition at 425. The effective theorem does establish the unrestricted result for \(\log(d-2)\ge1024\), conditional on the cited profile and optimization results. Its proof uses elementary estimates outside the computer certificates.

I reviewed [pressure.tex](cutoff/pressure.tex), [effective.tex](cutoff/effective.tex) and [outlier.tex](cutoff/outlier.tex). Their SHA-256 prefixes at review were respectively **8a8394da0f7e**, **e54c196f1787** and **895cce4ed6b3**. I checked the relevant hypotheses and identities in the companion arguments. This is a mathematical review with script replays, without a new formalization of those arguments.

## What survives reduction of the support

* The [profile theorem](optimum/optimum.tex) and [growth and support theorem](generalization/orders.tex) use gain above two at order two. A profile with fewer than \(d-2\) columns loses by strict growth of \(R\). With \(d-2\) columns, dropping the vectors gives an optimizer of \(R(d-2)\). A fully saturated reduction on at most \(d-1\) rows would violate strict growth of \(K_1\). With \(d-1\) columns any finite competitor on the cost surface can be reduced by its weights. These observations justify the unrestricted tests and scale variations used by the pressure proof.
* Weight reduction preserves the scales and optimal total gain. It may change individual column gains. The deletion tests in the effective proof apply anew to the reduced law. The permutation uniqueness argument returns to the original law using the now known common scale.
* In the relaxation the [price extension](all-d/price-extension.md) works even if every original cost binds. The reduction of a saturated profile uses [interiority.tex](all-d/interiority.tex) and Section 3 of [exact-large.tex](all-d/exact-large.tex). They require \(k\ge3\), positive total gain and nonconstant columns. The relevant arguments there are finite. They give a common supporting price and stationary multipliers, including the zero-entry convention. Their only possible missing test is the unsupported origin at total scale one. The special test used to bound \(\Omega\) below in the effective proof has a high entry and avoids that exception.
* The inequality \(0<\lambda_i<2(H_i-1)\) refers to the **largest** high in the column. It implies \(s=m+2>0\) on a singleton high. A smaller repeated high can have \(s\le0\). Both arguments allow that possibility until it is ruled out. On any high, \(m<H-1\) follows from \(\log H>2(H-1)/(H+1)\).

## Pressure argument

### Preliminary estimates

The cutoff for \(T\) uses the increasing ratio \(g\) and \(g(T)\ge 2+V\). On rows with cost below one the argument uses \(g(T)-2\ge0\). At the lower endpoint the bound for \(S\) gives \(1.30/(.78(6.04-1.25))<.348\). Then \(x>.39k\), \(\log x>5.09\), \(y/x\le2\). This removes both the saturated origin and any saturated low row.

The preliminary price bracket divided by \(x\) is greater than \(1-2/5.09-1/163-4/162>.5762\). Even charging the entire possible negative multiplier gives \(.57-2/163-.276>.2817\). The ensuing singleton low-weight lower bound uses \(1-e^{-.28(5.09)/4}>.2997\). Only a pure axis in the repeated column could have \(s\le0\). Its mass is at most \(1/x\), and it is high in that column. The refined price bound is therefore at least \((.57-(2+.276/.28)/163)x>.5516x\).

For the repetition test, \(s(H)\) increases through the possible zero crossing. For another column,
\[
 |\partial_s\varphi(U)|=\frac{U v^2}{s-2U},\qquad
 (s-2U)v=\lambda+2\varphi(U),\qquad v=-\log U .
\]
The derivative tends to zero as \(s\downarrow0\) and is zero on the negative side. The other costs vary by less than \(.875/x\) per unit \(s\). The stated lower bound for the high derivative is greater than \(.9023/x\), since \(Z^2/(Z-.99)\) increases for \(Z\ge5.09\). The derivative comparison holds on the intervening segment, where \(a_i\varphi(H)\ge.65\) by monotonicity. This excludes two distinct highs, and equal highs give duplicate rows.

### Identities, signs and contraction

With the shifted multiplier \(s\), replacing a high by its hypothetical low changes the scalar priced value with multiplier subtracted by \((H-u)(H+u-s)\) in the direction low minus high. Its cost difference in the opposite direction is \((H-u)(\log H-1+2u/s)\). These give both quotient identities with the stated signs. Substituting \(A=H+u-s\) gives \(F=H-u-s(\log H-1)\) and \(sL-A=s-F\).

The saturated sign test uses all high rows. At the maximum multiplier the sign of \(A(1-u)-W\) is nonnegative, since \(P/P'\) averages \(W/(1-U)\) with weights proportional to \(p(1-U)\). The expression equals \(s\log H-(H-1)(1+u)\). Substituting \(s=2(H-u)/\log(H/u)\) gives \(Hu\ge1\) by monotonicity of \(v\coth(v/2)\). Hence \(sL-A=s\log(Hu)/2\ge0\). The signs reverse at the minimum. This justifies using a difference of \(J\) to control the two terms with different denominators \(Q'\). When a low row is present the proof uses \(Q(2)=0\) and the separate product estimate instead.

In the difference argument, the coefficient of \(\Delta\lambda\) after moving terms is \(1-A_1+a_1-F'_{\rm sec}\), bounded below by \(1-A-f'_*\). The coefficient of \(\Delta s\) on the opposite side is \(A_1 Z_1+a_2-1>0\). The estimates on \(2U/s\) use \(1/s\le v/\lambda\) twice. One power of \(1/x\) is outside the parentheses in the relaxed bound for \(\Delta L\). The extra factor in the script agrees with this normalization.

### Reproduction of the finite and infinite checks

I ran **python3 -B pressure.py** and **python3 -B outlier.py** in [cutoff](cutoff), and **python3 -B crossover.py** in [all-d](all-d). All passed. The pressure script and outlier script had SHA-256 prefixes **91e38127dc2f** and **2860e7247288**. The pressure replay gave the following counts.

| Branch | Mass exclusion | Ratio exclusion | Contraction | Largest rounded factor |
|---|---:|---:|---:|---:|
| Saturated | 448 | 4,794 | 1,708 | 0.7056582 |
| With slack | 447 | 4,804 | 1,699 | 0.8321193 |

Both peaks occur at lower endpoints \(w=5.74,\ r=1.26\). The grid covers the requested closed rectangle and extends slightly past \(w=12\). I checked the directed bounds against the formulas, including the lower bound on \(e^{-B}\) in the mass test, the lower logarithm on the left of the ratio test and the direction of the update involving \(e_0\). The latter fraction increases in \(e_0\). The previous iteration's bounds remain valid after tightening. For the exponential polynomial the omitted positive tail is at most \(12/(11\cdot11!)<1/30000000\). Truncating a positive exponent argument downward before bounding \(e^{-t}\) gives an upper bound. The imported logarithm routine accounts for every term's downward rounding and the omitted tail.

At \(w=12\), the infinite-range upper expression is below .796. The closest auxiliary bound I found is \(w/((1-u)(w-1)-1)<1.20943\), which decreases thereafter. Using \(A\le.524\), \(Z\le1.06w\), \(1.02tu<.036\) and \(g_0>.999\) yields the stated \(D_\lambda,D_H\) bounds with room. The polynomial times exponential terms in the final expression decrease on this range.

## Effective cutoff

I checked both applications separately. The relaxation uses the increment in \(R\) before any equal-scale conclusion. The saturated application uses only the already established relaxation bound at \(k-1\). The estimates from the earlier asymptotic papers used here are identities or finite inequalities. I found no reliance on their unspecified eventual thresholds.

1. **Counting and contact.** Jensen applies to \(g\) since \(g=1/I\) for the stated integral and \(II''\ge2(I')^2\) by Cauchy–Schwarz. Also \(\mathbb E H\le k+1\) when the low row is assigned \(H=1\). At \(\ell=1024\), \(\ell^5N/k<.001832\) and \(\ell^4N/k<.000001789\), both decreasing. For a large column the mass-weighted sum of its highs is at least \(.99(.96-1/1024)>.94943\). The corresponding scale bound has coefficient \(1/(.949(.96-1/1024))<1.099\). The paired identity uses weights proportional to \(p(H-u)\), including on a repeated column. The estimate \(P'\Lambda\le V+3\) is safe for signed multipliers. For \(m\le-2\) the integrand is exactly \(m+1\), and for \(-2<m<0\) the loss from replacing \(m\varphi(U)\) by \(m\) is at most two.
2. **Small columns.** The contact test filling the budget costs at most \(2(T_*+1)\) in lost price, with \(T_*\le8+\ell N/.99\). The omitted \(a_j b_j\) sum is bounded by \(6\ell^2N\). On a main high with \(m\ge.1V\), the coefficient of \(m\) from the large and small terms after division in the upper bound for \(\epsilon\) is at most \(1.11/(.99e)+6\ell^4N/(.099\cdot.999k)<.413\). The additional term \(1/H\) fits within .42. The first lower bound for \(P'\Lambda\) has leading coefficient \(1-1.9(1-\varphi(.052))>.609\). The exceptional repeated highs contribute at most one to the positive weighted multiplier. The uniform small-root bound is valid because \(.54/(1.9\cdot1.002)>.2836\). In the refined estimate the errors of order \(k^{-.27}\) times powers of \(\ell\) and \(V\) are negligible compared with \(N\) already at the stated endpoint. The remaining small-column and \(\Omega\) contributions after division total at most \(16\ell^3N/.99\), leaving the claimed margin of \(20\ell^3N\). Finally \(23\ell^5N/k<.04213\) gives the required mass contradiction.
3. **All columns large.** For a repeated high, \(\varphi(H)\ge(1-S)\varphi(H_i)\) gives \(H\ge(1-S)H_i\). Also \(1.012/(1-1.11/1024)<1.014\). The negative part of \(s\) can occur only in a repeated column now that \(S<1\). Its total absolute weighted contribution is below one, using \(\sum_{\rm high}pH_i\le1/(1-S)\) in that column. For \(\Omega\le0\), \(.477/.958<.498\) and \(\varphi(.100)>.6697\) give the claimed lower bounds for \(\epsilon\) and the column averages of \(m\). The within-column oscillation for \(H_i\le10k\) is at most \(30(1.11)V/(.999\ell)<.033V\). On the segment between two highs the other cost derivative has magnitude bounded by \(6(1.11)/(.009\ell H)<.723/H\). The high derivative exceeds \((1-S)/H\). Thus repetition is impossible.
4. **Positive \(\Omega\) and contraction.** A low row would now be slack and force \(\Omega=0\). The bound on \(\Omega\) from the smallest high uses \(2/(.958\cdot.959\cdot.999)<2.18\). The upper bound on \(m/V\) has leading term \((1.056+2.2\cdot1.014)/.58<5.67\), and \(\varphi(.312)>.3245\). The high bounds follow from \(H=mZ+2-\epsilon\). In particular \(.15\cdot.999\cdot.959-5(1.002)/1024>.138\). With \(w\ge1020\), the final expression in the effective proof is below .000049 at the endpoint and decreases. This use of the pressure proof starts with singleton highs, positive multipliers, and independent bounds on the rectangle. It needs neither the ratio test nor the preliminary restriction on the scales.
5. **Deletion and equality.** The inserted high \(k\ell\) gives the gain increment in the note after allowing the loss \((1/H+a)R(k-1)\). A low inserted entry of zero on old rows accounts for the linear loss in the new column. The leading denominator factor \(1+(\log\ell-1)/\ell\) has reciprocal above .9942. The old-law loss is at most \(1.01/\ell^2\) by Jensen. For the shifted comparison in [crossover.tex](all-d/crossover.tex), \(1-1/1024-.99>.009\) is more than the required .008. In the case \(A>0\) the entropy bound gives the stated negative constant and the conjugate of \(\varphi(1+z)\) contributes less than .001. The other cases use only the weaker initial target hypotheses. Attainment and the impossibility of balancing solely on the low contact give strictness. The saturated equality argument excludes the uniform equality case of the Potts inequality by \(c>2\), and balance then fixes the masses.

## Outlier transfer

The restriction to two or three retained columns in [transfer.tex](higher/transfer.tex) enters its low-contact argument and its final aggregate price bound. Both are replaced in the outlier proof. The scalar tangent, remainder and chord arguments carry over. The monotonicity of \(\log T/\varphi(T)\) is used first at the largest allowed scale. Although \(T\) itself may exceed 550 for tiny scales, the product \(s\log T\) is bounded as claimed. The total expected cost is below .97653, so every optimum has slack. The support reduction and splitting then fit \(k+2\) rows.

At the maximum of the actual priced function the strict convexity in high costs excludes two high entries. For the all-low case the smaller endpoint margin exceeds .01242. In the one-high case the first square completion charges only .99 of the chord term and increases its error by \(1/.99\). The other completion is unchanged. The coefficient \(W\) exceeds .11016 and the retained mixed coefficient exceeds .4998, which is larger than \(W\le2/9\). The resulting lower bound exceeds .00147. This works also for \(k=1\), when the sums over the other retained columns are empty. The loss is strictly positive for every finite omitted scale, with no claim of uniform separation as that scale diverges.

## Two possible extensions

These are suggestions for a further proof. I have not established the full unequal-scale result.

**Sharper pressure bounds.** Once \(s>0\) on all rows, put \(v=-\log U\). Direct expansion of the pressure identity gives
\[
 F(\lambda)=\bar s+1-
 \frac{\operatorname{Cov}(s,U)+(\lambda+1)\mathbb E U-\mathbb E U^2}{1-\mathbb E U}
 \le\bar s+1 .
\]
The covariance is nonnegative by monotonicity of \(U\) in \(s\). Also \(F\ge1+(1-\delta)\bar s\) for \(U\le e^{-t}\), \(\delta=(1+t)e^{-t}\). In the contraction regime,
\[
 P''=\mathbb E\frac{vU}{\lambda+2\varphi(U)},\qquad
 F'\le\left(1-\frac{F-2}{\lambda}\right)
       \frac{\mathbb E(vU)}{1-\mathbb E U}.
\]
For \(v\ge t\ge2\), one may use
\(\mathbb E(vU)\le t^2 e^{-t}\bar s/\lambda\) and
\(\mathbb E U\le t e^{-t}\bar s/\lambda\), since \(sv\ge\lambda\). These estimates incorporate the mean multiplier instead of always charging its maximum. The Jensen bound in the effective proof supplies \(\bar s\le g(k+1)\). This suggests subdividing by \(\bar s/x\) and the high spread, while keeping the independent repetition test.

**Variable prices for a single outlier.** Retain the scalar transfer hypotheses, the slack test, and the .99 split. Give column \(i\) its own extra price \(\beta_i/S\). Let \(T_i>1\) solve \(s_i\varphi(T_i)=1-u+s_i\), and bound the chord coefficient from below by \(B_i=B_0(T_i)\). Put \(b=\sum_i\beta_i\), \(e_i=2/(9\cdot.99 B_i)\). If the retained mixed coefficient dominates \(W\) on every high branch, a desired margin \(\eta>0\) follows there from
\[
 \beta_i T_i\ge b+\eta+e_i,\qquad
 W\ge b-\beta_i+\eta .
\]
Indeed the lower bound is the smaller of the two endpoint values after subtracting the other prices. If \(\sum_i1/T_i<1\), the first system can be solved with equality by setting
\[
 b=\frac{\sum_i(\eta+e_i)/T_i}{1-\sum_i1/T_i},
 \qquad \beta_i=(b+\eta+e_i)/T_i .
\]
It remains to check the second inequalities, the mixed coefficient and the two all-low margins with \(b\) replacing \(k\beta\). This could admit a few larger retained scales when most are very small. It does not remove the omitted-scale hypothesis.
