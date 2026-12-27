# Review of the dimension continuation and signed comparison

**Finding.** I found one reversed interval endpoint in the numerical checks for [reduction.tex](extreme/reduction.tex). Repeating the test with the correct endpoint leaves a margin greater than .1298, and I found no error changing the stated conclusions. The proof still leaves an all-low row to consider at 425. I derive two further restrictions on it below. In particular its shifted multiplier exceeds \(-6.5\), and the smallest-price column has a high strictly below 18.

The versions reviewed have SHA-256 prefixes **9193556e490f** for the paper, **c6ab9749bfe0** for [continuation.py](extreme/continuation.py), **125d71db59b8** for [constants.py](extreme/constants.py) and **cd8d46a6bc9a** for [signed.cpp](extreme/signed.cpp). I checked the rational calculations, including the corrected endpoint, and the sources and proof interfaces. I previously replayed the localized stability comparison. I used the [recorded band results](extreme/band.txt) for the node grids and did not independently repeat every compiled grid.

## Numerical endpoint and the 423-column theorem

The no-slack comparison uses an **upper** bound on \(B-B/(424\cdot1.27)\). The reviewed version of the script took the lower endpoint of \(B\) for this increasing expression. The correct test is

~~~python
B_upper = pot(424)[1]
require(B_upper - (B_upper / 424) / Q('1.27') < witness)
~~~

The corrected rational upper bound is below 69.817449 and the lower witness exceeds 69.947307099. I ran this change in memory and left the original file alone. The following comparison of \(B\) with \(69.94730712\) correctly uses the lower endpoint.

The relaxation takes nonnegative cost multipliers from [price-extension.md](all-d/price-extension.md), even if all rows bind. If an all-low row binds, the argument in [support-audit.md](support-audit.md) applies with 423 columns as well. In particular that proof uses the low-row identity \(Q=Q'=0\) and fixed-price support on the cost surface, both available in this case. It forces \(s_0<2\), incompatible with a nonnegative cost multiplier. The other fully saturated case uses \(ck=B-c\) and \(\bar\alpha\le.27\) in the signed lemma. Both cases are therefore excluded before invoking the small-high result, which requires slack.

With slack the single high per column gives \(T_i=c_0/p_i\). Weighting the square remainder by \(p_i\) gives \(c_0(1-p_i x_i/c_0)^2\) exactly. The change to the comparison target costs at most \(\epsilon\) in the scalar pressure since the relevant secant of \(W\) has slope between \(-1\) and zero. The error in the localized comparison is below \(1.737\cdot10^{-6}\). A row outside the central interval would cost at least \(67(.0023)(.00003)/2>2.31\cdot10^{-6}\) even when counting only the first coordinate in the product law. The local gap subtraction in [stability.py](extreme/stability.py) is bilinear on the newly separated outer slabs, and both endpoints at 74 and 89 are checked by outer slabs. The split between the finite and infinite parts keeps the extra gap in the mixed tail. I obtained 3,002 finite leaves and 3,218 tail boxes on replay.

The contraction uses the actual high-branch inequality \(H>s\), so testing \(H-s(\log H-1)\) at the endpoints is valid on its increasing branch. Reusing the estimates with \(F>55\) and then \(F>64\) gives \(440<H<550\), \(\lambda>413\). The sharper Hessian factor \(1/(2-89/440)\) is valid on the straight segment in \(H,s\). I obtained a contraction upper bound below .61131 with the paper's rational constants. The application uses the difference argument from [pressure.tex](cutoff/pressure.tex), independently of the earlier scale hypothesis. Equality of scales transfers to every original optimizer because reducing weights leaves all scales fixed.

## Dimension continuation

For \(k=d-2\), if the smaller count wins, a reduced relaxed law has a slack row. Otherwise the same saturated law fits at \(d-1\), contradicting strict growth. This justifies applying the localized argument at \(k=423\) and the separate node comparisons at \(424\le k\le550\). I checked the following points in the continuation.

* The deletion bound uses lower and upper endpoints \(T=k\log^- k\) and \(U=k\log^+ k\). The upper bound on the old gain uses the smaller logarithm in the denominator. The positive numerator is bounded below with \(T-1-2\log^+ U\) minus that old-gain bound. The larger denominator uses \(U\log^+ U-U+1\). My minimum over the integers was greater than .10589. This suffices for the previously checked interval starting at \(H=1.1\).
* The normalized directed kernel at fixed price is \(x[w(k)W(\lambda,2)-kD_t]/\Delta\). The admissible price range for each \(s\) is independent of \(k\). The sign \(W(\lambda,2)\ge0\) is essential for transferring an upper chord bound on \(w\). Taking the supremum then preserves the comparison with the chord of the upper endpoint estimates.
* For \(D=1-k^{-2}-2\log(k)/k\), \(D'=2/k^3+2(\log k-1)/k^2\) and \(D''=-6/k^4+2(3-2\log k)/k^3\). Direct differentiation gives
  \[
    w''=-1/(k^2D)-2D'/(kD^2)-(\log k)D''/D^2
           +2(\log k)(D')^2/D^3.
  \]
  The coefficient needed for the negative terms is below 1.09159. Thus the chord error used in the paper is conservative. Lowering the endpoint target by \(\delta\) increases \(w\) by \(k\delta/[b(b-\delta)]\). Using the upper endpoint for \(b\) here gives a lower bound. On every interval the smaller of the two increments exceeds 1.33 times the required chord correction.
* The other side of the normalized comparison is nondecreasing and affine in \(b\) at fixed \(s,t\). Concavity of \(b(k)\) therefore has the required direction. The node generator changes the effective dimension in the tail numerator, recomputes \(B,b_0,c_0,c\) and clears the cached slack bounds before the next node. The fixed quantities of the original central saturated comparison are unused by the node checks.

This proves a restriction on the **number** of columns at those dimensions. The proof does not identify their individual sizes or the optimum value throughout the band.

## Signed rows and the scale bound

The column shift must be the same on both high rows of a repeated column, since the corresponding identities are column sums. The procedure in [negative-axis.md](negative-axis.md) carries the positive row's final shift onto the negative row. The tangent coefficient and correction coefficient may be chosen separately on each row. This distinction preserves the count.

I checked the following sensitive points in the comparison.

* The centered tangent square has positive denominator because \(A=H+u-s>0\) by the strict arithmetic versus logarithmic mean inequality for \(s>0\). For \(s\le0\) it is immediate. The clipping alternative raises the intercept for partners below \(B\) and lowers it above \(B\). The interval code must pass both branches on the upper side. Testing either below and the minimum on boxes crossing \(B\) is sufficient.
* The bound \(z\le\sqrt{3\lambda}\) at a low occurrence follows by the equal-cost switch. For a hypothetical low at a high occurrence, the high equation at \(t<2\) and \(H\ge e\) gives \(\lambda>1/3\), and at \(t\ge2\) the low series gives \(z^2\le\lambda\). This distinction matters at partner multiplier zero, as discussed below.
* In the signed case every high is at least \(e\), and all prices exceed .718. For the adjusted rows, expanding the two maxima in the definitions of \(f_{\rm new},j_{\rm new}\) gives the claimed squared ratio 1.03 in both branches. A change at \(s\ge12\) requires \(H<3.1s\), since \(1.03c(3.1)(2.1)>1\). This is impossible for \(s\ge180\) by the high equation. The remaining smaller \(s\) cannot require a change at \(H\ge560\). The adjusted table, including its endpoint cases at price three, covers these domains. The error allowance for interpolation is needed only on an ordinary partner. The [signed source review](signed-audit.md) gives further details.
* In the negative-axis derivative proof, the minimum of \(1-1/X,\log(X)/2,1\) is a lower bound for \((\lambda/2+j)/(X+w+j)\) by a weighted average. The two derivative contributions are each bounded after removing their weights by \(1/(2e^2)\). Multiplying by \(.47^2/c\) gives less than .091. The intercept and self-pair estimates then have the required signs. The infinite-tail use of \(W\le\lambda+1\) is allowed because dropping the full \(2/t\) in the scaled price already allows that extra unit.
* For the scale bound with \(a=.0094\), moving the scale term before replacing \(a_j\) by \(1/\varphi(H)\) has the right direction. Differentiating the resulting scalar function gives exactly \(p\log H-1+(m+2)/H-(m+1)/H^2\). The test takes the smaller logarithm, the larger positive denominator and the smaller negative denominator. I reproduced all 14 intervals and obtained \(m+p(424-1/a)<67.91777\) when the total scale is at least one. The separate minimum-scale comparison and the resulting ratio \(2350/99\) are consistent.

## Further restriction on a supported all-low row

Here is an additional consequence of the certified pair inequalities. Consider a reduced saturated optimizer at 425 with a low row of mass \(p_0\) and shifted multiplier \(s_0<2\). Put \(q=1-p_0\). There is one high row in each column, every high has \(s_i>2\), and the smallest-price column satisfies \(\lambda_a\le s_a-2\) by [the low-row argument](support-audit.md). Write \(B=B_{424}\) and \(c=B/424\). The permutation witness gives \(\bar s\ge B\).

**Claim.** If the supported low row is the origin, put \(w=-s_0\ge0\). Then
\[
 0\le w<6.5,\qquad
 p_0\le\frac{.65-.10w}{.65+1.03w+.13B}<.067 .
\]
If \(0<s_0<2\), then
\[
 p_0\le\frac{.65+1.27s_0}{.65+.14s_0+.13B}.
\]
In both cases, at a smallest price the corresponding high satisfies
\[
 H_a<18,\qquad s_a<12,\qquad \lambda_a<7.3.
\]

**Proof of the mass bounds.** Apply the mixed count only on the high rows. Its denominators \(P+jP'\) still use the full law, including row 0. Write \(\alpha_H=\sum_{i\ne0}p_i\alpha_i\). The pair inequalities on two high rows and the nonnegative square remainder give
\[
 B=\sum_{i\ne0}p_i T_i
 \ge \bar s+\alpha_H(\bar s-B)
       +p_0\left(-s_0+\sum_{i\ne0}p_i R_{s_i}(s_0)\right).
\]
Indeed the high-high contribution is half its symmetrized sum over the high rows with their original masses. There is no need to assign a counting term to the low row.

If \(s_0\le0\), the row is the origin and the total scale is one. Every high is at least \(e\), since all the other entries in its row have cost per unit scale at most one. Replacing a zero on the supported origin by \(e\) preserves the cost and gives \(\lambda_i\ge e-2\) by support. Thus the adjusted positive-row comparisons in Section 5 of the reduction apply to every pair of high rows. They use only these parameter restrictions and the positive-row equations. There is no repeated column to constrain the shifts. For a high row the intercept and derivative bounds give
\[
 R_{s_i}(-w)\ge -.13(B-s_i)-.65-.9w.
\]
Since \(\sum_{i\ne0}p_i(B-s_i)=q B-\bar s+p_0s_0\le -p_0(B+w)\), the parentheses in the preceding count are at least
\[
 .10w-.65+p_0(.65+1.03w+.13B).
\]
They must be nonpositive, proving the first mass bound.

For \(0<s_0<2\), use the ordinary and small-price parameters without signed adjustment. For ordinary prices the zero-partner floor and monotonicity of \(W\) give
\[
 R_{s_i}(s_0)\ge -.13(B-s_i)-.65-.27s_0.
\]
For small prices the same inequality follows by applying the **numerical majorant** used in the zero-partner floor to the actual low entry. Indeed that entry satisfies \(z\le\min(1,\sqrt{3\lambda})\) by switching, and \(W\le z^2+\lambda z\). These are the bounds used at zero by **numer** in [smallprice.cpp](extreme/smallprice.cpp), including the corresponding small-high estimate for \(H<1.1\). The floor modes 0 and 1 in [signed.cpp](extreme/signed.cpp) use the original domains and do not impose the axis lower bound on prices. This detail avoids applying \(z\le\sqrt{3\lambda}\) to a hypothetical multiplier zero when \(\lambda<1/3\). For the large tail \(s_i\ge16384\) the same floor follows from its stated uniform loss bound. Substitution gives the second mass bound.

**Proof of the high bound.** Write \(H,s,\lambda,u,A\) for the smallest-price column and \(Z=\log H\). Since \(\lambda\le s-2\),
\[
 s\ge\frac{2H}{1+Z},\qquad -\log u=\frac{\lambda+2-2u}{s}<1.
\]
Thus
\[
 A-\lambda=s(Z-1)-H+u+2
 \ge H\,\frac{Z-3}{Z+1}+2+1/e \quad(H\ge e).
\]
The last expression exceeds 1.86 at 18 and increases thereafter. On the other hand \(A=P/P'\) is a weighted average of \(W/(1-U)\). For \(s_0\ge0\) every such quotient is at most \(\lambda+1\), by the low derivative sign and its value at zero. This excludes \(H\ge18\) in that case.

For the origin, every positive-row quotient is at most \(\lambda\) because \(s_i>2\), while the origin gives \(\lambda+1+w\). Consequently
\[
 A-\lambda\le \frac{p_0(1+w)}{P'},\qquad
 P'\ge p_0+\frac{q^2\lambda}{\bar s+p_0w+q\lambda}
     \ge p_0+\frac{.86\lambda}{85+\lambda}.
\]
The middle inequality is Jensen on the other rows using \(1-U\ge\lambda/(\lambda+s_i)\). The last uses \(\bar s<83.7\) from the Jensen gain estimate in the counting proof, \(p_0<.067\) and \(w<6.5\).

For either pair \((a,l)=(1.8,4),(3.9,.718)\), whenever \(\lambda\ge l\) the preceding bound gives \(A-\lambda<a\). To check this, use \(.65+.13B>9.74\) and the first mass bound when \(1+w-a>0\). It suffices that
\[
 (1+w-a)(.65-.10w)-
           \frac{.86 a l}{85+l}(9.74+1.03w)<0 .
\]
The leading coefficient is \(-.10\) and the respective discriminants are below \(-.045\) and \(-.033\). Thus \(\lambda\ge4\) is impossible at \(H\ge18\). When \(.718<\lambda\le4\), the high equation gives the stronger bound
\[
 A-\lambda\ge H-\frac{2H-6}{\log H}-4+1/e>3.98
 \qquad(H\ge18).
\]
The right side increases on this ray. This proves \(H<18\). Finally \(s<2(H-1)/\log H\) and \(\lambda\le 2(H-1-\log H)/(1+\log H)\) give the two remaining bounds by monotonicity.

These constraints reduce the range of possible low-row multipliers and identify one necessarily small high. They do not rule out the entire remaining range. In particular the low row cannot simply be dropped when computing \(P\) or the column means.
