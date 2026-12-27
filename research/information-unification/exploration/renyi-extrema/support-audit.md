# Independent audit of the exclusion at 425 symbols

**Verdict.** I found no gap in the exclusion of 423 rare columns at a global optimum, including unrestricted choices of their positive scales. I also found no gap in the stated conditional result for 424 columns. The conclusion about \(R(423)\) itself has a qualification. Its comparison with \(69.94731\) applies if a maximizing law has a slack row. Strict growth deals with a fully saturated law when comparing with the full optimum at 425. This does not evaluate \(R(423)\) in the fully saturated case.

I reviewed [counting.tex](unequal/counting.tex), [small.md](unequal/small.md) and [small.cpp](unequal/small.cpp), with SHA-256 prefixes **02f923c8f511**, **270ddbac5dcb** and **f5e34b0385fc**. I checked the dependencies below and the interface with the numerical estimates. This is a written mathematical and code review, outside the Lean verification. A separate deduction about a saturated all-low row follows the audit.

## Support, strict growth and slack

1. The [profile theorem](optimum/optimum.tex) gives the finite limiting optimization with \(K_1=2+V\). In the [growth theorem](generalization/orders.tex), adding one column multiplies old costs by \(1-a\) and adds \(a\), including the scaling of any quadratic coordinates by \(\sqrt{1-a}\). The new row and new column use one extra symbol apiece. At order two the gain added is \(a(H-1-2\log H)\) with \(a=1/\varphi(H)\). It eventually dominates the loss on the old law. Both strict growth statements therefore apply at the fixed dimensions under review.
2. Weight reduction is linear programming with normalization and the column means. After reducing a relaxed optimizer there are at most \(k+1\) positive masses. At a fixed positive scale vector the row sublevel set is compact and contains the all-ones mean in its interior. Supporting the upper graph at that mean gives finite prices. Every original row of positive mass is a contact. Prices are positive since replacing a subunit entry by one would otherwise save cost and raise the priced gain. A constant column is excluded by strict growth. Zeros can be increased at infinite marginal gain while saving cost, and a unit entry can be decreased for a linear gain at quadratic cost. On a binding row a different, positive nonunit entry can cover that cost. On each high branch strict convexity in cost forces saturation and at most one high. Below one, strict concavity gives at most one distinct all-low contact. Splitting its mass equally between opposite signed square roots of slack realizes \(R(423)\) in 425 symbols.
3. If 423 columns maximize at 425, dropping the vector therefore attains \(R(423)\). If a reduced optimizer had no slack, its at most 424 rows would realize the same optimum at 424 symbols. Strict growth rules this out. The gain cannot be higher at any smaller count by the growth of \(R\). This establishes the reduction without assuming that a general maximizer of the relaxation has slack.
4. If one starts instead with any maximizer of \(R(423)\) having slack, decompose its weights into extreme points at its own scales and ratios. Every extreme point in the decomposition is optimal. At least one retains positive weight on the chosen slack row. The [rank argument](all-d/rigidity.tex) applies to that reduced law. It has exactly \(k+1\) rows, since each column needs a high and one row has slack. Its augmented mean vectors are linearly independent by extremality. Holding lows fixed, solve the binding costs for the highs using \(a_i\log H_i>0\), then solve for the masses. Positivity and the strict slack persist locally. In the derivative of the expected gain the original prices are held fixed and the mass derivatives cancel at contact. This gives
   \[
   \mathbb E[h(r_j)-m\varphi(r_j)]=0,\qquad \mathbb E m=V.
   \]
   The cost multipliers are nonnegative here by the row inequality and the nonzero gradient on a high. The asymptotic premise of the later parts of the rigidity paper is unnecessary for these equations.
5. In 424 saturated columns the support test is on the cost surface. A constant column could be removed followed by reduction to 424 rows, violating strict growth. The hypotheses of [interiority.tex](all-d/interiority.tex) and [exact-large.tex](all-d/exact-large.tex), Sections 2–3, thus hold. In particular the singular simplex at the boundary of the mean is excluded by its explicit perturbation. For the zero-entry variable \(1-\varphi(r)\), the inverse has right derivative zero, and the gain has right derivative two. This explains the condition \(s=m+2\le0\) at a supported zero. The test rows spanning the mean give rank independently of the original costs. The possible exception to the compatible support inequality is the unsupported origin when \(\sum a_j=1\). Neither the singleton price estimate nor the zero-to-\(e\) switch used by the repeat argument relies on that exception. The strict positive lower bound on prices holds, and \(\lambda_j<2(H_j-1)\) refers to the largest high in the column.

## Small-high exclusion in the slack case

* The deletion test is finite. For \(T=k\log k\), \(a=1/\varphi(T)\), the loss on the old law is at most \((1/T+a)R(k-1)\). The Jensen bound uses \(X=\max(1,\max r_j)\), \(\mathbb E X\le k\) in \(k-1\) columns, and the increasing concave \(g=(X-1)^2/\varphi(X)\). Concavity follows by differentiating the reciprocal integral and Cauchy–Schwarz. This gives the checked increment above .10863. Since a high's gain in one column is bounded by \(H-1\) on each row, each column has a high above 1.1. In the reduced law there is exactly one such high per column.
* Against the slack contact, the high must attain at least its own low maximum in priced gain, because the other entries of its row are low. This gives both price ceilings in [small.md](unequal/small.md). For the second ceiling the precise bound is \(\lambda\le H-2\log H-L(2-L)/H\).
* The paired identity \(A=P/P'\) is valid after the singleton reduction. Its right side is a weighted average of \(W/(1-U)\). The derivative sign for this quotient has the claimed two nonnegative terms. At fixed \(H\), on \(0<\lambda\le(H-1)^2/H\), the estimate \(U\ge1/H\) follows by testing \(1/H\) in the low equation. Differentiating with \(s=(2H-2-\lambda)/\log H\) gives the stated \(A_\lambda\le2/3\). On the same region \(B'(\lambda)\ge2/3\) for \(B=W(\lambda,2)/(1-L)\) by summing the positive series for \(W(\lambda,2)\). Thus testing a larger price gives a lower bound for \(A-B\). The two tested price functions are increasing on their respective closed intervals.
* The program takes outward endpoints in the adverse directions. In particular it uses the larger price and smaller shifted multiplier for a lower bound on \(U\), the larger multiplier in the subtraction, and the larger price for \(B\). Both sides of the common endpoint 8 are covered. Native Newton values only propose endpoints. Directed residual signs and monotonicity enclose each root. The recorded 548 leaves and margin above \(2\cdot10^{-6}\) agree with the code. For \(H>12\), \(s\ge2+(H-2)/\log H>6\) and \(A\le\lambda\) give the claimed \(\lambda>3\). The argument for additional highs of the original law uses only contact at unchanged scales, the same price and the monotonicity of \(A\) at fixed price on the indicated ray. The main exclusion needs just the reduced version.

## Counting and numerical comparisons

The low replacement changes the scalar priced value with multiplier subtracted by \((H-u)(H+u-s)\) in the direction low minus high. Its expectation before replacement is zero by balance and scale stationarity. This proves the count even with repetition. The positive denominator \(P\) is automatic for positive prices, since a small decrease from one gives strictly positive scalar priced gain.

For the smaller count, set \(x=s-2\), \(y=t-2\), \(v=\bar s-2\), \(b=B-2\), and \(\pi_i=p_i x_i/v\) on high rows. The low row has \(x=0\). The comparison replacing \(v\) by \(b\) uses \(v\ge b\) and the nonpositive difference \(W(\lambda,t)-W(\lambda,2)\). Dividing the second pair majorant by \(xy\) gives the two correction terms \(g(s)(B-t)/y\) and \(g(t)(B-s)/x\). Their expectations are nonpositive since
\[
 \mathbb E_\pi (B-t)/y=b\sum_{\rm high}p_i/v-1\le0.
\]
The strict pair inequality therefore makes the square lower bound for \(b\) strictly greater than \(v\), a contradiction. In the saturated comparison the correction is bounded by \(.00095 B<d_*\), so equality forces all shifted multipliers and prices to be the central ones.

I checked the interval logic in [pair.cpp](unequal/pair.cpp), [slack.cpp](unequal/slack.cpp) and [tail.cpp](unequal/tail.cpp). Important implementation details are the slab boundaries for the piecewise constants, the nonnegative part in the slack interpolation, the separate curvature loss for \(xg(s)\), the positive proposal check before the direct fallback and the constant upper endpoint for \((t-B)_+\) in the quadratic comparison. The positive-part majorant allows a common price domain within each slab. The two sides of the shared endpoint \(s=50\) both give valid bounds on the actual price range. I previously replayed the saturated grid and the slack grid with the positivity check. They gave 5,673 and 2,424 leaves respectively. The [recorded replay](unequal/checks.txt) also contains the tightened slack and tail runs. I checked the replacement of \(B\) in the source, without independently rerunning the tightened variants. The common-price minimum-scale argument correctly replaces the scale only after forming a nonpositive bracket. Its upper bound also covers a row with slack by paying \(G\ge2\) per unit of slack.

## An additional restriction on a saturated all-low row

Suppose a reduced saturated optimizer has a supported all-low row with shifted multiplier \(s_0\). Then every high is a singleton. The following argument excludes \(s_0\ge2\) and constrains the remaining signed case. All shifted multipliers in this section use the convention of [counting.tex](unequal/counting.tex).

Write
\[
 Q(s)=s-2-V+\sum_j a_j W(\lambda_j,s),\qquad
 Q'(s)=1-\sum_j a_j\varphi(U(\lambda_j,s)).
\]
At the supported low row, \(Q(s_0)=Q'(s_0)=0\) by contact and cost. If \(s_0\le0\) then the low row is the origin and the total scale is one, so \(Q\) vanishes throughout \(s\le0\). Write \(c=\max(0,s_0)\).

For a high \(H\) at price \(\lambda\) put \(Z=\log H\), \(u=U(\lambda,s)\), \(v=-\log u\), \(A=H+u-s\), \(L=Z-1+2u/s\). Singleton highs have \(s>0\). We have \(\varphi(H)>\varphi(u)\). This holds immediately for \(H>e\). If \(H\le e\), switch the high to its low cost mate \(R\). The switched row is tested since the other entries cannot all vanish on a singleton high row with \(s>0\). Support implies \(\lambda\le H+R-2\), and \(R<1/H\). Hence \(s\ge(H-R)/Z>(H-1/H)/Z\), whence \(u>1/H\). This also gives the strict cost inequality. Thus \(Q'(s)=a_i(\varphi(H)-\varphi(u))>0\), so \(s>c\).

By low replacement, \(Q(s)=a_i(H-u)A\) and \(Q/Q'=A/L\). Since \(Q(c)=Q'(c)=0\),
\[
 s-\frac{A}{L}=\frac{\int_c^s z Q''(z)\,dz}{\int_c^s Q''(z)\,dz}>0 .
\]
The low-root derivatives vanish at zero for positive price and \(Q''>0\) on the positive ray. Now \(sL-A=s\log(Hu)/2\), so \(u>1/H\) and \(s>(H-1/H)/\log H>2\) on every high.

**Minimum-price lemma.** Pick the column with the smallest price. At its high,
\[
 \lambda\le s-2 .
\]
Indeed \(A/L\) is an average of \(s-z\) weighted by \(Q''(z)\) on \([c,s]\). Enlarging the interval to \([0,s]\) can only increase that average. It becomes a weighted average of the corresponding quotients for the individual \(W_j''\). Integrating by parts, each quotient is
\[
 \frac{W_j(s)-W_j(0)-sW_j'(0)}{W_j'(s)-W_j'(0)}
 =\frac{s-U_j}{1-\log U_j}.
\]
Here \(U_j=U(\lambda_j,s)\). The quotient increases in \(U_j\) since \(s>2\) and \(U_j(2-\log U_j)\le2\). The smallest price gives the largest \(U_j\), so \(A/L\le(s-u)/(1+v)\). Substituting \(s(Z+v)=2(H-u)\) gives
\[
 A(1+v)-L(s-u)=H(v-1+2u/s)=H(\lambda+2-s)/s .
\]
This proves the lemma with no sign assumption on the low multiplier.

**Exclusion of \(s_0\ge2\).** At a high row, subtract the common multiplier \(s_0\) times the cost from the squared deviations and compare with the all-low row in this same priced expression. The other entries are low, so
\[
 (H-1)^2-s_0\varphi(H)-\lambda(H-1)\ge W(\lambda,s_0)\ge0 .
\]
Consequently \(\lambda\le h(H)/(H-1)\). Expanding the first inequality also gives
 \(\lambda\le H-2-s_0(Z-1)-U_0(s_0-U_0)/H\), where \(U_0=U(\lambda,s_0)\). For \(H\ge8\) this implies \(\lambda\le H-2Z\). Since all multipliers are at least two, \(A=P/P'\le W(\lambda,2)/(1-U(\lambda,2))=:B_2(\lambda)\le\lambda\). The interval exclusion in [small.md](unequal/small.md) now applies on \([1.1,12]\).

For completeness, one cannot use the deletion increment for the saturated problem to exclude \(1<H<1.1\). Instead put \(h_0=H-1\). The ceiling \(h(H)/(H-1)\) is at most \(h_0^2/3\), by \(h''(1+t)\le2t\). The monotonicity of \(A-B_2\) proved in the small-high argument allows evaluation at \(\lambda=h_0^2/3\). Then \(s-2\le .734 h_0\) by \(h_0-\log(1+h_0)\le h_0^2/2\) and \(\log(1+h_0)\ge h_0/(1+h_0)\). Write \(z=1-u\). If \(z\le h_0/4\), the low equation gives
\[
 \lambda\le(s-2)z+\frac{s z^2}{2(1-z)}
 \le h_0^2\left(\frac{.734}{4}+\frac{2.074}{32\cdot.975}\right)<h_0^2/3 .
\]
Thus \(z>h_0/4\). The bound \(\operatorname{arctanh} t\ge t/(1-t^2/3)\) for \(0<t<1\) follows from the power series. Applying it at \(t=(H-u)/(H+u)\) gives
\[
 A=H+u-2(H-u)/\log(H/u)\ge\frac{(H-u)^2}{3(H+u)}>.248h_0^2 .
\]
For \(z_2=1-U(\lambda,2)\le\sqrt{\lambda}<.058\), the positive series in the small-high argument yields \(B_2\le2 z_2^2/(3(1-z_2))<.236h_0^2\). This is a contradiction.

It remains to consider the minimum-price high with \(H>12\). The lemma and \(A\le\lambda\) imply \(s\ge(H+u+2)/2\). The high equation and \(A\le\lambda\) also imply \(s(Z-1)\le H-u-2\). These inequalities force \(Z<3-8/(H+2)\), false already at 12 and thereafter since the derivative of \(\log H+8/(H+2)\) is \((H-2)^2/[H(H+2)^2]\). Thus a supported all-low row in an optimizer must have \(s_0<2\).

This last restriction still permits negative cost multipliers on the low row. The smaller-count exclusion above does not depend on resolving this remaining case.

## Controlling the loss from discarding two rows

The following additional estimate uses a small directed check. It applies to the case still open in the preceding section. Let row 0 be the supported low row and choose a minimum-price column with unique high on row \(a\). Write \(m_j=s_j-2\). All \(m_j>0\) except \(m_0<0\). Then
\[
 p_a m_a+p_0 m_0\ \le\
 \begin{cases}
 \dfrac18\displaystyle\sum_{j\ne0,a}\frac{p_j}{m_j}+.02p_0,&H_a<15/8,\\[6pt]
 \dfrac25\displaystyle\sum_{j\ne0,a}\frac{p_j}{m_j},&H_a\ge15/8 .
 \end{cases}
\]
This controls a contribution to the mean multiplier. Removing rows from the count need not produce a feasible law on the remaining rows.

**Exact identity.** At the chosen high write \(H=1+x,\ Z=\log H,\ s=s_a,\ \lambda=\lambda_a\). Use
\[
 d=\frac{(s-2)H+\lambda-x^2}{x},\qquad
 T(t)=W(\lambda,t)+d(1-U(\lambda,t)).
\]
The high scalar priced value with multiplier subtracted is \(\lambda+(s-2)x-x^2\). Its sum with the true low values has mean zero. Balance gives \(\sum_{j\ne a}p_j(1-U(\lambda,s_j))=p_a x\). Therefore
\[
 p_a m_a=\sum_{j\ne a}p_j T(s_j).
\]
On any other high row at \(t>2\), the decreasing quotient in the small-high argument gives \(T(t)\le (B_2(\lambda)+d)(1-U(\lambda,t))\). Also \(1-U(\lambda,t)\le\lambda/(t-2)\) by the entry equation. It suffices to bound \(\lambda(B_2+d)_+\) by \(1/8\) or \(2/5\) and to bound \(T(s_0)+s_0-2\) by .02 or zero, respectively.

**Parameter domain.** The minimum-price lemma yields \(\lambda\le2(x-Z)/(1+Z)\). We also have \(\lambda\le x^2/3\). For \(H\ge e\) this follows from \(6(x-Z)\le x^2(1+Z)\), true at \(H=e\) and increasing in margin thereafter by differentiation. For \(H\le e\) write the low cost mate as \(1-y\), so \(\lambda\le x-y\). To see \(y\ge x-x^2/3\), put \(w=x-x^2/3\) and \(D(x)=\varphi(1+x)-\varphi(1-w)\). Then \(D(0)=D'(0)=0\), and \(-\log(1-w)\ge 2w/(2-w)\) gives
\[
 (1+x)(1-w)(2-w)D''(x)
 \ge \frac{x^2}{27}(72-87x+43x^2-8x^3)>0
 \qquad (0<x\le e-1).
\]
The cubic decreases and is still positive at two.

Set \(\tau=\lambda/x^2\). The formula
\[
 d=1-H\left(1-\left(\frac2Z-\frac2x\right)\right)
       -\tau(H-Z)x/Z
\]
shows that \(d\le1\) and decreases in both variables \(x,\tau\). Indeed \(2/Z-2/x\) decreases from one by \(x^2>HZ^2\), while \(H-Z\) and \(x/Z\) increase. If \(d+\lambda\le0\), the desired bounds hold. For the low row use \(W(\lambda,s_0)\le W(\lambda,2)+2-s_0\le \lambda(1-U(\lambda,s_0))+2-s_0\). For \(H\ge50\),
\[
 (d+\lambda)/x\le 2H/(x Z)-1+2/(1+Z)<0.
\]
At \(0<x\le.011\), \(\lambda(B_2+d)_+\le \lambda(1+\lambda)<1/8\). The high-row cost and the origin of \(Q\) at the low row give \(\varphi(H)\ge\varphi(U_0)\), since every other entry has smaller cost at the larger multiplier. Thus \(z_0=1-U_0\le x\), using \(\varphi(1-x)\ge\varphi(1+x)\) for \(0<x<1\). Consequently \(T(s_0)+s_0-2\le(1+\lambda)x<.02\).

**Finite check.** The file [support-check.cpp](support-check.cpp) covers the remaining domain by closed intervals in \(x,\tau\) starting at the binary64 value nearest .01 and extending through 49 in \(x\), and from zero to an outward upper bound for \(1/3\) in \(\tau\). The split at \(x=7/8\) is exact. The two analytic end estimates overlap the finite check. A box can be pruned if its minimum price exceeds \(2(x-Z)/(1+Z)\) at its upper \(x\). When \(H<e\), the code also tests the necessary condition \(\varphi(1-x+\lambda)\ge\varphi(H)\) whenever the low argument is positive. For this test use the maximum \(x\) and minimum \(\lambda\), since the cost-mate price \(x-y\) increases with \(x\). Indeed \(y'=\log H/(-\log(1-y))<1\) by \(1-y<1/H\).

The upper endpoint of \(d\) and the upper price give the high bound by \(B_2'\ge0\). For the low bound let \(A_-\) be a lower bound for \(A=H+u-s\), obtained from the entry equation and the monotonicity of the multiplier and the low root as in the small-high calculation. The check takes the better of this direct bound and the bound \((H-u)^2/(3(H+u))\) proved above. A low root with price zero, if needed at an endpoint, is enclosed by allowing its deficit to be zero.

The function **pass** certifies a proposed \(0<z<1\) as a lower bound for \(z_0\). Define
\[
 c(z)=\frac{\lambda+2z}{-\log(1-z)},\qquad
 B(z)=\lambda/z+2-c(z)-z.
\]
The row at \(s_0\) has largest low quotient since it has smallest multiplier. Thus \(A\le W(\lambda,s_0)/z_0\). If \(B(z)<A_-\), the desired lower bound follows because \(c(z)\) decreases and the quotient increases in \(z\). The code uses the largest \(\lambda\) in this test, since \(1/z>1/(-\log(1-z))\). When \(s_0\le0\), \(z_0=1\) and every proposal in the open interval is valid.

The second sufficient rejection of \(z_0\le z\) uses high contact at the common multiplier \(s_0\). If \(\varphi(1-z)\le\varphi(H)\), the function
\[
 (H-1)^2-c\varphi(H)-\lambda(H-1)-W(\lambda,c)
\]
is nonincreasing for \(c\ge c(z)\). It must be nonnegative at \(c=s_0\), so a strictly negative value at \(c(z)\) proves \(z_0>z\). At fixed \(z\) this value decreases in \(\lambda\), since \(W(\lambda,c(z))=z B(z)\) and both \(c(z),B(z)\) increase in the price. At fixed price and \(c\) the maximum over a high interval occurs at an endpoint. Its derivative \(2(H-1)-c\log H-\lambda\) starts nonpositive at one and crosses to positive at most once above one. The code checks both endpoints. Native bisections propose the lower bounds, while only the directed comparisons certify them.

**Bounds for the remaining low error.** Put \(E=T(s_0)+s_0-2\). At \(z_0=1\) the identity \(E=\lambda+d-1\) also holds when \(s_0<0\). Otherwise
\[
 E=\lambda+d-1+(1-z_0)(s_0-d-1+z_0).
\]
With \(z\le z_0\), replace \(s_0\) by \(\min(2,c(z))\) and maximize the resulting quadratic on \(0\le1-z_0\le1-z\). Two further bounds use
\[
 E\le \lambda/z_0+(d-1)z_0,\qquad
 E\le \lambda/z_0+(d-1)z_0-(1-z_0)(z_0^2/6+\lambda/2).
\]
The first follows from \(1/[-\log(1-z_0)]\le1/z_0-1/2\), the second by subtracting an additional \(z_0/12\) on the right, valid by multiplying by the positive logarithm and comparing series coefficients. In the first two terms use the certified lower \(z\). For the extra subtraction when \(x<1\) use \(1-z_0\ge1-x\) and \(z_0^2\ge z^2\). These bounds increase with \(\lambda,d\), including the subtracted price term.

The last test splits at the binary64 value nearest .6. Above this point use the first of the two bounds. Below this point, \(v=-\log(1-z_0)<1\), and the derivative of \(T(t)+t-2\) at \(t=s_0>0\) is
\[
 U_0\left(1+v-\frac{d v^2}{\lambda+2\varphi(U_0)}\right)\ge0 .
\]
Indeed \(d\le1\) and \(2(1+v)\varphi(e^{-v})\ge v^2\) for \(0\le v\le1\). After multiplying by \(e^v\), use the cubic Taylor lower bound on \((2+2v-v^2)e^v\), leaving \(v^3(2-v-v^2)/6\ge0\). Thus the error here is bounded by the value at the lower \(z\), with \(t=c(z)\) even if this exceeds two. These tests are alternatives. Failure to certify a box leads to subdivision or an explicit error.

I ran the following command from this directory. The test passed on **16,347 closed boxes**. The largest recorded high and low bounds were below .39995 and .019998 respectively. The stronger bound on each side of the split is checked separately.

~~~sh
build=$(mktemp -d)
c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
  support-check.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$build/support-check"
"$build/support-check"
~~~

The estimate leaves a term involving the inverse multipliers of the other high rows. A further argument would have to control that term and the possible low mass to exclude all supported low rows.
