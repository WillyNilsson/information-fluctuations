# A signed multiplier comparison for 430 through 902 symbols

Here \(k=d-2,\ n=k+1,\ B=(k-1/k)/\log k,\ c=B/n\), with \(428\le k\le900\). All finite decimal constants are rational. This note extends Sections 2–5 of [the signed reduction](../extreme/reduction.tex) and supplies the estimates needed in the all-low argument. The integer called **r** in the code is \(k\) here and the interval called **k** there is \(n\).

## Result

Consider a reduced optimizer of the unrestricted order-two slope with \(n\) rare columns. Use the support, price and scale conditions of [the endpoint theorem](../low/endpoint.tex), Section 1. In particular \(\bar s=\sum p_i s_i\) is the slope, each row has at most one high, and each column has at least one. The support has at most \(n+1\) rows. The permutation witness gives \(\bar s\ge B\).

* If every row has a high, then \(\bar s=B\) and after merging copies the optimizer is the permutation profile.
* If row 0 is all-low, let \(s_0<2\) be its shifted multiplier, \(p_0\) its mass. Define \(\mathcal H\) to be the remaining rows. Then
\[
 B\ \ge\ \bar s+\alpha_{\mathcal H}(\bar s-B)
     +p_0\left(-s_0+\sum_{i\in\mathcal H}p_i R_{s_i}(s_0)\right),\qquad \alpha_{\mathcal H}\ge0,
 \tag{1}
\]
and
\[
 R_s(s_0)\ge-\eta(B-s)-C-
 \begin{cases}.28 s_0 &0<s_0<2,\\ \rho w&s_0=-w\le0 .\end{cases}
 \tag{2}
\]
The following constants suffice.

| \(k\) | \(\eta\) | \(C\) | \(\rho\) | \(\sigma\) | \(c>\) | \(f_-\) |
|---|---:|---:|---:|---:|---:|---:|
| 428–600 | .12 | .68 | .90 | 1.02 | .156 | .45 |
| 601–900 | .10 | .64 | .91 | 1.01 | .1468 | .43 |

These are high-pair and intercept bounds. Exclusion of an all-low optimum uses further estimates, including the minimum-price argument.

## The count

At price \(\lambda>0\) write \(U_t=U(\lambda,t)\) for the low root of \(2(U_t-1)-t\log U_t=\lambda\) when \(t>0\), zero otherwise. Put
\[
 z_t=1-U_t,\quad W_t=\lambda+1-t+(t-U_t)U_t .
\]
On a high row let \(H>1,\ s=2+m,\ \lambda=2(H-1)-s\log H,\ u=U_s,\ X=H-u,\ A=H+u-s\), so \(\Delta=XA>0\). The column identities are
\[
 P=\mathbb E W_t=\sum_{i\ {\rm high\ in\ column}}p_i\Delta_i,\qquad
 P'=\mathbb E z_t=\sum_{i\ {\rm high\ in\ column}}p_iX_i.
\]
Use any \(j\ge0\) fixed per column. For coefficients \(f,\alpha\) fixed per high row define
\[
 D=cX(A+j),\quad T=D/(P+jP'),\quad Y=f^2/D,\qquad
 R_s(t)=2f-s+\alpha(B-t)-Y(W_t+j z_t).
\]
Each column contributes \(c\) to \(\sum_{\mathcal H}p_iT_i\). Using \(T=2f-f^2/T+(T-f)^2/T\), discard the square and expand over the *full* partner law. Nonnegative sums \(R_s(t)+R_t(s)\) for high pairs imply (1), with \(\alpha_{\mathcal H}=\sum_{\mathcal H}p_i\alpha_i\), and also its version without a low row. We prove strict pair positivity except at \(s=t=B,\ H_s=H_t=k\). Thus in the all-high case equality forces all rows to have these parameters. The common price is \(\lambda_*=k+1/k-2\). Every low is \(1/k\). Balance gives total mass \(1/n\) in each high position, and subtracting the row costs and using \(\varphi(k)>\varphi(1/k)\) gives equal scales \(1/[(k-1)\log k]\).

## Coefficients

For \(s\ge0\), begin with \(j=5\) for \(\lambda<3\) and zero otherwise. Take
\[
 f=\begin{cases}
 .55s+.40&j=5,\ s<8,\\
 .63s+.47&j=0,\ s<7,\\
 .75s+.30&\text{otherwise if }s<12,\\
 s&s\ge12.
 \end{cases}
\]
The reference slope and a correction are
\[
 d_*=\frac{B\varphi(1/k)}{W(\lambda_*,B)},\qquad
 a(s)=d_*+\frac{70(s-B)}{10^5 B}
 \begin{cases}95&s<14,\\42&14\le s<96,\\24&96\le s<300,\\0&300\le s.\end{cases}
\]
For \(k\le600\), use \(\alpha_0=.12\) below 8 and \(a(s)\) otherwise. For \(k>600\) use \(.10\) below 12, \(.126\) on \([12,24)\) when \(k<690\) or \(.110\) there when \(k\ge690\), and \(a(s)\) from 24 on.

Use \(\alpha=\alpha_0\), except at \(j=0\) with \(24\le s\le300\) for \(k\le600\), or \(14\le s\le550\) for \(k>600\). On that set use
\[
 K(s)=C+\eta(B-s),\qquad
 \alpha=\max\{\alpha_0,[Y(\lambda+1)-(2f-s)-K(s)]/B\}.
 \tag{3}
\]
All these coefficients are between \(\eta\) and .28. The base range check uses exact constants on constant pieces, intervals elsewhere. The routine **clipCap** checks the upper bound in (3).

If there is a strictly negative high multiplier or an all-low multiplier at most zero, use a further adjustment. In the first case [the negative-axis argument](../negative-axis.md) shows that the negative high occurs in a repeated column, with one positive partner. In the second case the low row is the origin and all high columns are singletons. In both cases the scale sum is at most one, \(H\ge e\) on every high and the prices exceed .718. For the origin, the sum equals one, and switching a zero on the supported origin to \(e\) is a valid test, yielding \(\lambda\ge e-2\).

On a nonnegative high row with initial \(Y>\sigma\) put
\[
 f_0=\min(f,.72s+.30),\quad f_{\rm new}=\max(f_0,\sqrt{\sigma D}),\quad
 j_{\rm new}=\max(j,f_0^2/(c\sigma X)-A).
\]
Then \(Y_{\rm new}=\sigma=\eta+\rho\). If the column also has a negative row use this same shift on it. Replace \(\alpha\) on the adjusted positive row by the following values.

| \(k\) | \(s<12\) | \(12\le s<14\) | \(14\le s<24\) | \(s\ge24\) |
|---|---:|---:|---:|---:|
| 428–499 | .12 | .142 | .160 | .180 |
| 500–600 | .12 | .135 | .149 | .165 |
| 601–689 | .10 | .125 | .135 | .145 |
| 690–900 | .10 | .115 | .117 | .132 |

The adjustment requires \(s<240\) and \(H<800\). For \(s\ge240\) the price equation gives \(H>3.2s\) by testing at \(3.2s\), and \(\Delta=H(H-s)+u(s-u)\ge H(H-s)\) suffices. For \(s<240,\ H\ge800\) the product \(X A\) is at least \(799(800-240)\). Both bounds give \(\sigma D\ge f^2\).

## The negative high and the all-low residual

On a negative high \(s=-w\), use \(f=f_-,\ \alpha=\eta\). At every nonnegative high the tests below give
\[
 R_s(0)\ge-\eta(B-s)-C_s,\qquad
 C_s=\begin{cases}
 .10&s<12,\\
 .63\text{ or }.60&12\le s<14,\\
 C&s\ge14 ,
 \end{cases}
 \tag{4}
\]
where the two choices refer to the first and second ranges in the initial table. For this assertion at a negative partner or at the origin we have \(\lambda>.718\). At a strictly positive all-low partner, (4) uses an upper bound on the loss appropriate to the *actual* low entry before evaluating the coefficient at \(t=0\). For clarity, at \(\lambda<3\) the bound uses \(z_t\le\min(1,\sqrt{3\lambda})\), which need not hold for a hypothetical zero partner at a tiny price. The correction at \(t=s_0>0\) then costs at most \(.28s_0\). At a partner \(-w\) the loss increases by \(Yw\) and the coefficient contributes \(\alpha w\). Since \(Y\le\sigma\le\rho+\alpha\), this proves (2).

To compare a negative high against a nonnegative one, use the derivative calculation in [negative-axis.md](../negative-axis.md) at fixed high \(H\), shift and partner \(t\). The derivative in \(w\) of the negative row residual is at least \(1-f_-^2/(2e^2 c)>\rho\). At \(w=0\) that residual exceeds \(\eta(B-t)+C_t\), since
\[
 2 f_--\frac{f_-^2}{c}
 \begin{cases}
 (2e-1)/e^2 &t<12,\\
 2/(t-2)&t\ge12
 \end{cases}\ > C_t .
\]
These strict comparisons follow from the tabulated bounds on \(c\) and \(e>2.718\). This handles the mixed pair. For the self-pair the loss is at most \(2 f_-^2/(ce)\), well below \(2f_-+\eta B\). The use of a common \(j\) in the repeated column is essential to these arguments.

## Nonnegative finite pairs

The program [signed.cpp](signed.cpp) checks four parts. We give details of the changes relative to the [earlier comparison](../extreme/reduction.tex), Sections 3–5, which proves the following scalar tools. All row pairs with \(s,t\in[0,65536]\) are covered, with independent choices of the two prices subject to the stated restrictions. All rectangles sharing a jump boundary include the boundary with their own coefficients.

**Ordinary prices.** For \(\lambda\ge3\), the two formulas for the residual are the base one and
\[
 [t(2f-s)+(t-B)K(s)]/B-
 Y\left[(t/B)(\lambda+1)-t+U_t(t-U_t)\right].
\]
Where (3) is used, take the larger below \(B\) and the smaller above. On a rectangle crossing \(B\), testing both gives a lower bound. The loss upper bounds use the positive parts of the kernels. The program **reg** covers these pairs, and the same bounds are used in pairs of different types.

At a corner **peak** uses the unique maximum of \(W_t/\Delta\) for \(s,t\ge6\), bracketing the high by opposite signs of \((1-U_t)A-W_t\), as proved in [the counting comparison](../unequal/counting.tex). In all other cases **upperRatio** uses \(\Delta''_{\lambda\lambda}\ge1/2\) and decreasing second derivative of the kernel. A tangent plus one quarter of the squared displacement is a global lower bound on \(\Delta\). For \(\xi\) times this quadratic minus the kernel, its second divided difference from the point of tangency is nondecreasing. Thus an interval lower bound on that divided difference at the left endpoint and a negative discriminant prove positivity to its right. The remaining finite price intervals use numerator chords and denominator tangents, or direct interval comparisons at 3. The fallback covers the entire ray using \(\Delta\ge H(H-s)\) for \(s\ge1\) and the upper bound \(2H\max(1,t/B)\) on the kernel. For \(0<s<1\) we have \(u\le e^{-3/s}<s\), so the same denominator inequality applies there and at zero by continuity.

For fixed price the loss majorant is convex in \(t\), and its second derivative in \(s\) is at least minus itself times \(\Delta_{ss}/\Delta\). The function **loss** bounds the latter ratio times the squared width divided by eight. It uses \(\Delta_{ss}/\Delta\le1\) up to six, then the curvature estimates in the counting proof. With bound \(\epsilon<1\) and corner upper bound \(M\), the added error in bilinear interpolation is \(M\epsilon/(1-\epsilon)\). An inconclusive rectangle is subdivided.

**Central square.** The function **ends** calls **center**. At \(|p|=|s-B|\le.01,\ |q|=|t-B|\le.01\), put
\[
 D_*=s-d_* q+\frac{70}{B}(-.00115p^2+.00080q^2-.000135pq).
\]
The three-variable function \(c\Delta D_*-s^2 W_t\) and its first derivatives vanish at \((B,B,\lambda_*)\) by substitution. The test encloses its Hessian on the square with \(|\lambda-\lambda_*|\le.25\) and certifies positive definiteness by the price pivot and the two-dimensional Schur complement. It also checks the derivative bounds placing the unique price maximum in that interval. Subtracting \(D_*\) in each direction leaves a positive definite quadratic in \(p,q\). No \(B\) lies within .02 of the break at 96. The adjustment of \(f,j\) is impossible for \(H\) near \(k\): for \(|H-k|\le6\), \(H/s>5\), so \(\sigma c\Delta>s^2\).

The check verifies (3) is inactive for \(|H-k|\le6\). Outside that region the ordinary loss is bounded by the loss at one of \(k-5,k+5\) by peak monotonicity. Both values are checked below \(D_*-.01(.28-\alpha_0)\), covering the possible change through (3). A pair involving an adjusted high, regardless of location, is separately covered by the signed tests.

**Small prices.** For \(0<\lambda<3\) the program **lowcheck** tests the shift 5 against itself and ordinary partners. The high-price rectangle program **fill** uses monotone price endpoints and the equal-cost switch \(\lambda\le(H-1)^2/3,\ s>2\) below \(H=e\). The monotone endpoints for the lower bound remain valid if the derivative in \(H\) changes sign, since before the minimum all prices are nonpositive. If \(s<40\), the high is less than 200. If \(s\ge40\), \(H>2.2s\). The minimum over \(u\) of the concave product \(X(A+5)\) is bounded at interval endpoints, also using \(A>0\). In the tiny range \(1<H\le1.1\), use \(\sqrt{3\lambda}\le .8X,\ \sqrt\lambda\le .58X,\ 2<s\le2.1\), as proved by the equal-cost argument. For \(t\ge6\) the bound uses \(\lambda/X\le (H-1)/3\).

For every relevant low, \(z_t\le\sqrt{3\lambda}\) by the reverse switch, including the hypothetical low in a high position as in Section 4 of the earlier comparison. For \(t\ge2\) one has \(z_t\le\sqrt{\lambda}\). The code uses
\[
 W_t\le z_t^2+\lambda z_t,\quad
 W_t\le\lambda\ (t\ge2),\quad z_t\le\lambda/(t-2),\quad
 W_t\le\lambda^2/[2(t-2)]\ (t>2)
\]
where the last two bounds are for \(t>2\). It uses the left endpoint in the partner multiplier below 6, since both \(W_t,z_t\) decrease, and the convex upper bound \((\lambda^2/2+5\lambda)/(t-2)\) above 6. The loss is at most 9 before multiplication by \(Y\), allowing a shortcut. All these estimates give the same interpolation rule for mixed pairs with the curvature error needed only for the ordinary orientation.

**Adjusted high and intercepts.** The function **scheck** tests (4) and all pairs with at least one adjustment. The program **form** covers the entire possible adjusted range from \(H=2.718\) to 800 for \(0\le s\le240\) and \(\lambda\ge.718\). At each retained box it encloses \(X,A\), takes lower bounds on both choices in the maximum defining \(f_{\rm new}\), and upper bounds on price and \(j_{\rm new}\). The factor \(Y_{\rm new}=\sigma\) is exact. The function **adjusted** uses monotonicity of the kernel in price, shift and partner, together with the bounds \(W_t\le\lambda+1,\ z_t\le1\) and the two estimates at \(t>2\). The intercept test with ordinary clipping is automatic by (3). For a zero partner at a small price, the switch bound is used with the interpretation given after (4).

## Infinite tails

Let \(t\ge65536\) be the larger multiplier and \(0\le s\le t\). For any first multiplier \(v\ge t/20\) its high satisfies \(h=H/v>(\log H)/2\). Testing the price at \(H=4.75v\) gives \(\log H>9.65\) since \(4.75(65536/20)>15564\). For \(v\ge65536\), testing at \(5v\) gives \(\log H>12.69\). At an ordinary price use \(W\le\lambda+1\) and \(\Delta\ge H(H-v)\). With \(\ell=\log H\),
\[
 \frac{Y W}{v}\le\frac{2h-\ell}{c h(h-1)}
 \le\frac{1}{c(\ell-1.05)}
\]
by completing the square, as \(.05(\ell-1.05)>.25\). At a small price, \(W+5z\le9\), \(X\ge H-1,\ A\ge H-v\) give the same asserted bounds below. Thus the loss is at most \(.80v\), improving to \(.59v\) at \(v\ge65536\). This proves \(R_t(s)\ge.41t-.28s\), and also (4) on the tail.

For the other orientation we claim \(R_s(t)\ge .20s-.28t-3000\). The previous estimate suffices when \(s\ge t/20\). For \(12\le s\le t/20\) with no adjustment, \(H>e^2\) by testing the price there. Consequently \(\lambda\le2A,\ \lambda\le2X\). The loss at the large partner is at most
\[
 \frac{s^2(\lambda^2/2+j\lambda)}{cX(A+j)(t-2)}
 \le\frac{2s^2}{c(t-2)}<.69s.
\]
At \(s<12\), \(f\le12\). For an ordinary price, \(H\ge2.5,\ H>1.4s\), giving loss at most \(2(12)^2/[.1468(2.5)(1-1/1.4)]<2750\). For a small price use \(A+j>5,\ \lambda\le2X,\ \lambda<3\) in the preceding fraction with \(f^2\) in place of \(s^2\), giving loss less than one. In the adjusted case \(s\le240,\ \lambda<1600,\ j_{\rm new}\lambda\le8000+2(240)^2/c\). Hence the loss is below \(1.02(1600^2/2+8000+2(240)^2/.1468)/(65536-2)<33\). These estimates prove the claim. Adding both orientations gives at least \(.05t-3000>0\).

## Arithmetic and reproduction

The default [replay](replay.sh) encloses each elementary binary64 operation by its adjacent representable numbers under round-to-nearest, with subnormals, fast math disabled and contraction disabled. The program checks the mode, layout and gradual underflow. MPFR evaluates logarithms with directed rounding. All native root and peak proposals require certified enclosures before use. Square root proposals are tested by directed squaring. For \(\lambda\ge3\) the low fixed point has Lipschitz constant at most \(2/(3e)<1/3\), so 1.5 times the residual suffices. For arbitrary positive prices, iteration of the increasing map from 0 and 1 encloses the root.

For speed **ex_one** encloses \(\exp(-z)\) by a short Taylor calculation. Above 40 the interval \([0,2^{-57}]\) suffices. Below zero use MPFR. Otherwise choose a checked integer \(0\le m\le58\) and compute \(r=m\log 2-z\) to \(|r|<.35\). The hexadecimal constant for \(\log 2\) is within \(2^{-53}\), as follows, for example, by 19 terms of \(2\operatorname{atanh}(1/3)\) and its geometric tail. The two rounded operations give total reduction error below \(2^{-45}\). In the degree 14 Horner recurrence \(p\gets1+pr/i\), each intermediate has magnitude at most 2. Each step adds less than \(2^{-49}\) absolute error at fixed computed \(r\), with previous errors multiplied by at most .35. The Taylor remainder is at most \(2(.35)^{15}/15!\). Including the change of argument with derivative less than 2, the error is below \(2^{-43}\). Padding by \(2^{-42}\) covers this and the final additions. The binary rescaling is exact. The optional **--mpfr** mode replaces this enclosure and all elementary directed operations by MPFR.

From this folder with C++17, pkg-config, MPFR and GMP, use

~~~sh
sh replay.sh > signed.log
sh replay.sh 428
sh replay.sh 601 610
sh replay.sh --mpfr 900
~~~

The first command covers all 473 integers. One argument selects one integer and two select a closed range. The [full log](signed.log) reports counts for the clipping, ordinary, small-price and adjusted tests, followed by diagnostic lower bounds for the corresponding checks. The clipped-coefficient cap is checked separately from the reported central margin. Small positive lower bounds away from the center are expected because the exact equality at the center is isolated by a local Hessian proof. The code, estimates and variational conditions are outside Lean.
