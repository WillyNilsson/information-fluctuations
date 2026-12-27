# An interval comparison from 428 to 22,027 columns

The parameter here is \(k=d-2\). This fills the range between the five endpoint dimensions and the large-alphabet estimate. The scalar estimate is also useful on a subset of the high rows of a saturated optimum. All logarithms are natural. Finite decimals in formulas denote rationals.

## Statement

For each closed integer band in [the table](bands.tsv), read the entries as
\[
  k_{\rm first},\quad k_{\rm last},\quad 10^4\theta,\quad
  10^4\rho,\quad 10^3 A,\quad 10^3 \tau.
\]
Throughout the band put
\[
 L=\log k,\qquad b=b(k)=(k-1/k-\theta)/L-2,\qquad c=b/k.
\]
Use the definitions of the low maximum \(W_t\), high \(H\), multiplier \(s\), price \(\lambda\), and \(\Delta\) in [the shifted comparison](shifted.pdf). For \(s,t\ge6\) let
\[
 x=s-2,\quad y=t-2,\quad p=b/x,\quad
 F(s,t)=\frac{x}{c\Delta}
 \left[W_2-b\frac{W_2-W_t}{y}+.24{\bf1}_{s<50}\right].
\]
The price may be chosen separately for each first argument. Require \(\lambda\ge3\). Define
\[
 \ell(s)=\max\left(0,\frac{1.3}{x^2}-.00025,\quad
 \frac{.16}{L}(A-p)_+^2,\quad
 \frac{.1}{L}{\bf1}_{p\ge2},\quad
 .004(p-\tau){\bf1}_{k_{\rm first}<700}\right).
\]
Write \(J(s,t)=1\) if the first endpoint of the band is below 600 and one argument is in \([8,20]\) while the other is in \([50,100]\). Otherwise set \(J=0\).

**Lemma.** There is an explicit nonnegative function \(g\) for which
\[
 F(s,t)+F(t,s)<2+g(s)(b/y-1)+g(t)(b/x-1)-\ell(s)-\ell(t)-.12J(s,t).
 \tag{1}
\]
At either endpoint shared by two bands either set of parameters works.

**Consequence.** The unconditional bound
\[
  2+R(k)<B_{k+1}-\theta/L
\]
holds on every band. Indeed Sections 2–3 of [the exact relaxed calculation](../uniform-small/relaxation.md) give \(s>6,\lambda>3\) at every high of a relaxed optimizer, irrespective of how often the column repeats or whether slack was assumed. The numerical range restriction on the remainder of that calculation is unnecessary here. Every other row has \(s=2\). Set \(v=R(k)\). If \(v\ge b\), average (1) with weights \(\pi_i\) proportional to high-row mass times \(x_i\), exactly as in Section 5 of that calculation. The \(g\) terms have nonpositive average since \(\mathbb E_\pi (b/x)\le1\). The extra .24 and the penalties may be discarded here. Strictness of (1) would give \(b>v\), a contradiction. On any saturated maximizing law, deleting any one of the \(k+1\) columns leaves a relaxed feasible law. Consequently every column contributes more than \(\theta/L\) in gain, using the permutation witness.

## Definition of the coefficients

Start at the left endpoint of each band and advance from \(n\) to \(m=\min(k_{\rm last},n+\lfloor\rho n\rfloor)\) until reaching its end. At node \(n\), the function \((\log n)g_n(s)\) is zero through \(x=\lceil T_1 b(n)\rceil\), then piecewise affine in \(x\) through knots \(\lceil T_i b(n)\rceil\), constant thereafter. Its values are
\[
\begin{array}{c|rrrrrrr}
 T_i & T_1 & 1.60 & 2.20 & 2.90 & 4.40 &7.30&10.35\\
 (\log n)g_n&0&g_2&.175&.361&.695&.925&1
\end{array}
\]
where \((T_1,g_2)\) is \((1.26,.05),(1.15,.104),(1.08,.122),(1.03,.123)\) according as \(k_{\rm first}\) lies below 700, from 700 to 1599, from 1600 to 3999, or above. The implementation uses ceilings of directed upper bounds. Even if a knot landed exactly at an integer, using the next integer consistently would be harmless. Monotonicity of the knots is checked below. For fixed \(s\) interpolate \(g_n(s)\) linearly in \(k\) between successive nodes of this band.

## Comparison between nodes

On every band \(b\) is increasing and concave. Write \(w=1-(2L+\theta)/k-1/k^2\), so \(q=k/b=L/w\). We have \(w>.97,\ w'>0,\ w''<0\), and
\[
 q''\ge-\frac1{k^2 w}-\frac{2w'}{k w^2}>-\frac{1.12}{k^2}.
\]
Indeed \(k w'\le(2L-1.5)/k+2/k^2\), decreasing from 428. Consequently \(q(k)\) is bounded above by the interpolation of \(q^+(n)=q(n)+.14\rho^2\), by the usual second derivative bound on a chord of width at most \(\rho n\). At each node use
\[
 b^+=n/q^+,\qquad c^+=1/q^+,
\]
in the kernel and the two terms with \(g\) in (1). Superscript \(+\) indicates the upper bound on the reciprocal of \(c\), so \(b^+\le b(n)\).

For fixed \(s,t,\lambda\) the directed term is
\[
 \frac{x}{\Delta}
 \left[q(k)(W_2+.24{\bf1}_{s<50})-k(W_2-W_t)/y\right].
\]
Since \(W_2\ge0\), it is at most the interpolation of the node terms. The correction \(g(s)(b/y-1)\) is bounded **below** by its interpolated node values with \(b^+\). Indeed \(g_n(s)\) is nonincreasing at fixed \(s\), whereas \(b(n)\) is increasing. The product of their linear interpolants dominates the interpolant of their products. Use concavity of \(b\) and nonnegativity of \(g\).

The node penalty is computed at the ordinary \(b(n)\), with two strengthenings. Replace \(p\) by \(1.001p\) in the affine term and use the indicator through \(x=\lceil .54 b(n)\rceil\). For the affine term, differentiation gives
\[
 b''=-\frac{2}{k^3L}-\frac{2(1+k^{-2})}{kL^2}
       +\frac{(k-1/k-\theta)(L+2)}{k^2 L^3}>-.06/k.
\]
Thus the upward chord error is at most \(.06\rho^2 n/8<.001 b(n)\), since \(\rho\le .045\) and \(b>.096 k\).
For the indicator note that \(b(k)/k=w/L\) decreases since \(kw'L<w\). Therefore \(p\ge2\) implies \(x\le .5225 b(n)\) at the left endpoint's scale. Both node indicators then apply, and \(1/L\) is convex. The quadratic term is convex as a function of \(k\), being a product of two nonnegative decreasing convex functions. The maximum of the component interpolants is bounded by the interpolation of the maxima. Each node therefore pays enough penalty in (1). The extra \(J\) is fixed on each band.

## The node test

[band.cpp](band.cpp) adapts the price proof in Sections 6–8 of the counting note. At a node write \(B'=b^++2\). Multiply (1) by \(xy\). For each price, the first numerator apart from \(x^2/c^+\) is bounded by
\[
 (t-B')(\lambda-1)+b^+ W_t+
 \epsilon(t-B')_+ +.24 y{\bf1}_{s<50}.
\]
Here \(\epsilon=.20\) on the first-price interval starting at 3 and \(2^{-40}\) on the one starting at 100. This uses the low-root error estimate from the counting note. The majorant, with its positive part taken, is convex in \(t\). On each slab the price domain can be enlarged to all \(\lambda\ge3\) for the majorant. The code checks the full price ray using the same quadratic lower support for \(\Delta\), monotone divided difference of the numerator and left remainder test. If the boundary at three suggests a larger bound, that number is used only as a proposal. A separate direct test then verifies the whole ray. The tail of that test uses the upper bound \(y\lambda\) on the majorant, since \(W_t\le\lambda-1\) and \(.24+\epsilon<1\).

Here is why the restriction to prices at least 100 in the small-error estimate causes no loss when \(s\ge50\). For \(y\le b^+\) replacing \(W_2\) by \(\lambda-1\) gives an upper bound at every price in question. For \(y>b^+\) and \(3\le\lambda<100\), put \(J_0=(1-b^+/y)W_2+(b^+/y)W_t\). This convex function of price vanishes at zero and satisfies \(J_0\le\lambda J_0'\). The high satisfies \(H>s+\lambda\), since \(2s+\lambda-2-s\log(s+\lambda)\) decreases in \(s\), increases in \(\lambda\) and is negative at \((50,100)\). Thus \(\Delta'/\Delta=1/(H+u-s)<1/\lambda\). This proves \(J_0/\Delta\) increases to price 100, a price already covered by the majorant. This argument applies separately at each node, after interpolation in \(k\), and before interpolation on the \(s,t\) grid. The [independent audit](../uniform-audit/audit.md) supplies the same argument and checks the monotonicity of the rounded knots.

In the \(s\) variable the same second derivative interpolation error applies. The two interpolation corrections for \(g\) use the monotonicity on each knot interval and the exact quadratic interpolation error. On slabs of constant indicator, \(x\ell(s)\) is a maximum of convex functions, including a positive part squared divided by \(x\). Thus the penalties require no additional interpolation corrections. Both sides of every jump are tested.

For \(t\ge524288\) put \(z=H/t\) for the corresponding first high. Then \(z>\log H/2\), so \(\log H>\log t+\log((\log t)/2)>15\). As in the shifted comparison this gives \(F(t,s)<1/(13.8c^+)\). For \(6\le s\le524288\), putting \(z=H/s>1\) bounds the opposite term by
\[
 \frac{1-2/s}{c^+}\frac{2z-\log(sz)-2/s}{z(z-1)}\le
 \frac{1-2/s}{c^+z_*}.
\]
The maximizer solves \(z_*=\log s-1+2/s+\log z_*\) on \(z_*>1\), by differentiation. Fourteen iterations from 1 at the lower \(s\) endpoint bound \(z_*\) from below. The one-dimensional test uses \(g(t)=1/\log n\), \(b^+/y-1\ge-1\) and \(\ell(t)\le .16/\log n\). It also checks the case with both arguments beyond the tail.

The compiler options prohibit fast-math and floating-point contraction. Ordinary machine operations choose proposal points and subdivisions only. Directed MPFR operations certify the inequalities. In the program the price variables are \(s,t\) themselves and the knots therefore have two added to them.

## Replay

Run the following inside this folder.

~~~sh
python3 -B bands.py > bands.log
python3 -B ../uniform-audit/nodes.py
~~~

The [log](bands.log) records all 170 endpoint uses in 20 bands, including the shared endpoints. The margins apply to the individual certificate inequalities. This numerical component is separate from Lean.
