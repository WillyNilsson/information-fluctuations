# Excluding every-row-high saturation for 9 through 221 symbols

**Theorem.** For \(7\le k=d-2\le219\), a reduced optimizer in the order-two limiting problem with \(n=k+1\) rare columns cannot have a high on every supported row. A high is an entry above one. The proof allows a repeated column and a negative shifted multiplier. It is a directed numerical proof, outside Lean.

We use the equal-scale witness from [the relaxed theorem](../uniform-small/relaxation.md). Let \(K\) be the lower integer endpoint for \(E_k\) in [its log](../uniform-small/all.log), divided by \(10^9\). The slack row can be split using the spare coordinate, so the slope \(\bar s\) of an unrestricted optimizer is at least \(K\). Put \(c=K/n\). Notice the change of index from [skew.md](skew.md), which used the number of rare columns as its dimension variable.

## 1. Count and comparison

Use the compatible support and multiplier identities as in [the signed comparison](../uniform-signed/comparison.md). Every supported row then has one high. A column can have two highs, but only one such column is possible. In particular a negative shifted multiplier can occur only on a repeated high, with positive companion, and implies \(H\ge e\) on every row and \(\lambda\ge e-2\) in every column by [the negative-axis argument](../negative-axis.md).

On the first row write \(s\) for the shifted multiplier and \(H>1\) for its high. At the column price
\[
 \lambda=2(H-1)-s\log H>0
\]
write \(U_t\) for the low root in \((0,1)\) of the analogous equation at multiplier \(t>0\), zero for \(t\le0\), and set
\[
 z_t=1-U_t,\quad W_t=\lambda+(2-t)z_t-z_t^2,\quad
 u=U_s,\quad X=H-u,\quad A=H+u-s,\quad\Delta=XA .
\]
Choose \(j=4\) for \(\lambda\le6\) in \(7\le k\le100\), and \(j=8\) for \(\lambda\le12\) in \(101\le k\le219\). Above the respective price threshold take \(j=0\). This choice is common to the column, including repetitions.

Let \(D=c(\Delta+jX)>0,\ J_t=W_t+j z_t,\ T_s=D/\mathbb E_t J_t\), with an independent partner drawn from the row distribution. The balance and gap identities give \(\mathbb E_s T_s=nc=K\) since the denominator is the sum of the \(p_i D_i/c\) over highs in the column. With row-dependent \(f,\alpha\ge0\), set \(d_s=f^2/D\) and
\[
 R_s(t)=2f-s+\alpha(K-t)-d_s J_t .
\]
The tangent bound \(T_s\ge2f-f^2/T_s\) gives
\[
 K\ge\bar s+(\mathbb E\alpha)(\bar s-K)+\mathbb E_{s,t}R_s(t).
\]

We exhibit piecewise affine functions \(P,\beta\) and prove on every ordered pair that
\[
 R_s(t)>P(s)-P(t)+\beta(s)(K-t_+)-\beta(t)(K-s_+),
 \qquad t_+=\max(t,0).
 \tag{1}
\]
The right side averages to zero by antisymmetry, a contradiction. This is the entire use of the witness lower bound.

[finite-nodes.txt](finite-nodes.txt) records proposals at eleven dimensions, found by numerical linear optimization on pressure samples. [build-finite.py](build-finite.py) interpolates the proposals. Neither the search nor the interpolation between dimensions is used as a proof step. [finite.cpp](finite.cpp) reads the results as candidate data and verifies each integer separately. A header holds \(k,10^9 K\), the number of knots and a scaled tail slope. Subsequent lines hold scaled triples for argument, \(P,\beta\). The three entries and slope define the actual dyadic numbers returned by **raw** in the program, whereas \(K\) uses the exact rational with denominator \(10^9\) cross-checked against the witness log.

Write \(M\) for the final knot, \(\theta\) for the tail slope, \(\rho=.85,\ b_* =.15001\). Extend the potentials outside \([0,M]\) by
\[
 P(-v)=P(0)+\rho v,\quad \beta(-v)=0\quad(v\ge0),\qquad
 P(t)=P(M)+\theta(t-M),\quad\beta(t)=\beta(M)\quad(t\ge M).
\]
The checked bounds are \(120\le M<1310,\ 0<\theta<1.7,\ 3.9\le K<41,\ c>.18\), and on \([0,M]\)
\[
 P(0)\le2.01,\qquad -1.11\le P\le\theta M+.0001,\qquad 0\le\beta\le b_* .
\]

On nonnegative partners (1) is equivalent to positivity of
\[
 F(t)=2f-s-P(s)+P(t)+(K-s_+)\beta(t)
              +a(K-t)-d_s J_t,\qquad a=\alpha-\beta(s).
 \tag{2}
\]
We take \(-\beta(s)\le a\le\theta\), so positivity at \(M\) implies positivity thereafter by monotonicity of \(J_t\). In the presence of a negative partner we also ensure \(d_s\le\alpha+\rho\), except in a direct tail estimate. Therefore the residual at \(-v\) gains \((\alpha+\rho-d_s)v\ge0\) relative to zero. This applies also to the negative first row. The cases where testing at zero uses an actual cost-mate restriction are detailed below.

## 2. Infinite tails

If \(s=-v\le-24\), then \(H\ge e,\ u=0,\ \lambda=2(H-1)+v\log H,\ j=0\). Use \(f=.5,\alpha=0\). For \(t\ge0\), and also at the only negative partner \(t=s\), we have
\[
 d_s J_t\le \frac{.25}c\frac{2H+v(1+\log H)}{H(H+v)}\le \frac{.5}{ec}<1.03.
\]
Thus (2) is positive since \(1+.15v-1.03-2.01-1.11>0\). For \(t=s\) the right side of (1) is zero and the direct estimate suffices.

Suppose \(s\ge M\). Let \(b=H/s>1\), so \(2b>\log(sb)\). Take \(h>1\) a lower bound for the larger root of \(h_0-\log h_0=\log M-1\), and \(b_0>1\) a lower bound for the larger root of \(2b=\log(Mb)\). The program iterates the increasing fixed-point maps from one, rounding downward. Put
\[
 g_0=c h,\qquad
 g=\min\{g_0,\sqrt{\rho c b(b-1)}\},\qquad f=sg,\quad a=0.
\]
Then \(d_s\le\rho\) since \(\Delta\ge H(H-s)\) here. Put \(v_*=\theta+b_*+1.12/M\). The checks in the program give
\[
 g_0-1>v_*,\qquad 2\min\{g_0,\sqrt{\rho c b_0(b_0-1)}\}-1>v_*+21/M.
\]
It suffices that \(2g-1-d_s J_0/s>v_*\), which proves (2) even after the potential and skew terms. This is immediate when \(j>0\), since \(J_0\le21\). For \(j=0\), use
\[
 \frac{\lambda+1}{s}\le 2b-\log(Mb),\qquad
 \frac{2b-\log(Mb)}{c b(b-1)}\le\frac1{c h_0}.
\]
The second inequality follows by differentiation as in [dual.md](dual.md). This proves the claim at \(g=g_0\). For the clipped range the required lower bound is
\[
 2\sqrt{\rho c b(b-1)}-1-\rho(2b-\log(Mb)).
\]
Its derivative has the sign of \(\sqrt{\rho c\, b/(b-1)}-\rho\). Hence its minimum on the interval from \(b_0\) to the clipping threshold is at an endpoint. At \(b_0\) the term \(2b_0-\log(M b_0)\) is nonpositive. At the clipping threshold the preceding maximum calculation still applies.

For \(-24\le s\le M,\ \lambda\ge262144\), the price equation gives \(H>65536\), even allowing \(s=-24\). Take \(a=0,\ f=(1+\theta+b_*)M+5<3740\). Then \(j=0,\ X\ge H-1,\ A\ge H-M,\ d_s<.85\), and \(J_0\le2H+24\log H<2.01H\), so \(d_s J_0<f\). Substitution into (2) proves strict positivity.

## 3. Price, multiplier and partner interpolation

We explain the compact verifier for \(2^{-14}\le\lambda\le262144\). Each first-row box consists of an interval in \(s\) lying in one affine piece of \(P,\beta,s_+\), and a price interval on one side of the shift threshold. The high and low are monotone in \(s\), and respectively increasing and decreasing in price, by implicit differentiation. Infeasible parts may be included in the box. In particular every high at \(1<H<e\) must have \(s>2\) by the equal-cost switch. For \(H=1+x<e\) with low cost mate \(1-y\), we have \(\lambda\le x-y\le x^2/3\), and \(x-y\) increases with \(x\), as proved in [the support audit](../support-audit.md). These tests can use the largest high and lowest price for pruning.

### Partner mesh

For \(j=0\) the partner knots of \(P,\beta\) suffice since \(W_t\) is convex in \(t\). For \(j>0\) we insert all multiples of \(1/16\) through 8. In boxes with prices at most \(1/8\) we further insert multiples of \(1/64\) from \(1.5\) to \(2.25\). At small prices the switch test of [ten.md](ten.md) provides a common upper bound \(Z\) on \(z_t\) at relevant partners, including hypothetical lows. The test verifies both \(Z^2\ge\lambda_{\rm hi}\) and \(\varphi(1-Z)>\varphi(1+Z+\lambda_{\rm hi})\) when using \(Z<1\). In that event we can start the mesh at a lower bound for
\[
  t_{\min}=\frac{\lambda_{\rm lo}+2Z}{-\log(1-Z)} ,
\]
since \((\lambda+2z)/[-\log(1-z)]\) decreases with \(z\). Insert this starting point and retain all subsequent knots. At \(\lambda\ge e-2\) the strict switch test for \(Z<1\) is impossible, so the mesh retains zero as required whenever a negative row occurs.

The additional interpolation error is controlled uniformly by
\[
 (U_t)_{tt}=-z_t''\le1,\qquad
 (U_t)_{tt}\le0\quad\text{if }2t\ge\lambda+4.
 \tag{3}
\]
Indeed, put \(v=U_t,\ w=-\log v\) at \(t>0\). The derivative in question equals
\[
 \frac{v w[(w-2)t+4v]}{(t-2v)^3}.
\]
This gives the second sign since \(tw=\lambda+2-2v\). At fixed \(w\) the positive part decreases in \(t\), and \(t\ge2(1-v)/w\). Substituting this lower bound gives
\[
 \frac{v w^3 J}{4D_1^3},\qquad
 J=(1+v)w-2(1-v),\quad D_1=1-(1+w)v.
\]
For \(w\le1/16\) use \(D_1\ge v w^2/2,\ J\le w^3/6\) by integration. Above 20 use \(D_1>.99,\ J\le2w\) and decreasing \(w^4 e^{-w}\). In between the program uses intervals with endpoint ratio approximately 1.01, bounding \(v,D_1\) at the left endpoint and \(w,J\) at the right. This proves (3), with interpolation continuing to \(t=0\) by continuity.

Consequently \(J_t\) lies below its chord plus \(j\,(\text{width})^2/8\) on a mesh interval. The error can be omitted beyond 8, or beyond \(2.125\) in the small-price mesh. The endpoint additions in the code are the squared mesh step, using the larger step at the left transition \(1.5\). They cover the error on each interval still requiring it, since \(j\le8\). The partner interpolation on an affine potential interval therefore uses just the two enlarged endpoint upper bounds.

At each retained partner knot \(t\), make this bound affine in price on the box. Use a chord for \(W_t\) since it is convex in price and a tangent at the price midpoint for \(z_t\) since it is concave in price. The slope of the latter is \(U_t/(t-2U_t)\), with zero slope for \(t=0\). The program stores upper values \(J_{t,0},J_{t,1}\) at both prices, including the partner interpolation addition. Their linear interpolation gives the required upper bound.

### Denominator

The code computes four lower values \(D_{ij}\), indexed by multiplier and price endpoints respectively, such that their bilinear interpolant is positive and at most \(D\) on an accepted box. First \(\Delta\) is jointly convex. Its derivatives are
\[
 \Delta_s=\varphi(H)-\varphi(u),\qquad \Delta_\lambda=X .
\]
Indeed its Hessian is the sum of the outer products of \((\log H,1)\) and \((\log u,1)\) with themselves, respectively weighted by \(1/(2-s/H)\) and \(u/(s-2u)\). Omit the low term at \(s\le0\), where \(u=0\), and use continuity at zero. Thus its bivariate tangent at the box midpoint is a lower bound.

For \(j>0\) also bound \(X=H-u\) below. At each price endpoint use a lower tangent to \(H\) in \(s\) at the midpoint. The second derivative has the sign of \(2(2H-s)-s\log H>0\), since \(s\log H<2(H-1)\) and \(s<H+1\). For \(u\) use the upper tangent with a quadratic addition \((s-s_{\rm mid})^2/2\) by (3), replaced by its chord. On the nonpositive side simply use \(u=0\). At fixed \(s\ge0\), \(X\) is concave in \(\lambda\), since \(H_{\lambda\lambda}=-s/[H^2(2-s/H)^3]\le0\) and \(u\) is convex in \(\lambda\). Thus the endpoints interpolate into a lower bound. On a nonpositive multiplier box \(H_{\lambda\lambda}\le1/27\) by maximizing \(v/(2+v)^3\) at \(v=1\). Subtracting the squared price width divided by 216 at both endpoints covers the chord error there as well.

### From the corners to the box

For a fixed multiplier endpoint \(s_i\), propose a common \(f_i\ge0\) at both prices. At each price endpoint seek a possibly different \(a_{ij}\in[-\beta(s_i),\theta]\) for which all inequalities (2) hold at the partner knots, using \(d_{ij}=f_i^2/D_{ij}\) and \(J_{t,j}\). Also require \(d_{ij}\le a_{ij}+\beta(s_i)+\rho\) if the box can meet \(H\ge e,\lambda\ge e-2\). The test uses the upper endpoints of \(H,\lambda\) and the slightly weaker price cutoff .718 for this trigger.

At an intermediate price with ordinary interpolation weights \(\mu_j\), use \(f_i\) unchanged and interpolate \(a_{ij}\) with weights
\[
 \frac{\mu_j D_{ij}}{\sum_\ell\mu_\ell D_{i\ell}} .
\]
This handles the affine numerator over affine denominator exactly, including the optional signed bound. Now hold price fixed and interpolate \(f_i,a_i\) linearly between multiplier endpoints. All terms besides the loss in (2) are affine in this step. The function \(f^2/D\) is jointly convex in \(f,D>0\), so positivity and the optional bound persist. Replacing the lower denominator by the true one can only help.

The native arithmetic in **corner** only proposes \(f\). It eliminates \(a\) between endpoints of its allowed interval and pairs of partners lying on opposite sides of \(K\), giving quadratic restrictions on \(f\). The proposal is checked independently by directed arithmetic. Start with the coefficient bounds, then intersect them with the open half-lines from (2) at each knot according to the sign of \(K-t\). If its enclosure contains zero, check (2) on the entire current coefficient interval. A strictly positive remaining width suffices. Failure to verify either multiplier endpoint causes subdivision.

## 4. Prices near zero

It remains to cover \(0<\lambda\le2^{-14}\). We have \(s>2\), since a high at \(s\le2\) must be at least \(e\) and has price at least \(2(e-2)\). Put \(x=H-1,\ y=1-u,\ Z=\sqrt{3\lambda}\le.01354\). Relevant partners satisfy \(z_t\le Z\) and hence \(t\ge 2(1-Z)>1.97\) by the low equation. There is no negative partner. We have
\[
 X\ge x\ge s-2,\qquad Z/X\le .754.
\]
The latter inequality is immediate at \(x\ge1/32\). Otherwise put \(v=\lambda/x^2\le1/3\), so \(s-2\le(1-v)x\) by \(2x/\log(1+x)\le2+x\). If \(y<.98v x\), then \(s/(2u)\le1.04\) and the low equation yields
\[
 v\le(1-v)y/x+1.04(y/x)^2<v ,
\]
a contradiction. Thus \(Z/X\le\sqrt{3v}/(1+.98v)<.754\).

Use \(W=Z(Z+\lambda)\), which dominates \(W_t\) by \(W_t=z_t(z_t+\lambda)-t\varphi(1-z_t)\). Hence
\[
 \frac{J_t}{X(A+j)}\le
 \frac{W+j Z}{X(A+j)}
 \le C(s)=\min(.76,.014/(s-2)).
\]
For \(t>2\), use \(z_t\le\lambda/(t-2)\) and \(W_t\le\lambda^2/[2(t-2)]\) from [dual.md](dual.md). Since \(\lambda/Z=\sqrt{\lambda/3}<.0046\), we have the second bound \(.0046 C(s)/(t-2)\) on the same ratio.

On each multiplier interval use the upper bound on \(C(s)\) from its left endpoint, with .76 at two. Use the same coefficient verifier with denominator \(c\), the new numerator bound through the binary64 value nearest \(2.005\), and \(.005C/(t-2)\) at later partner knots. Insert this transition, the start near \(1.97\) and 2 as knots. By convexity of \(1/(t-2)\) the upper bounds interpolate correctly above the transition, since \(.0046/(t-2)<1\) already there. Ordinary affine interpolation suffices in the first multiplier. This proves (1) on the final price range.

## 5. Arithmetic and replay

The proof checker includes [regular.cpp](regular.cpp) with its main routine suppressed, for interval operations from [interval.hpp](../uniform-small/interval.hpp). The replay uses IEEE binary64 with gradual underflow, round to nearest, no floating contraction and no fast math. The elementary interval operations round outward by adjacent binary64 numbers, with directed MPFR for logarithms and exponentials. A full MPFR build is available with the preprocessor definition FULL_MPFR. High-root brackets above one and low-root brackets below one require directed residual signs. For an extremely small low root the universal interval \([0,e^{-\lambda/s}]\) is allowed. All sign tests used for the proof, interpolation and pruning are independent of the unverified search arithmetic.

Run from this directory, supplying the MPFR and GMP include and library paths if needed.

~~~sh
python3 -B build-finite.py > /tmp/finite-proposals.txt
c++ -O3 -std=c++17 -ffp-contract=off finite.cpp -lmpfr -lgmp -o /tmp/high-finite
/tmp/high-finite /tmp/finite-proposals.txt ../uniform-small/all.log
~~~

The fast run here verified 213 integers with 549,763 accepted or pruned boxes in 672,803 tests. This theorem handles the all-high support pattern. The case with a supported all-low row requires a separate estimate.
