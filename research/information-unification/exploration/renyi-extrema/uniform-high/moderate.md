# A weighted comparison with one designated minimum

**Theorem.** For \(7\le k=d-2\le49\), a reduced saturated optimizer in \(n=k+1\) columns with an all-low row cannot have shifted multiplier \(1\le\sigma\le1.4\) on that row.

We continue [the conditional proof](conditional.md). The count now puts a smaller coefficient on a minimum-price column. We first prove the restrictions on that column used in the test. The numerical comparison is outside Lean.

## 1. Conditional count

Use \(K,c,p,x,U,r,B\) and the pressure inequality (1) of [conditional.md](conditional.md), now with \(b=\sigma\), \(v=0\). Thus
\[
 c=K/n,\quad x=p/(1-p)\le e-1,\quad U=x(K-\sigma),\quad
 r=U/K,\quad B=K+U,\qquad \mathbb E_H s\ge B.
\]
Write \(p_i\) for the unconditional mass of a particular high row. The [support argument](../support-audit.md) gives one high on each such row and one per column. Select one least-price column, breaking ties arbitrarily. With \(0\le\delta<.10\), replace \(c\) in \(D=c(\Delta+jX)\) by
\[
 c_i=\begin{cases}
 c-\delta &\text{for the selected column},\\
 c+\delta/k &\text{otherwise}.
 \end{cases}
\]
Then \(T_s=c_i/p_i\) and \(\mathbb E_H T_s=K/(1-p)\) as before. We use \(\delta\) from a table checked independently for each integer. In the compact comparison a box that could contain a selected column uses \(c-\delta\) for every row in that box. Lowering the denominator can only increase the loss used in the comparison. The shift is \(j=4\) through price six, zero above.

The unconditional slope satisfies
\[
 \bar s\le n^2/\varphi(n+1)<3K,
 \qquad \mu=\mathbb E_H s\le 3K(1+x).
\]
The first bound is the Jensen estimate in [the support argument](../support-audit.md). On a row its reward is at most \(g(Y)=(Y-1)^2/\varphi(Y)\), where \(Y\) is the largest ratio or one, whichever is larger. The function \(g\) is increasing and concave on that ray and \(\mathbb E Y\le n+1\). The second inequality for \(\bar s\) is checked in **verifyTail**.

## 2. Initial floors

By the low switch in Section 2 of [conditional.md](conditional.md), prices are greater than the binary64 constant representing .2. This is checked at that price by **lowInputs**. For a price interval ending below .6 the program applies the same switch to raise the lower bound on \(\sigma\), using the upper price endpoint. It also narrows the upper bound by
\[
 \sigma\le K(1-r/1.719)
\]
from \(x\le e-1<1.719\). The initial mass interval goes from zero through an upper rounding of \(1.72(1-1/K)\). The upper endpoint for \(\sigma\) starts at the binary64 number representing 1.4000001.

Every high has \(s\) strictly above the first knot, the dyadic returned by **raw** at \(2400000000\). For \(H\ge e\) this follows from \(\lambda\le H-2\), giving \(s\ge H/\log H\ge e\). If \(H<e\), let \(y\) be the deficit of its equal-cost low mate. Then \(\lambda\le H-1-y\), increasing in its upper bound with \(H\). At \(H=1.86\) the upper bound is below .2 and \(y>.65\), by the two directed cost checks. Consequently \(H>1.86\) and
\[
 s\ge (H-1+y)/\log H\ge (1.86-1+.65)/\log(1.86).
\]
For the monotonicity in this step put \(w=-\log(1-y)\). Differentiating with \(y'=\log H/w\) reduces it to
\(H\log^2 H\ge (1-y)w^2\).
Indeed \(\varphi(H)=\int_0^{\log H}t e^t\,dt\le H\log^2 H/2\), while \(\varphi(1-y)=\int_0^w t e^{-t}\,dt\ge (1-y)w^2/2\).

## 3. Excluding the current row in the two identities

Fix a column with high \(H\) on row \(i\). Write \(w=p_i/(1-p)\) for that row's conditional mass and \(w_j\) for the other conditional high masses. At the column price let
\[
 V=H+1-s-\frac{\lambda}{H-1},\qquad q_t=W_t-Vz_t,\qquad
 B_t=W_t/z_t .
\]
In fact \(V=(\Delta-W_s)/(H-1)\) since \(W_s-\Delta=\lambda+(s-2)(H-1)-(H-1)^2\). Removing row \(i\) from both balance and the priced identity gives
\[
 w(H-1)=x z_\sigma+\sum_{j\ne i}w_j z_{s_j},\qquad
 xq_\sigma+\sum_{j\ne i}w_j q_{s_j}=0, \tag{3}
\]
where the sums range only over other high rows. Hence \(V\le B_\sigma\). As in [conditional.md](conditional.md), \(B_t\) decreases in \(t\) and increases in price, so this test can also reduce the upper bound on \(\sigma\).

The cubic estimate of Section 2 in that proof applies with \(V\) in place of \(A\). Thus
\[
 w\ge \frac{x z_\sigma}{H-1},\quad w<1,\qquad
 9(xq_\sigma)^2\le 8(1-w)^2(V-\lambda/2)_+^3
 \quad\text{if }q_\sigma>0 . \tag{4}
\]
For another test set \(t_0\) equal to the binary64 constant representing 2.4, no greater than the first knot. If \(V>B_{t_0}\), all other high rows make a negative contribution in (3). Since \(z_t\ge\lambda/(\lambda+t)\) by the low equation, Jensen's inequality gives
\[
 xq_\sigma\ge
 (V-B_{t_0})\frac{(1-w)^2\lambda}{\lambda+3K(1+x)},\qquad
 w\le\frac{xz_\sigma+z_{t_0}}{H-1+z_{t_0}} . \tag{5}
\]
The bound on \(w\) uses the first identity in (3). The deficit sum for the first bound has denominator at most \((1-w)\lambda+\sum_{j\ne i}w_j s_j\le\lambda+\mu\).

Here are details on the interval directions in **Bound**. Bound \(V\) from below by the smallest high, largest multiplier and largest price, and from above by the opposite endpoints. To prune or lower the upper endpoint of the low multiplier, compare the lower bound on \(V\) to \(B_t\) at the upper price and a trial \(t\). If the comparison is strict the remaining possibilities lie below \(t\). Six such steps are used near the boundary. The notation **A0** and **A** in that block refers to bounds for \(V\).

For (4) lower-bound \(q\) at the upper multiplier by using the lower price for \(W\) and the upper price for \(z\) with the upper bound for \(V\). If this lower bound is positive, it remains a lower bound at smaller multipliers because both \(B_t-V\) and \(z_t\) are then larger. The lower bound on \(w\) uses the upper multiplier and the lower price for the deficit. For (5) use the opposite directions to upper-bound \(q\) at the lower multiplier. Here (3) already forces \(q_\sigma>0\). For the upper bound on \(w\) substitute the upper deficits, upper \(x\), and lower \(H\). This substitution is valid whenever the resulting bound is below one, since then the numerator without \(z_{t_0}\) is less than the denominator without it. The checker uses this last test only below price eight.

## 4. A stronger necessary test for the designated column

By the minimum-price lemma of [the support argument](../support-audit.md), the designated column has \(\lambda\le s-2\). We show that at \(\lambda\ge1.5\) it also satisfies
\[
 A\,[\varphi(U_1)-\varphi(u)]\le
 L\,[ W_s-W_1+(s-1)\varphi(U_1)],\qquad
 A=H+u-s,\quad L=\log H-1+2u/s .
 \tag{6}
\]
All terms in (6) use this one price.

At all column prices \(\lambda_j\) let
\(Q(t)=t-\bar s+\sum_j a_j W(\lambda_j,t)\).
The low contact and cost equation give \(Q(\sigma)=Q'(\sigma)=0\), and the high equations give
\[
 Q(s)=a_i(H-u)A,\qquad
 Q'(s)=a_i(\varphi(H)-\varphi(u))=a_i(H-u)L>0 .
\]
Thus \(A/L=Q(s)/Q'(s)\) is the mean of \(s-t\) on \([\sigma,s]\) with weight \(Q''(t)\). Extending the interval to \([1,s]\) can only increase the mean.

Each contribution to \(Q''\) is proportional to the positive function
\[
 F(\lambda,t)=\partial_t^2 W(\lambda,t)
 =\frac{v w^2}{t-2v},\qquad v=U(\lambda,t),\quad w=-\log v .
\]
For \(\lambda\ge1.5\) the function \(\partial_\lambda\log F\) increases with \(t\). Indeed, put \(D_1=\lambda+2-2(1+w)v=w(t-2v)\ge\lambda\). Then
\[
 \partial_\lambda\log F=\frac{2-w}{D_1}-\frac{2v w^2}{D_1^2}.
\]
At fixed price the derivative of this expression with respect to \(w\) equals
\[
 -\frac{D_1^2-4v w(w-2)D_1-8v^2 w^3}{D_1^3}<0.
\]
For \(w\le2\), use \(8v^2w^3\le27e^{-3}<1.35\). Above two use \(8v^2w^3\le64e^{-4}<1.18\) and \(4v w(w-2)<.64\), the latter by maximizing at \(2+\sqrt 2\). These suffice since \(1.5^2-.64(1.5)-1.18>0\). Also \(w\) decreases with \(t\) at fixed price.

Consequently each ratio \(F(\lambda_j,t)/F(\lambda,t)\) increases weakly with \(t\) when \(\lambda_j\ge\lambda\). Reweighting the measure with density \(F(\lambda,t)\) by this ratio cannot increase the mean of \(s-t\), by the nonpositive covariance of oppositely monotone functions. This applies also to their positive linear combination defining \(Q''\). Integrating the mean for \(F(\lambda,t)\) on \([1,s]\) proves (6).

In the checker a box uses \(c+\delta/k\) if its lower price exceeds its upper \(s-2\), or if its lower price is at least 1.5 and the interval test rules out (6). In that test \(A\) and the difference of costs on the left use lower bounds, required positive. Both factors on the right are positive at the actual parameters and use upper bounds. The endpoint directions follow from monotonicity of the high and low roots and of \(W\) in price and multiplier. The low cost is evaluated as \(1-U-U(\lambda+2-2U)/t\).

## 5. Conditional interpolation and the tails

Use the test (2) and the interpolation scheme in Section 4 of [conditional.md](conditional.md), with the denominator change in Section 1 above. The signed test is unnecessary. The partner domain now starts at the first knot from Section 2. Additional knots are multiples of \(1/16\) from \(2.4375\) onward through the same transition as before. The first interval has width below \(1/16\). For the low argument \(\sigma\), when \(j=4\), the program requires squared widths below .016 and uses the addition .002 to \(z_\sigma\).

There is one further dependence on the conditional parameter \(r\). Take
\[
 P(t)=(1-r/r_*)P_0(t)+(r/r_*)P_1(t)
\]
where \(r_*\) is the binary64 constant representing 1.72. This is common to the entire law and hence the pressure difference still cancels on averaging. Both endpoint functions and the independent function \(\beta\) are piecewise affine in \(t\), and the pressure terms are affine in \(U=Kr\) for the conditional interpolation. Thus nonincreasing endpoint choices of \(a=\alpha-\beta(s)\) still suffice on each \(r\)-interval. The box-dependent restrictions on \(\sigma\) are uniform throughout the box and do not alter the pressure functions.

As in [finite.md](finite.md), the inputs are dyadic candidates except for the exact downward witness \(K\). The extra integer in each header gives \(\delta\), and the knot data specify the argument, \(P_0,P_1,\beta\) respectively. Both pressures are checked between \(-3.51\) and \(\theta M+.0001\), and extended above \(M\) with the same slope \(\theta\). The other bounds in Section 3 of [conditional.md](conditional.md) are unchanged.

On \(s\ge M\) the high ratio satisfies \(H/s>2\) by the checked lower root bound of [finite.md](finite.md), Section 2. Thus \(A>s\). A minimum-price high would give \(A\le W_\sigma/z_\sigma\le\lambda+1\le s-1\), impossible. Here the bound on \(A\) uses the original identities with the hypothetical low at the high row still included. Hence on this tail \(c_i\ge c\), and the previous tail proof works with \(v_*=\theta+.15001+5.95/M\), since \(x\sigma<2.42\). For \(s\le M\) and \(\lambda\ge262144\), the price exceeds \(s-2\). Again \(c_i\ge c\), and the same large-price proof with \(f=(1+\theta+.15001)M+6\) gives the result.

## 6. Replay

[build-moderate.py](build-moderate.py) turns [the proposal nodes](moderate-nodes.txt) into candidates. The [checker](moderate.cpp) verifies each integer separately in the arithmetic model of [finite.md](finite.md), Section 5, with the same optional FULL_MPFR setting. Run from this directory, supplying the include and library paths for MPFR and GMP if needed.

~~~sh
python3 -B build-moderate.py > /tmp/moderate-input.txt
c++ -O3 -std=c++17 -ffp-contract=off moderate.cpp -lmpfr -lgmp -o /tmp/moderate-check
/tmp/moderate-check /tmp/moderate-input.txt ../uniform-small/all.log
~~~

The [default replay](moderate.log) accepted or pruned 356,285 boxes in 649,210 tests. Combined with [conditional.md](conditional.md), this excludes every supported all-low multiplier at most 1.4 in the stated dimensions.
