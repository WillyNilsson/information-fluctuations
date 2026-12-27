# An ordinary repeated owner with every price positive

Use the [exceptional-row convention](../uniform-input/exceptional.md).
There are \(d=k+2\) symbols, \(1\le k\le422\), all masses \(p_i>0\)
sum to one, and \(\varphi(r)=r\log r-r+1\). Suppose
\[
 s_0=\sigma=2-h,\quad 0<h\le .75,\quad s_i=2+x_i,\quad x_i>0\ (i>0),
 \qquad V=\sum_i p_i s_i\le75 .
\]
Assume the fixed-mass inequality
\[
 \sum_i p_i[(r_i-1)^2-s_i\varphi(r_i)]\le0
 \qquad(r_i\ge0,\ \sum_i p_i r_i=1)
\]
and the row equalities for a maximizing independent basis of \(d\)
ordinary columns with positive scales. Let every basis price be
positive and row 0 have no high. Write
\[
 a\in\arg\min_{i>0}x_i,\quad x=x_a,\quad q=p_0/p_a,\quad
 M=\{j:j\ne0,a\},\quad L=\sum_{j\in M}p_j/(p_a x_j).
\]

**Claim.** When \(h+.04\le x\le1\),
\[
             V<\max\{E_k,B_d\},\qquad B_d=\frac{k+1-1/(k+1)}{\log(k+1)} .
\]
Here \(E_k\) is the witness of the [relaxed comparison](../uniform-small/relaxation.md).
The [small-offset test](../uniform-smallprice/windows.md) handles
\(x\le h+.04\). No lower bound on the positive prices is assumed.

## A contact on the minimum ordinary row

For price \(m>0\), let \(H_t=1+r_t>1>U_t=1-z_t\) solve
\(2(v-1)-t\log v=m\). Use right limits at zero. Put
\[
 G_t=r_t(r_t+2-t)-m,\quad W_t=m+(2-t)z_t-z_t^2,\quad
 \Delta_t=G_t+W_t .
\]
These are the negative priced objective at the high, the priced
objective at the low, and their sum. Each price has a single high by
the second variation. Every ordinary row has a high by the
[row comparison](../uniform-input/exceptional.md), and therefore one
row is repeated.

Some price of \(a\) has, with \(s=2+x,\ H=H_s,\ U=U_\sigma\),
\[
 C=(H-U)^2-\sigma[H\log(H/U)-H+U]\ge0 .                       \tag{1}
\]
Indeed subtract \(\sigma\) times each row's common cost from the
[first-variation identity](../uniform-input/exceptional.md). Whenever
\(a\) is low it has strictly smaller priced value at multiplier \(\sigma\)
than row 0, whose entry is the unique maximizer on \([0,1]\). The
low roots are different and there is at least one such column. When
\(a\) is high the difference of these two priced values is \(C\).
This reasoning also works if a different row is repeated.
By (1) and \(W_\sigma\ge m+1-\sigma\),
\(H-\sigma\le(s-\sigma)\log H\), as in the
[repeated-owner estimate](../uniform-input/repeat.md).
This forces \(H<4\). Indeed for \(H\ge4\) the difference of left and
right is positive at \(H=4,s=3,\sigma=1.25\) and increases in \(H,\sigma\).
Consequently \(m<6\).

For each retained row \(i\in M\), choose a price \(l>0\) with its
high and
\[
  s_i<\frac{(H_{s_i}-U_\sigma)^2}
     {H_{s_i}-U_\sigma-U_\sigma\log(H_{s_i}/U_\sigma)}.          \tag{2}
\]
This choice is possible by [the strict row comparison](../uniform-input/nonpositive.md).
We never impose (2) on the contact used in (1).

## Scalar bounds

All quantities here use the price in (1) unless a price is indicated.
Write \(r=r_s,\ z=z_\sigma\). We have
\[
 \begin{split}
 r-qz&=\sum_{j\in M}(p_j/p_a) z_{s_j},\\
 G_s-q W_\sigma&=\sum_{j\in M}(p_j/p_a)W_{s_j}.
 \end{split}                                                    \tag{3}
\]
At every positive trial price and every index \(i\), including zero,
\[
           p_i\Delta_{s_i}\ \ge\ \sum_j p_jW_{s_j}.
\]
Indeed balance the other entries at their lows by increasing entry
\(i\) above one. The priced objective there is at least \(-G_{s_i}\),
its minimum on the upper ray. Equality holds when \(i\) owns that
price. Thus \(\sum_i W_{s_i}/\Delta_{s_i}\le1\) at any trial price.
The ratio decreases in the multiplier since \(W_t\) decreases and
\(G_t\) increases, both nonnegative. This proves a lower bound
\(y_j=x_j\ge y_0\) whenever the ratios on \(0,a\) and at \(2+y_0\)
sum to more than one.

The [common mass bound](../uniform-smallprice/half.md) gives
\(L>1/2\). The Hessian at one and the zero-price trial on \(a\)
give \(h(1/x+L)\le q\le G_s(0)/W_\sigma(0)\). Also
\[
 \begin{split}
 G_s/r &\le W_\sigma/z,\qquad
 q\ge\Delta_s/\Delta_\sigma,\\
 qz&\le r-y_0 z_{2+y_0}/2,\\
 q(W_\sigma-mz/2)&\le G_s-mr/2,\\
 G_s-rQ&\le q(W_\sigma-zQ),\qquad Q\ge W_{2+y_0}/z_{2+y_0}.
 \end{split}                                                    \tag{4}
\]
For the middle balance inequality use that \(y z_{2+y}\)
increases in \(y>0\) since
\(-U\log U\le1-U\) and \(\partial_t z_t=U_t\log U_t/(t-2U_t)\).
The low quotient \(W_t/z_t\) decreases in \(t\), increases in price
and exceeds \(m/2\), by [the quotient estimate](../uniform-low/strict-charge.md).
Use (3) and the trial at index zero to obtain the other inequalities.

The [scalar checker](repeat.cpp) applies (1), (3) and (4), proving
\(h>.25\) and this table. The column \(C_x\) permits the upward
binary64 endpoint of its tabulated rational. All other table entries
are the exact decimals.

| \(h\) | \(y_0\) | \(l_0\) | \(C_x\) | \(q_*\) | \(R\) | \(D_*\) | \(R_*\) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [.25,.45] | .55 | .095 | .65 | 1.8 | .028 | .06 | .062 |
| [.45,.56] | .56 | .105 | 1 | 2.6 | .028 | .005 | .112 |
| [.56,.645] | .66 | .15 | 1 | 2.6 | .04 | .005 | .14 |
| [.645,.75] | .75 | .18 | 1 | 2.35 | .045 | .005 | .165 |

For each slab \(x\le C_x,\ q\le q_*,\ y_j\ge y_0\) for every \(j\in M\)
and
\[
  2[x+R-q(h-R)]\le D_*,\qquad \frac{qh-x}{1+q}\le R_* .       \tag{5}
\]
The chosen retained prices satisfy \(l>l_0\) on \(y_j<4\) and
\(l>5.7\) on \(y_j\ge4\).

Here are details of the cover. The roots \(H_t,U_t\) increase in
\(t\). The high increases and low decreases with price. Both \(W_t,G_t\)
increase in price. The high quotient \(G_t/r_t\) increases in the
multiplier for \(t\ge2\) and in price by [the high-quotient proof](../uniform-smallprice/smallprice.md).
Thus all ratio comparisons use lower and upper corners. For the last
line of (4), the code uses \(Q\) at the upper price and lower retained
multiplier. At the lower high corner let \(g=G_s-rQ\). If positive,
\(g\) is a lower bound throughout the box by writing it as
\(r(G_s/r-Q)\). Only then is it used with the upper bound for
\(W_\sigma-zQ\). For (1) and (2) the ratio of squared difference
to the respective log remainder increases in both arguments.
The reciprocals are integrals of
\((1-v)/(U+v(H-U))\) and \((1-v)/(H-v(H-U))\) for \(0<v<1\).
The retained price tests use (2) and the first inequality of (4) at
the chosen retained high. For \(y_j\ge4\), the latter alone suffices.
Bisections cover closed intervals and stop on an unresolved box.

## Retaining the mass of the removed rows in the estimate

Suppose \(V\ge\max(E_k,B_d)\). Put
\[
 b=E_k-2,\qquad
 B=b+R+.04\,\mathbf 1_{k\ge120},\qquad c=B/k .
\]
For \(k\ge120\) the checker verifies \(B_d-E_k>.04\). Set
\[
 r_a=\frac{qh-x}{1+q},\quad
 \delta=\frac{[x+R-q(h-R)]_+}{L},\quad
 X_j=y_j+R+\delta/y_j,\quad X^+(y)=y+R+D_*/y .
\]
By (5), \(0\le\delta\le D_*\). With \(m_0=p_0+p_a\),
\[
 v=\sum_{j\in M}p_j X_j
   =V-2+R+m_0[r_a-R]_+\ \ge B,\qquad
 \pi_j=p_j X_j/v,\quad P(y)=B/X^+(y).
\]
In particular \(\pi\) is a probability law, and
\[
 E_\pi P\le\sum_{M}p_j,\qquad m_0\le E_\pi[1-P]_+ .           \tag{6}
\]
The second inequality reduces the cost of the missing two rows
when the retained mass is large.

At a retained price \(l\) with owner \(i\), let
\(Y=H_{s_i}-U_{s_i}\) and use the following functions.

| Price | \(J_t\) | \(D\) | \(d_*\) |
| --- | --- | --- | ---: |
| \(l\le1\) | \(z_t\) | \(Y\) | .5 |
| \(1<l\le2.5\) | \(W_t+z_t\) | \(\Delta_{s_i}+Y\) | 1 |
| \(2.5<l\) | \(W_t\) | \(\Delta_{s_i}\) | 1 |

Balance and equality give \(p_iD=\sum p_jJ_{s_j}\). For \(y\ne0\)
put \(D_y=(J_2-J_{2+y})/y\).
On \(y>0\) the secants decrease and \(0\le D_y\le d_*\), by
[the ordinary retained estimate](../uniform-ordinary/low.md).
In particular \(D_{y_j}\le D_x\). Writing \(A_0=qh/(1+q)\) gives
\[
\begin{aligned}
 p_iD
 &=J_2-vE_\pi D_y
   +p_a(qhD_{-h}-xD_x)+\sum_M p_j(X_j-y_j)D_{y_j}\\
 &\le J_2-BE_\pi D_y+R D_x
       +m_0\{A_0(D_{-h}-D_x)+[r_a-R]_+D_x\}.                 \tag{7}
\end{aligned}
\]
The last summand inside braces accounts for clipping \(\delta\) to
zero. Indeed \(p_a(qh-x)+\sum_M p_j(X_j-y_j)=R+m_0[r_a-R]_+\).

Let \(A=h_{\max} q_* /(1+q_*)\) for the slab. The pressure test
finds \(\Omega\ge0\), depending on the slab and price panel, with
\[
  (A-R_*)(d_*-D_{C_x}) - A(d_*-D_{-h})
       +(R_*-R)d_* \le \Omega.                               \tag{8}
\]
We have \(A\ge R_*\ge R\). If \(D_{-h}\ge D_x\), the braces in
(7) minus \(R(d_*-D_x)\) are at most the left side of (8), using
\(A_0\le A,\ D_x\ge D_{C_x}\). If \(D_{-h}<D_x\) the same
quantity is at most \((R_*-R)D_x\). Every allowance in
[the parameter table](slabs.hpp) is at least \((R_*-R)d_*\), except
on the final slab for \(.75\le l\le1\). There \(U_2<.45\) and
\[
 D_x\le -U_2\log U_2/(2-2U_2)<.35 .
\]
Use the increasing ratio in \(U_2\), with the two signs at .45
in the pair checker's **check_constants**. Thus even in that panel
\((R_*-R)D_x<.042<.057\).
Combining this estimate with (6) and (7), using \(m_0\le1\), gives
\[
              p_iD\le E_\pi K(y),\qquad
 K(y)=J_2+Rd_* - B D_y+\Omega[1-P(y)]_+.                     \tag{9}
\]

The entries in [slabs.hpp](slabs.hpp) are integers in thousandths.
For \(y_i\ge4\) use the allowance `reg` at every price \(l\ge5.7\).
For \(y_i<4\) use the five decreasing \(z\)-panel entries, with
cuts at \(.25,.35,.5,.75\), then the \(W+z\) and \(W\) entries.
Both adjacent inequalities are valid at each cut. The
[scalar checker](repeat.cpp) verifies (8) through price 16 by
closed bisections in \(h,l\). Up to terms constant in \(t\), the
functions \(J_t+d_*t\) are
\[
            t/2-U_t,\qquad U_t(t-U_t-1),\qquad U_t(t-U_t)
\]
respectively. Their secants give \(d_*-D_y\).
Above price 16 the derivative of \(W_t\) in \(t\) gives
\(D_{-h}\le1\), and
\[
 1-D_{C_x}\le(2+C_x)U_{2+C_x}/C_x
       \le (2+C_x)e^{-16/(2+C_x)}/C_x .
\]
The scalar checker tests the resulting constant in both \(W\) allowances.

## Counting and verification

Use \(\alpha(y)=.9\) through \(y=2\) and \(1\) above. For a retained
owner with offset \(u\) and price \(l\) let
\[
 F(u,y;l)=2-2\alpha(u)+\frac{\alpha(u)^2 X^+(u)}{cD}\,[K(y)]_+ .
\]
Apply \(2\alpha(y_i)p_iX_i\le c+\alpha(y_i)^2 p_i^2X_i^2/c\)
and use (9) on one factor \(p_i\) of each last term. Sum on \(M\).
The result is
\[
              2v\le B+v E_{\pi\otimes\pi}F,\qquad
              E_{\pi\otimes\pi}F\ge1 .
\]
Here each row is assigned one retained price.

The [signed pair test](pairs.py) verifies the strict reverse via
\[
 F(u,y;l)+F(y,u;l')<
 2+g(u)(P(y)-1)+g(y)(P(u)-1)-2z_0(u)z_0(y).
\]
Its right side averages to at most 2 by (6) and \(g\ge0\). This
proves the claim.

We use the [ordinary checker](../uniform-ordinary/low.md) with the
following explicit changes. The test inherits the witness equations,
regular interpolation, rays and price majorants from the
[retained comparison](../uniform-low/retained.md). This computation
uses outward intervals, independently of Lean.

* The same \(z_0\) correction is used, including the scale factors
  for \(k\ge150,321\), except put \(z_0=0\) when \(k\le3,\ y<4\).
  The function \(g\) vanishes on \(y<4\). Elsewhere take
  \(g=\gamma G(y/X)+.08R/B\) with the tabulated piecewise correction
  \(G\) and witness offset \(X\) of the ordinary checker.
  The coefficients are \(.09,.13,.14,.15,.16,.153\) respectively
  on the integer intervals cut by \(1,10,25,45,60,150,423\),
  including left endpoints.
* For regular rows \(l\ge5.7\) and the upper-bound expression with
  the regular allowance can be tested on the larger range \(l\ge3\).
  The term \(R+\Omega[1-P(y)]_+\) is independent of \(l\) and at
  most \(.21\), so \(W_2+R+\Omega[1-P(y)]_+\le l\) for \(l\ge3\)
  by \(z_2>.8\). The price majorant and ray estimates are unchanged.
  With \(N(u)=uX^+(u)\), one has \(2NN''-(N')^2=4D_*-R^2>0\).
  The function \(P\) decreases and \(yP(y)\) is concave for
  \(y\ge .55\), since the second derivative of the latter has
  the sign of \(D_*^2-3D_*y^2-Ry^3\). Consequently the added term
  \(\Omega[y-yP(y)]_+\) in \(yK(y)\) is convex, and the same chord
  allowances apply. Every regular rectangle is covered.
* For weak rows \(l\ge l_0\) and \(y_i\le4\) imply \(l<256\) from
  \(l+1-V\le\sum p_j W_{s_j}=p_i\Delta_{s_i}\le H_{s_i}\),
  since \(H_{s_i}-6\log H_{s_i}\le76\) gives \(H_{s_i}<112\).
  The weak pruning uses the quotient
  bound at the lowest exceptional multiplier and, through price one,
  (2) with upper endpoints for both \(H,U\). The added term
  \(\Omega[1-P(y)]_+\) increases in the partner \(y\). Thus in the
  weak and mixed tests the previous upper partner endpoint suffices,
  using the full allowance in the unbounded tail. The \(z\)-panel
  allowance is taken at the lower end of each price box, including
  boxes which straddle internal cuts.
* [The generator](pairs.py) uses exact checked source replacements
  in [low.cpp](../uniform-ordinary/low.cpp). The arithmetic is that
  of [the interval header](../uniform-small/interval.hpp) with
  directed MPFR logarithms and exponentials. The root bracketing
  for (1)–(8) is from [the signed checker](../uniform-smallprice/scalar.hpp).
  Candidate roots require outward residual signs. Every unresolved
  subdivision aborts the check.

Reproduce from this directory with C++17, Python 3, pkg-config,
GMP and MPFR.

~~~sh
sh repeat.sh
sh pairs.sh
sh repeat.sh --mpfr
sh pairs.sh --mpfr 1 4 22 25 49 73 120 150 321 422
~~~

The [domain log](repeat.log) and [pair log](pairs.log) use the default
outward binary64 arithmetic. The optional switch uses MPFR also
for elementary arithmetic. Omitting the list runs all \(422\)
integers on each of the four slabs.


The default replay covered 703,510 scalar boxes and all 1,688
slab and dimension pairs. The latter used 4,012,772 regular rectangles,
79,501 one-sided ray intervals, 895,827 mixed boxes, and 64,042 boxes
with two weak rows.

The [MPFR scalar replay](repeat-mpfr.log) accepted 703,572 boxes.
The default and MPFR bisections differ slightly because their
outward endpoint arithmetic can produce different subdivisions.
The [ten-size MPFR spot check](pairs-sample-mpfr.log) used the
integer list above on each of the four slabs. All 40 cases passed.
The complete pair run uses the default directed arithmetic.
