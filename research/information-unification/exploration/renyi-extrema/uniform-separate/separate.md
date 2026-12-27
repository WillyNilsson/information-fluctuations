# Ordinary bases separated from the quadratic threshold

Let \(d=n+1\) be the number of inputs, \(2\le n\le423\). In the
[unlimited-output cone](../uniform-cone/quadratic.md), suppose \(p_i>0\)
sum to one and \(s_0=\sigma=2-h\), \(0<h\le3/4\). Assume

* \(s_i=2+x_i,\ x_i\ge1\) on each ordinary row \(i=1,\ldots,n\).
* \(V=\sum p_i s_i\le75\), and the dual inequality
  \(\sum_i p_i[(r_i-1)^2-s_i\varphi(r_i)]\le0\) holds on all
  \(r\ge0,\ \sum_i p_i r_i=1\), where \(\varphi(r)=r\log r-r+1\).
* Every ordinary row has a contact in this inequality at a positive
  price with a high on that row. The exceptional mass satisfies the
  upper bounds of [the repeated-owner theorem](../uniform-input/repeat.md).

**Conclusion.** With \(E_k\) from
[the relaxed theorem](../uniform-small/relaxation.md),
\[
 V < \max(E_{n-1},B_{n+1}),\qquad B_{n+1}=(n-1/n)/\log n .
\]

This excludes the indicated multipliers in a maximizing independent
ordinary basis. The contacts and the mass bound then follow from the
repeated-owner theorem. The bound \(V\le75\) holds by including the
\(d\) columns in the limiting problem with at most \(d+1\le425\)
symbols, by [the dimension theorem](../uniform/classification.pdf).
The proof uses interval arithmetic and makes no assumption that the
exceptional row owns a positive contact.

## Interpolation of two mass bounds

The second variation at the constant column gives
\(\sum p_i(s_i-2)v_i^2\ge0\) for \(\sum p_i v_i=0\).
Take \(v_i=1/x_i\) for \(i>0\), balancing on row zero. Thus
\[
  h\sum_{i>0}p_i/x_i \le p_0 \le \sum_{i>0}2p_i/(x_i+\kappa).
\]
Here is the list of closed slabs for \(h\) and their allowed
coefficients. The second coefficient rounds the available 1.6 down.

| Left | Right | \(\kappa\) |
| ---: | ---: | ---: |
| 0 | .0625 | 1.75 |
| .0625 | .125 | 1.59375 |
| .125 | .25 | 1.25 |
| .25 | .375 | .9375 |
| .375 | .5 | .75 |
| .5 | .625 | .5 |
| .625 | .6875 | .3125 |
| .6875 | .71875 | .1875 |
| .71875 | .75 | .0625 |

On a slab or subslab \([h_0,h_1]\), use two types of ordinary row,
with parameters \((u,k)=(h_0,\delta)\) or \((2,\kappa)\), where
\(\delta\) is the upper endpoint of the computed enclosure of \(h_1-h_0\).
For a type \(t\) define
\[
 r_t(x)=u/(x+k),\quad \psi_t(x)=1/(1+r_t(x)),\qquad
 Y_t(x)=\frac{x-h r_t(x)}{1+r_t(x)}
       =x-u+\frac{u(k+u-h)}{x+k+u}.
\]
The two sums \(\sum_{i>0}p_i r_t(x_i)\) bracket \(p_0\). Choose common
weights \(q_t\ge0\) of sum one interpolating them to \(p_0\). Then
\[
  \nu_{it}=q_t p_i(1+r_t(x_i))\quad (i>0)
\]
is a probability law, and \(E_\nu Y=V-2\). Both types have
\(k+u\ge h\), so \(Y_t\) is convex in \(x\) with derivative at most one.

## The contact count

Select one of the indicated contacts for each \(i>0\). Write \(m>0\)
for its price and \(s=2+x_i\). Use \(H>1\) and \(U_w<1\) for the
high at \(s\) and the lows at multiplier \(w\), solving
\(2(v-1)-w\log v=m\). Set
\[
 z_w=1-U_w,\quad W_w=m+(2-w)z_w-z_w^2,\quad
 \Delta=(H-U_s)(H+U_s-s).
\]
The priced objective \((v-1)^2-w\varphi(v)-m(v-1)\) takes its maximum
on \([0,1]\) at the low, with value \(W_w\). Its value on the high is
\(W_s-\Delta\). All nonowner entries are lows by
[the branch test](../uniform-input/exceptional.md). Balance and equality
therefore give
\[
 p_i\Delta=\sum_{j=0}^n p_j W_{s_j}= E_\nu J_g(y),\qquad
 J_g(y)=\psi_g(y)W_{2+y}+(1-\psi_g(y))W_\sigma
\]
where the partner \((y,g)=(x_j,g)\) is drawn from \(\nu\).
We use the two necessary conditions
\[
 m+1\le H+75,\qquad
 H-1-x_i-\frac m{H-1}\le W_\sigma/z_\sigma .
\]
For the first, \(W_w\ge m+1-w\) by testing zero and
\(p_i\Delta\le p_i H^2\le H\). For the second, the left side is
\(\sum_{j\ne i} p_jW_{s_j}/\sum_{j\ne i}p_j z_{s_j}\). The
[low quotient](../uniform-low/strict-charge.md) increases with
the price and decreases in the multiplier.

Take \(K\) a lower enclosure of \(\max(E_{n-1},B_{n+1})\), \(b=K-2\).
Suppose \(V\ge K\), so \(E_\nu Y\ge b\). Take any \(b_*>0\) and set
\(c=b_*/n\). On a first row \((x,t)=(x_i,t)\), write
\[
 D=\psi_t(x)\Delta,\qquad
 T_{it}=\frac{cD}{E_\nu J_g(y)}=\frac{c}{p_i(1+r_t(x_i))}.
\]
Hence \(E_\nu T=\sum_{i>0,t}c q_t=b_*\). The two types have split
the count of each ordinary row in exactly the right proportions.

For functions \(P,\beta\) with \(\beta\ge0\), and numbers \(f,A\ge0\)
depending only on the first row and its chosen price, we certify
\[
 2f-\frac{f^2J_g(y)}{c D}-b_*-P_t(x)+P_g(y)
   -\beta_g(y)(Y_t(x)-b)+A(b-Y_g(y))>0.                       \tag{1}
\]
Average on independent rows from \(\nu\). The partner average of the
first two terms is \(2f-f^2/T\le T\). The potentials cancel and both
remaining corrections average to nonpositive values. This contradicts
the count.

## Verification of the pointwise inequality

[The program](separate.cpp) obtains \(K\) by taking the larger of the
two downward bounds from [the witness log](../uniform-small/all.log)
and the formula for \(B_{n+1}\). The ordinary binary64 subtraction
used for \(b_*\) need only be positive. The separate enclosure of \(b\)
is directed. Each type uses the same mesh from 1 to \(M\). The
checker requires the \(P\) values to be nondecreasing within each
type and \(0\le\beta\le\tau\) at every knot. Extend \(P\) affinely
in the multiplier offset between knots. For fixed \(h\) extend
\(\beta_g\) affinely in \(Y_g\) between knots. Both have knot
values independent of \(h\). Beyond \(M\) extend \(P\) linearly in
the offset with slope \(\theta>0\) and \(\beta\) constantly. The
check requires \(0\le A\le\theta\).

The routine **propose** samples costs against one- and two-point
partner laws and updates the potential by damped iteration. No
property of the search is required. All strict inequalities use
independent directed checks. Failure on a proposed mesh and
coefficient choice leads to further attempts or subdivision of the
\(h\) slab. An unresolved interval stops the program.

### Partners and shifts

By maximization of affine functions on \([0,1]\), \(W_w\) is convex
separately in multiplier and price and nonincreasing in multiplier.
At zero price use \(U_w=1\) for \(w\ge2\) and the lower root for
\(w<2\). Thus \(J_g\) is separately convex in price and \(h\).
At fixed first row and price, interpolate (1) in \(h\) **at each
partner knot first**. The chosen coefficients are common to both
shift endpoints. Both \(Y_t(x)\) and \(Y_g(y)\) are affine in \(h\),
and \(\beta_g(y)\) is fixed at the knot, so this gives strict
positivity at that knot for every \(h\) in the slab.

Now fix \(h\). Abbreviate \(W=W_{2+y}\), \(\psi=\psi_g(y)\),
\(Y=(y+h)\psi-h\) and \(J=W_\sigma+\psi(W-W_\sigma)\).
Primes here denote derivatives in the partner offset \(y\).
On each piece \(\psi>0,\ \psi'\ge0,\ \psi''\le0\), so
\(Y'=\psi+(y+h)\psi'>0\) and \(J'\le0\). As a function of \(Y\),
\(J\) is convex. Indeed
\[
 J''Y'-J'Y''
  =\psi W''Y'+\bigl(2(\psi')^2-\psi\psi''\bigr)
       \bigl((y+h)W'-(W-W_\sigma)\bigr)\ge0 .
\]
The last bracket is nonnegative by the tangent inequality for
\(W_w\) at \(w=2+y\) evaluated at \(w=\sigma\). Division by
\((Y')^3\) gives the second derivative of \(J\) in \(Y\).
The formula holds on the ordinary multiplier range also at zero
price, where \(W=0\).

Since \(Y\) is convex increasing, the inverse \(y(Y)\) is concave.
Thus \(P_g(y(Y))\) is concave on each piece by the checked sign of
its knot increment. The terms involving \(\beta_g\) and \(A\) in
(1) are affine in \(Y\). The residual is therefore concave in \(Y\)
between partner knots, so it remains positive. Beyond \(M\) it
cannot decrease in \(y\) since \(J'\le0,\ A\le\theta,\ Y'\le1\).

**Correction.** An earlier argument assumed \(J\) was convex in
\(y\). At each fixed multiplier \(w\), as \(m\to\infty\), one has
\(W_w=m+1-w+o(1)\), so \(J=m-1-Y+o(1)\). On any interval where
\(Y\) is strictly convex, this violates the proposed midpoint
inequality for large \(m\). The interpolation in \(Y\) above and
the additional check on \(P\) repair this step.

### First rows and prices

Consider a rectangle in \(x,m\), contained in one first-row piece.
Use the midpoint tangent \(L\) of \(\Delta\), which is jointly convex
with positive derivatives \(\ell=\varphi(H)-\varphi(U_s)\) in \(x\)
and \(H-U_s\) in price, as in
[the finite comparison](../uniform-high/finite.md). Subtract
\[
   \frac{\ell u(x_r-x_l)^2}{4(x_r+k+u)(x_l+k)}
\]
from \(L\) to give \(\bar L\). Positive lower values of
\(\psi_t\bar L\) at the four corners interpolate bilinearly to a
lower bound on \(D\). Indeed at fixed price the product of the
chords of \(L,\psi_t\) can fall below the chord of their product by
at most \(\ell(x_r-x_l)(\psi_t(x_r)-\psi_t(x_l))/4\). The displayed
charge times \(\psi_t(x_l)\) covers this loss. The actual tangent
is positive on every accepted rectangle.

At each first-row endpoint **corner** uses a common \(f\) at both
prices, and a separate \(A\) for each price, fixed across all partners
and shifts. Directed arithmetic checks their signs in (1). After
the shift and partner steps, interpolate in price keeping \(f\) fixed
and interpolating \(A\) with weights proportional to the ordinary
linear weights times the endpoint denominator bounds. This works by
convexity of \(J_g\) in price. Finally interpolate \(f,A\) linearly
in \(x\) at fixed price. Here \(J_g\ge0\) is fixed, \(f^2/D\) is jointly
convex, and \(-\beta_g Y_t\) is concave. Upon subdividing a first-row
piece the interpolated potential at a new knot is rounded up, which
only strengthens the test.

### Tails and arithmetic

On each finite first-row piece the price ceiling \(m_*\) satisfies
\(H_*=m_*+1-75>x_r+2\) and
\(H_*-(x_r+2)\log H_*>76\). A larger price would give \(H\ge H_*\)
and contradict \(H-(x_r+2)\log H\le H-s\log H=m+2-H\le76\).

For \(x\ge M\), use \(A=0,\ f=\rho x\) and
\(\rho=cL_0/(1+2/M)\), where \(L_0>1\) is a lower bound for
the larger solution of \(L-\log L=\log M-1\). Start at \(\log M-1\)
and iterate \(L\gets\log M+\log L-1\) eight times. As in
[the finite comparison, Section 2](../uniform-high/finite.md),
\(\Delta/(m+1)\ge(x+2)L_0\). Since \(J_g\le m+1\) and
\(r_t(x)\le2/M\), the first two terms of (1) total at least \(\rho x\).
The checks in **cover** require
\[
 (\rho-\tau)M>b_*+\max_t P_t(M)-\min_{y,g}P_g(y),\qquad
 \rho>\theta+\tau.
\]
These suffice by \(Y_t(x)\le x\) and \(b>0\).

The arithmetic uses [binary64 intervals](../uniform-small/interval.hpp).
Both roots are bracketed by directed residual signs. The logarithm
in **reduced** writes its argument as \(2^j r(1+t)\) with
\(r=1+i/256\), \(0\le t\le1/256\). Directed MPFR supplies the dyadic
knot logs, and the alternating series at \(t\) is enclosed by degrees
5 and 6. The cached upper \(J_g\) uses an upper ratio \(r_g\), valid
since \(W_\sigma\ge W_{2+y}\). Each first-row box is either excluded
by the two necessary conditions or certified by a downward strict
test of (1), with upper pressure loss and a lower coefficient of \(A\).

Run **sh replay.sh** here with C++17, MPFR, GMP and pkg-config.
The [complete log](separate.log) covers 422 input counts, 3,818
closed slabs including subdivisions, and 6,969,420 terminal boxes.
An optional pair of arguments restricts the range of \(n=d-1\).
This is a computer-assisted proof outside Lean.
