# A nonpositive additional column

Let \(d=n+1,\ 2\le n\le423\). Use the
[maximizing full ordinary basis](../uniform-input/exceptional.md)
with \(s_0=2-h,\ 0<h\le .75\), all other \(s_i=2+x_i\), and
\[
 h+.04<x=\min_{i>0}x_i<1 .
\]
Suppose at least one column has nonpositive price. Then
\[
            V=\sum_i p_i s_i<\max(E_{n-1},B_d),
            \qquad B_d=(n-1/n)/\log n .
\]

## Reduction to a count

The [weak-column argument](weak.md), the matched comparison for a
strong column, and the [parameter check](../uniform-smallprice/extra.md)
give \(h>.30\) and
\[
     h\sum_{i>0}p_i/x_i\le p_0
       \le h(1+\gamma h)\sum_{i>0}p_i/x_i .
\]
The coefficients \(\gamma=.38,.48,.55,.64\) apply on the four closed
intervals cut by \(.30,.375,.5,.625,.75\). Every ordinary row has a
positive high contact with
\[
  2+x_i < \frac{(H-U)^2}{H-U-U\log(H/U)}
\]
where \(H\) is the high and \(U\) the exceptional low. This follows
from the [strict row comparison](../uniform-input/nonpositive.md),
including if a row has a second strong contact at nonpositive price.
All chosen prices exceed \(.05\). Indeed, the first two tests of
[the small-price scalar comparison](../uniform-smallprice/domain.cpp)
use only the high and low quotients and this strict inequality
when \(x_i\ge h\), \(h\ge .29\). The first excludes \(x_i\ge1\)
at such a small price, and the second excludes \(h\le x_i\le1\).
We use \(V\le75\) as in [the separated comparison](../uniform-separate/separate.md).

On each closed subslab \([h_0,h_1]\), use
\[
 k\ge h_1-h_0,\qquad
 \kappa\ge h_1(1+\gamma h_1),\qquad
 \psi_0(y)=\frac{y+k}{y+k+h_0},\quad
 \psi_1(y)\le\frac{y}{y+\kappa}.
\]
The program uses the upward enclosure of the difference for \(k\)
and downward values of \(y/(y+\kappa)\) at the knots for the second
type. Join its values by straight lines and extend constantly to the
right of the final knot \(M\). This is a lower bound by concavity
and monotonicity of the displayed fraction. Both \(\psi_g\) are
positive and nondecreasing, concave on each piece.
The first knot is below \(h_0+.04\).

Let \(r_g=1/\psi_g-1\). The two sums \(\sum_{i>0}p_i r_g(x_i)\)
bracket \(p_0\). Choose common mixing weights \(q_g\ge0\) of sum one
giving equality in the mixture. Then \(\nu_{ig}=q_g p_i/\psi_g(x_i)\)
is a probability law. With \(Y_g(y)=(y+h)\psi_g(y)-h\) we have
\(E_\nu Y=V-2\). The coordinate \(Y_g\) is increasing and convex
on each piece. For type zero this follows by writing
\(Y_0=y-h_0+h_0(k+h_0-h)/(y+k+h_0)\), and for type one by its
affine \(\psi_1\) on each piece. On the final ray \(Y_g'\le1\).

Write \(b=K-2\) for the lower bound \(K\) of
\(\max(E_{n-1},B_d)\) used by the checker, and fix \(b_*>0\) with
\(c=b_*/n\). At row \(i\) and its chosen price use the high and low
roots, \(W,\Delta\) of [the contact calculation](anchor.md).
For the first type \(t\), and a partner \((y,g)\), put
\[
 D=\psi_t(x_i)\Delta_{s_i},\qquad
 J_g(y)=W_\sigma+\psi_g(y)(W_{2+y}-W_\sigma).
\]
Since \(p_i\Delta_{s_i}=E_\nu J\), the quantity
\(T_{it}=cD/E_\nu J=c\psi_t(x_i)/p_i\) averages to \(b_*\).
For \(V\ge K\), \(E_\nu Y\ge b\). It therefore suffices to prove
\[
 2f-\frac{f^2J_g(y)}{cD}-b_*-P_t(x_i)+P_g(y)
   -\beta_g(y)(Y_t(x_i)-b)+A(b-Y_g(y))>0 .                   \tag{1}
\]
Here \(\beta\ge0\) and \(f,A\ge0\) depend in the latter two cases
only on the first row and price, at fixed \(h\). Average independently
over partners and then first rows. The leading two terms average to
at most \(E_\nu T=b_*\), since \(2f-f^2/T\le T\). The potentials
cancel and the corrections give nonpositive means, a contradiction.

## Partner interpolation in \(Y\)

The [partner-coordinate argument](../uniform-smallprice/partner.md)
matters here. Convexity of \(J_g\) in the raw multiplier need not hold.
Instead require nondecreasing potentials at consecutive knots of
each type. Interpolate \(P_g\) affinely in \(y\) on each piece,
and \(\beta_g\) affinely in \(Y_g\) at fixed \(h\). In the coordinate
\(Y_g\), the inverse \(y\) is concave, so \(P_g\) is concave as well.
Write \(W=W_{2+y}\), \(\psi=\psi_g\). The derivative identity
\[
 J_g''Y_g'-J_g'Y_g''
  =\psi W''Y_g'
    +(2(\psi')^2-\psi\psi'')\big((y+h)W'-(W-W_\sigma)\big)
 \ge0
\]
uses derivatives in \(y\) and convexity of \(W\) in its multiplier,
including the tangent lower bound at \(\sigma\). Thus \(J_g\) is
convex in \(Y_g\). The residual in (1) is concave in the partner
coordinate on each piece. Beyond \(M\), \(\beta\) is constant and
\(P\) has slope \(\theta>0\) with \(A\le\theta\). The expression
cannot decrease there since \(J_g\) is nonincreasing and \(Y_g'\le1\).

## Remaining verification

At fixed partner knots the code tests both endpoints of \(h\)
with common \(f,A\), using separate convexity of \(W_\sigma\)
in \(h\) and price and affinity of both \(Y\)'s in \(h\).
It uses the price and first-row interpolation in the
[separated comparison](../uniform-separate/separate.md). Here the
midpoint tangent to the jointly convex \(\Delta\) on a box
\([x_l,x_r]\times[m_l,m_r]\) is lowered by
\[
 \frac{\partial_x\Delta\,(x_r-x_l)
             [\psi_t(x_r)-\psi_t(x_l)]}{4\psi_t(x_l)} .
\]
Its endpoint lower values times the corresponding \(\psi_t\)
interpolate into a lower bound on \(D\) by concavity of \(\psi_t\)
and the product-of-chords estimate. At each row endpoint the search
uses a single \(f\) across both prices, with a separate \(A\) at
each price. Interpolate \(A\) in price with weights proportional to
the linear weights times the corresponding denominator bounds.
For the first-row step interpolate \(A,f\) linearly, using joint
convexity of \(f^2/D\) and convexity of \(Y_t\). All partner
interpolation can be carried out last, at fixed \(h\).

The upper price check uses \(m+1\le H+75\) as in the separated
comparison. Impossible boxes are pruned by that test, the quotient
test \(G/r\le W_\sigma/z_\sigma\), or the strict row comparison,
with the increasing ratio evaluated at upper \(H,U\). The tails
are as in the separated comparison because
\(r_g\le2/M\) on the final ray, checked at \(M\) for type one.
The only proof obligations for the numerical proposal of the
potentials are the ensuing strict directed tests and the indicated
monotonicity. The input \(K\) uses the downward endpoints in
[the relaxed witness log](../uniform-small/all.log) and the explicit
formula for \(B_d\).

This is a computer-assisted estimate outside Lean. Reproduce in this
directory with C++17, pkg-config, MPFR and GMP by running
**sh count.sh**. The [source](count.cpp) uses the same root brackets,
alternating log enclosure and directed arithmetic as the separated
comparison. An optional pair of arguments restricts \(n=d-1\).

The [complete replay](count.log) covers all 422 values of
\(n=2,\ldots,423\), with 3,833 closed shift slabs and 9,897,634
terminal boxes, including pruned boxes. The [coverage check](audit.py)
verifies the order and completeness of the recorded counts.
