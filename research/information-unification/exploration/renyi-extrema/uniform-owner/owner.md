# An exceptional owner separated from the next multiplier

Use the notation of [the ordinary two-type count](../uniform-separate/separate.md).
Let \(d=n+1,\ 2\le n\le423\). There are positive masses \(p_i\)
of sum one, \(s_0=\sigma=2-h,\ 0<h\le .75\), and
\(s_i=2+x_i,\ x_i\ge h+.04\) for \(i>0\). Suppose
\[
 V=\sum p_i s_i\le75,\qquad
 \sum_i p_i[(r_i-1)^2-s_i\varphi(r_i)]\le0
 \quad (r_i\ge0,\ \sum_i p_i r_i=1).
\]
Assume the exceptional row 0 has a positive-price high contact. Each
ordinary row has a selected high contact at price at least \(1/20\)
satisfying [the necessary row comparison](../uniform-input/nonpositive.md)
\(2+x_i<J(H,U_\sigma)\).
We prove
\[
                V<\max(E_{n-1},B_{n+1}).
\]

## A common bound on the mass ratio

At the exceptional high, write \(1+r\) for the exceptional entry and
\(1-z\) for an ordinary entry with multiplier \(2+y\), where \(r>0\),
\(0<z<1\). The common price gives
\[
 (2+y)(-\log(1-z))-2z=2r-(2-h)\log(1+r).
\]
The lower bounds \(-\log(1-z)>2z/(2-z)\),
\(\log(1+r)>2r/(2+r)\) follow by differentiation. With \(t=z/r\)
we obtain
\[
 \frac{t(y+tr)}{2-tr}<\frac{h+r}{2+r},
 \quad
 (t^2+t)r^2+[2t^2+(y+h)t-2]r+2(ty-h)<0.                    \tag{1}
\]
In particular \(t<1\) since \(y>h\). For any proposed \(0<T\le1\),
if \(Ty>h\) and \(B=2T^2+(y+h)T-2\) is nonnegative or satisfies
\(B^2<8(T^2+T)(Ty-h)\), then \(t<T\). Indeed the quadratic is
everywhere positive on \(r\ge0\), and increasing in its ratio
argument at fixed \(r>0\).

For interpolation, maximize the resulting upper bound for \(y\)
over \(m=2+r\ge2\). This gives \(y<F_h(t)\) where
\[
 F_h(t)=
 \begin{cases}
  2/t+4+2t-h-2(1+t)\sqrt{2(2-h)/t}, & t\le1-h/2,\\
  h/t,& t\ge1-h/2.
 \end{cases}
\]
Indeed before maximizing, the expression is
\(2/t+4+2t-h-(1+t)[m+2(2-h)/(tm)]\).
On \(0<t<1\), \(F_h\) decreases strictly from infinity to \(h\).
At the join the values and derivatives agree. Thus
\(\Psi_h(y)=1/(1+F_h^{-1}(y))\) is increasing for \(y>h\).
It is concave. In the first branch,
\[
  t^3[(1+t)F_h''+2F_h']
  =4+4t^3-\tfrac12\sqrt{2(2-h)t}\,(3t^2-2t+3)>0
\]
since \(3t^2-2t+3\le4\). The same sign is immediate for \(h/t\).
Hence \(F_h(t)\) is convex as a function of \(1/(1+t)\), which
proves concavity on inversion. The test following (1) certifies
\(1/(1+T)\le\Psi_h(y)\) because it rules out the inequality even
at the maximizing \(m\).

## Uniformity on a slab

On \([h_0,h_1]\) let \(R\) denote the binary64 constant
\(.039999999\), slightly below .04. Let \(u\) be the lower enclosure
of \(h_1+R\) and \(l\) that of \(h_0+R\).
We want a piecewise affine lower bound \(\psi_1(y)\) on
\(1/(1+t)\) for all permitted \(y\ge l\) and all \(h\) in the slab.

* On \([l,u]\) use the smaller of the two lower bounds from (1) at
  \((h_1,u)\) and \((0,R)\). To see this, one can replace \(y\)
  in (1) by \(h+R\), since the expression increases with \(y\).
  The new polynomial is affine in \(h\). Its positivity at the
  proposed ratio at \(h=0,h_1\) thus suffices. Rounding \(h_1+R\)
  down makes this test stricter.
* To the right of \(u\), replacing \(h\) by \(h_1\) weakens the
  first inequality in (1). Bound \(\Psi_{h_1}\) below at each
  additional knot by the polynomial test. Use the chords between
  consecutive values, valid by concavity, and a constant extension
  beyond the last knot \(M\), valid by monotonicity. Check that the
  chosen values are nondecreasing and \(\psi_1(M)\ge M/(M+2)\).

Write \(r_g=1/\psi_g-1\). Balance of this exceptional contact gives
\(p_0=\sum_{i>0}p_i z_i/r\le\sum_{i>0}p_i r_1(x_i)\).
For the lower type take \(r_0(y)=h_0/(y+\delta)\), with
\(\delta\) the upper enclosure of \(h_1-h_0\). As in the
[two-type count](../uniform-separate/separate.md), the second
variation at the constant column gives
\(\sum_{i>0}p_i r_0(x_i)\le h\sum_{i>0}p_i/x_i\le p_0\).
These two types therefore bracket the true mass, with a single
choice of mixing weights for the entire argument.

## Verification of the count

Use inequality (1) of the [two-type count](../uniform-separate/separate.md)
unchanged. The upper type now has a piecewise affine, nondecreasing
\(\psi_1\). On each piece \(Y=(y+h)\psi_1(y)-h\) is increasing
and convex. Only the extension beyond \(M\) needs \(Y'\le1\),
which holds there. For the lower type the same properties follow
from the original formulas.

At partner knots interpolate in \(h\) first. On each partner piece
interpolate \(\beta\) linearly in \(Y\) at the resulting fixed
\(h\), keeping \(P\) affine in \(y\). The check requires
nondecreasing \(P\) on each type. Hence \(P\) is concave as a
function of \(Y\). The partner term \(J=W_\sigma+\psi(W_{2+y}-W_\sigma)\)
is convex **in \(Y\)** by the [derivative identity](../uniform-smallprice/partner.md).
In detail, with \(W=W_{2+y}\) and primes denoting \(y\) derivatives,
\[
 J''Y'-J'Y''=\psi W''Y'
 +(2(\psi')^2-\psi\psi'')\bigl((y+h)W'-(W-W_\sigma)\bigr)\ge0
\]
by the tangent bound for \(W\) in its multiplier. This proves
the required concavity of the residual in the new coordinate.
Convexity of \(J\) in \(y\) can fail at large price and is not used.

In the first-row interpolation, for either type, subtract from
the midpoint tangent to \(\Delta\) the charge
\[
  \frac{\partial_x\Delta\,(x_r-x_l)
             [\psi_g(x_r)-\psi_g(x_l)]}{4\psi_g(x_l)}.
\]
It covers the product-of-chords error just as in the two-type count.
The two original necessary contact tests are retained. The additional
test discards boxes if \(2+x\ge J(H,U_\sigma)\) throughout. The
reciprocal integral in [the row comparison](../uniform-input/nonpositive.md)
shows \(J\) increases in both variables. Use upper bounds for the
high at the largest \(x\) and price and for the low at \(h_0\) and
the smallest price. All tests are made by directed enclosures.
Only the proposal routine uses unverified floating-point optimization.

