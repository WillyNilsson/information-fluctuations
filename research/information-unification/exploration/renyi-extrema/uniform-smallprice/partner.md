# Audit of the partner interpolation in the ordinary two-type count

The [ordinary two-type count](../uniform-separate/separate.md),
[exceptional-owner variant](../uniform-owner/owner.md) and
[nonpositive-column count](../uniform-noowner/nonpositive.md)
use the first repair below. It corrects a false interpolation
claim in an earlier formulation of the count.

## Issue

On a partner interval let \(y>0,\ s=2+y,\ W=W_s\) and
\[
  Y=(y+h)\psi(y)-h,\qquad J=W_\sigma+\psi(y)(W-W_\sigma).
\]
Here \(\psi\) is nonnegative, nondecreasing and concave on the piece,
and \(Y\) convex. Although \(J\) decreases, it need not be convex in
\(y\). Indeed, at each fixed \(t>0\) the low satisfies \(U_t\to0\)
at large price \(m\), so
\(W_t=m+1-t+o(1)\). Hence
\(J=m-1-Y+o(1)\). On any piece where \(Y\) is strictly convex,
\(J\) violates the midpoint convexity requirement at sufficiently
large price. The cross term \(2\psi'W'\) in the second derivative
has negative sign.

## First repair using monotone potentials

If \(P\) is nondecreasing on each type's knot list, there is no
need to change the inequalities at the knots. Verify this property
on every proposed list. Interpolate \(P\) linearly in \(y\) as
before, but interpolate the partner coefficient \(\beta\) linearly
in \(Y\). At the partner knots its values are as before, independent
of the slab variable \(h\).

At each fixed \(h\), the coordinate \(Y\) increases strictly since
\(\psi>0\) and \(\psi'\ge0\). As a function of \(Y\), \(J\) is convex
on each piece. In fact
\[
 J''Y'-J'Y''
 =\psi W''Y'
 +(2(\psi')^2-\psi\psi'')
      \bigl((y+h)W'-(W-W_\sigma)\bigr)\ge0
\]
where primes denote \(y\) derivatives. The last bracket is
nonnegative by convexity of \(W\) in the multiplier and the tangent
at \(s=2+y\) evaluated at \(\sigma=2-h\). The derivative formula
also follows by expanding the two products. Since \(Y(y)\) is
convex increasing, its inverse is concave. Hence \(P(y)\) as
a function of \(Y\) is concave on each piece by the sign of the
knot increment. Thus the partner residual is concave in \(Y\).

In the certificate, interpolate in \(h\) at fixed partner knots
before interpolating in the partner. Then at each fixed \(h\)
interpolate across the partner pieces in \(Y\). All price and first
row steps apply as before, since \(\beta(Y)\) is fixed when the
first row varies. The upper ray continues to use constant \(\beta\).
The averaging proof needs only \(\beta\ge0\), which this preserves.
If desired one can first enforce increasing knot lists on proposed
potentials and run the original checks with the enforced lists.

### A direct convexity proof

The same partner step follows by taking a weighted average. In
this version the pressure value can be any convex function of the
multiplier. At fixed \(h\) take two points \(y_0,y_1\) on the same
piece, with \(\psi_i=\psi(y_i)\) and \(Y_i=(y_i+h)\psi_i-h\).
Let \(\alpha,\beta\ge0\) sum to one and choose \(y_*\) with
\(Y(y_*)=\alpha Y_0+\beta Y_1\). Since \(Y\) is convex increasing,
\(y_*\ge\alpha y_0+\beta y_1\). Since \(\psi\) is concave
nondecreasing, \(p=\psi(y_*)\ge q=\alpha\psi_0+\beta\psi_1\).
The interpolation identity for \(Y\) then gives
\[
 p(2+y_*)=\alpha\psi_0(2+y_0)+\beta\psi_1(2+y_1)+(p-q)\sigma .
\]
All three weights are nonnegative and sum to \(p>0\). Convexity
of \(W\) bounds \(p W_{2+y_*}\) above by the same weighted sum
of values of \(W\). Adding \((1-p)W_\sigma\) gives
\(J(y_*)\le\alpha J(y_0)+\beta J(y_1)\) as required.

## Second repair using a charge

This option is independent of the signs of potential differences.
Use the original knots and both interpolants in \(y\). At each
endpoint price and shift, and for neighboring partner knots \(a,b\)
of the same type, set
\[
  E=(\psi(b)-\psi(a))(W_{2+a}-W_{2+b}).
\]
Increase each endpoint's upper pressure by \(E/4\). At a knot with
two neighbors the maximum of the two charges suffices. Indeed with
\(y=(1-t)a+tb\) one has
\[
  J(y)\le(1-t)J(a)+tJ(b)+t(1-t)E .
\]
This follows from the lower chord for \(\psi\), the upper chord
for \(W\), and \(W-W_\sigma\le0\), by expanding the product of the
chords. The \(E\) term is nonnegative. Thus the charged knots
certify the original residual on the entire partner interval.
Interpolate in partner at the endpoint prices and shifts first,
then use the original convexity of the true \(J\) in each of price
and shift separately. The price and first-row steps need no other
changes. A looser valid substitute for \(W_{2+a}-W_{2+b}\) in the
charge is \(\min\{W_{2+a},b-a\}\), using
\(-\partial_s W_s=\varphi(U_s)\le1\).

## Localized version

The two repairs can be combined. Interpolate \(\beta\) in \(Y\)
only on the pieces where \(P\) is nondecreasing. On any remaining
piece interpolate \(\beta\) in \(y\) and pay the pressure charge
there. The two definitions agree at the knots. First fix the
partner piece and the endpoint price. On the nondecreasing pieces
interpolate in \(h\) at the knots, then in \(Y\) at true \(h\).
On the other pieces interpolate the charged bound in \(y\) at
the shift endpoints, then in \(h\) using the true pressure.
This handles the case of only a few downward potential steps.
