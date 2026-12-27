# The negative multiplier relative to two, with an active quadratic direction

**Theorem.** In [the unlimited-output cone](quadratic.md), let \(d=k+2=n+1\)
be the input count, \(1\le k\le422\). Suppose the dual has
\(s_0=\sigma=2-h<2\), the quadratic direction is active, each of the
other \(n\) indices admits a contact with a positive price and a high
there, and \(V=\sum_i p_i s_i\le E_n\). Then
\[
 V<\max(E_{n-1},B_{n+1}),\qquad B_{n+1}=(n-1/n)/\log n .
\]

This excludes the signed quadratic branch of a maximizing independent
basis. Indeed, [the exceptional-row result](../uniform-input/exceptional.md)
gives the contacts. Removing the active quadratic column leaves \(n\)
columns in the [relaxation](../uniform-small/relaxation.md), exactly with
gain \(V-2\). This gives \(V\le E_n\). If \(n=423\), the relaxation
already gives \(V\le E_{423}< B_{424}\). The theorem assumes the contacts.
It makes no assertion about bases without a quadratic component.

Use [the near-two exclusion](smallh.md) for \(0<h\le .1\) and
\(8\le n\le73\). The [near-two extension](secants.md) covers the other
input counts at these small shifts. The remainder of this note proves
the theorem for \(.1\le h<2,\ 2\le n\le422\).

## 1. Probability law and the smallest multiplier

Write \(s_i=2+x_i\) for \(i>0\). By [the null identities](quadratic.md),
\(0<h<2,\ x_i>0\) and
\[
 \nu_i=p_i(1+h/x_i)\quad(i>0),\qquad
 E_\nu x=V-2+h,\quad
 \min_i x_i\le 2h/(2-h),\quad V\ge\sigma+2h/\sigma .
\]
Thus \(\nu\) is a probability law. In particular
\(h\le 2-4/(E_n+2)\). The quadratic obstruction of
[the exceptional-row result](../uniform-input/exceptional.md) gives
\(\varphi(1+x_i/2)>\varphi(1-h/2)\). Hence
\(x_i>h+h^2/6\). Indeed, for \(0<t<1\), subtract
\(\varphi(1+t+t^2/3)\) from \(\varphi(1-t)\).
The difference and its derivative start at zero. Its second derivative
is positive by bounding \(\log(1+t+t^2/3)\le t+t^2/3\), then multiplying
by \((1-t)(1+t+t^2/3)\). This gives the lower bound
\(t^2+8t^3/9+10t^4/27+2t^5/27\).

### Optional correction on a small interval

For \(8\le n<90,\ .1\le h\le .24\) use the following additional fact.
For a minimum \(x_a\), every other ordinary \(y=x_j\) exceeds .532.
To see this use the law \(\eta_i=p_i h/(p_0 x_i)\) and
\(T(v)=(2+v)h^2/(\sigma v^2)\), so \(E_\eta T=1\) by the cubic equation.
Write \(x_a=w h\). If \(x_a\le y\le .532\), upper bounds \(Q_a,Q_j\)
on \(p_0/p_a,p_0/p_j\) give the necessary conditions
\[
 1/(w Q_a)+h/(yQ_j)\le1,\qquad
 T(wh)-\frac{h}{y Q_j}\big(T(wh)-T(y)\big)\ge1.
\]
[The singleton test](singleton.cpp) rules this out by directed intervals
on \(h,w,y\), using \(1+h/6\le w\le 2/(2-h)\). It covers even the
slightly larger range from the binary64 value .09999 through .35.
For each ratio upper bound it proposes \(Q\) and \(0<r<Q\), then
verifies the two endpoint signs by the binary test in [smallh.md](smallh.md),
using the box's upper \(x_i\) and lower \(h\) for the least favorable signs.

Put \(L=(\sum_{j\ne0,a}p_j/x_j)/p_a\). The general contact bound in
[quadratic.md](quadratic.md) gives \(L>1/2\), and for \(n\le73\) we
have \(L>.595\). For the latter, if \(L\le.595\), then
\(q=p_0/p_a=h/x_a+hL\le 1+.24L\).
The Cauchy estimate of [smallh.md](smallh.md) gives
\(1/p_a\le 2(1+q)+15.3L<13.5\), since \(E_{73}<17.3\).
Thus the same .84 Young inequality and the same contact calculation there
apply. They use only \(h/x_a\le1\) and a high at most 13.5.

Define
\[
 R(x_a)=-\iota,\quad R(y)=1/(h+y)\ (y\ne x_a),\qquad
 \iota=\begin{cases}.297&n\le73,\\ .25&n>73.\end{cases}
\]
Then \(E_\nu R=p_a[L-\iota(1+h/x_a)]>0\). In the comparison below
\(\rho=.16\) when the correction is used. Elsewhere take \(\rho=0\)
and ignore \(R\).

## 2. A directed comparison

For each ordinary index \(i\) take one contact with price \(m>0\)
and high \(H\) there. Use the high and low roots of
\(2(r-1)-t\log r=m\), with \(s=2+x_i\) on the high, low \(U_t\)
and \(u=U_s\). Write \(z_t=1-U_t,\ W_t=m+(2-t)z_t-z_t^2\),
\(\Delta=(H-u)(H+u-s)\). Balance and equality give the identities
in [smallh.md](smallh.md). In particular
\[
   p_i\Delta=\sum_jp_j W_{s_j}= E_\nu J(y,h),
 \qquad J(y,h)=\frac{y W_{2+y}+h W_{2-h}}{y+h}.
\]
The two constraints used to prune boxes are
\[
  m+1\le H+E_n,\qquad H-1-x_i-\frac m{H-1}\le\frac{W_\sigma}{z_\sigma}.
\]
For the first use \(W_t\ge m+1-t\) and \(p_i\Delta\le H\).
For the second exclude the high index and use the monotone quotient
in [the low-row estimate](../uniform-low/strict-charge.md).
The quotient there increases in price and decreases in the multiplier,
so the pruning bound uses the upper price and lower multiplier.
At fixed price \(H\) increases with \(x_i\). The program uses its lower
enclosure at the lower corner and the upper \(x_i,m\) in the subtractions.

Let \(K\) be a lower bound for \(\max(E_{n-1},B_{n+1})\) and
\(b_h=K-2+h\). Assume \(V\ge K\), so \(E_\nu x\ge b_h\). For an arbitrary
\(b_*>0\) put \(c=b_*/n\). With \(x=x_i\) write
\(D=\Delta/(1+h/x)\). Then
\[
  T_i=\frac{cD}{E_\nu J(y,h)}=\frac c{\nu_i},\qquad E_\nu T_i=b_* .
\]
All \(T_i\) are positive. We give functions \(P,\beta\), with
\(\beta\ge0\), and for each first row \(f,a\ge0\) such that at every
allowed partner \(y\),
\[
 2f - \frac{f^2 J(y,h)}{c D}
 -b_* -P(x)+P(y) -\beta(y)(x-b_h)+a(b_h-y)-\rho R(y)>0. \tag{1}
\]
Averaging first in the second row replaces the first two terms by
\(2f-f^2/T_i\le T_i\). Averaging also in the first row cancels the
potentials and makes all the corrections nonpositive. This contradicts
\(E_\nu T=b_*\).

## 3. Certificate construction and interpolation

[pressure.cpp](pressure.cpp) covers the indicated dimensions and shift
intervals. Each slab \(h_0\le h\le h_1\) uses the lower \(K\) and upper
\(E_n\) obtained from [the witness log](../uniform-small/all.log) and
the explicit \(B_{n+1}\) formula. A convenient \(b_*\) is the binary64
midpoint proposal for \(b_h\). The functions \(P,\beta\) are continuous
piecewise affine, constant on the first piece. At and beyond the last
knot \(M\), extend \(P\) linearly with slope \(\theta>0\), and \(\beta\)
constantly. The check confirms \(0\le\beta\le\tau\).
The routine **propose** constructs \(P\) by damped updates on a
finite mesh. These sample approximate costs \(T_i\) against one- and
two-point partner laws with prescribed or larger mean, then normalize
the potential by a constant. No optimality or convergence property of
this search is used. Only the subsequent interval tests certify (1).

### Partners

For each fixed price, \(W_t\) is nonincreasing and convex in \(t\),
being the maximum on \([0,1]\) of the affine-in-\(t\) priced objectives.
In the same way it is convex in price. Use the nontrivial lower root
at price zero for \(t<2\), and \(U_t=1\) for \(t\ge2\).
Consequently \(J\) is nonincreasing and convex in \(y\),
nondecreasing and convex in \(h\), and convex in price separately.
For example its second derivative in \(y\) is
\[
  \frac{y W''_{2+y}}{y+h}
  +\frac{2h}{(y+h)^2}
       \left(W'_{2+y}-\frac{W_{2+y}-W_{2-h}}{y+h}\right)\ge0 .
\]
For \(h\), interchange \(y,h\) and reflect the argument of \(W\)
about 2. Thus testing (1) at partner knots suffices on each regular
piece, since \(R=1/(h+y)\) there when used. It also suffices beyond
\(M\) because \(a\le\theta\).

On the first piece replace \(y\) in \(J\) by
\(h(1+h_0/6)\), a lower bound. This gives
\[
 \widehat J(h)=\frac{w_0 W_{2+w_0 h}+ W_{2-h}}{1+w_0},
 \qquad w_0=1+h_0/6 ,
\]
again convex in price and in \(h\) separately.

For a regular first row the product \((1+h/x)J(y,h)\) is convex in
\(h\) at each fixed regular partner by positivity and monotonicity.
The additional cost \(R(y)\) is also convex for a regular partner and
constant on the first piece. At a first-piece partner we need a little
care, since \(\widehat J\) itself can decrease. We claim the chord
through the two endpoint values of \((1+h/x)\widehat J(h)\)
majorizes \((1+h/x)J(y,h)\) at every allowed \(y\).

Indeed write \(D_0=-W'_{2+w_0 h}\ge0\), differentiating in the
multiplier. Then \(\widehat J'(h)\ge-(w_0-1)D_0\) by convexity of
\(W\). Applying the tangent inequality for \(\widehat J\) at \(h\)
to both endpoints shows that the chord in question falls short of
\((1+h/x)\widehat J(h)\) by at most
\((h-h_0)(h_1-h)(w_0-1)D_0/x\).
On the other hand, convexity and monotonicity of \(W\) give
\[
 \widehat J(h)-J(y,h)
 \ \ge\ \frac{y-w_0 h}{(y+h)(1+w_0)}(W_{2-h}-W_{2+w_0 h})
 \ \ge\ \frac{h(h-h_0)}{6(2+h/6)}D_0 .
\]
Here we used \(y\ge h+h^2/6\). After multiplying by \(1+h/x\)
this covers the possible shortfall because
\((x+h)h/(2+h/6)\ge h_0(h_1-h)\), using
\(h_1\le1.102 h_0\) from the slab schedule. This proves the claim.

### First rows and denominators

The first piece runs from a lower enclosure of \(h_0+h_0^2/6\)
to the upper knot \(x_1\). With the optional correction, \(x_1\)
encloses \(2h_1/(2-h_1)\) from above. The next knot is the binary64
value .53, and the interval in between may be omitted by Section 1.
The second and subsequent pieces when \(\rho=0\), and all pieces
starting at .53 when \(\rho>0\), are called regular here.

Each regular first-row rectangle uses coordinates \(x,m\).
On the first piece instead use \(w=x/h,m\), in the full interval
\(1+h_0/6\le w\le x_1/h_0\), with the sharper upper
\(2/(2-h_1)\) available on the single-minimum branch. The Cartesian
box may include extraneous points. Use the constant potential of
this piece during its check.

On each rectangle take the tangent \(L(x,m)\) of \(\Delta\) at the
midpoint of the enclosing \(x,m\) box. By the Hessian calculation in
[the finite comparison](../uniform-high/finite.md), \(\Delta\) is
jointly convex, with positive derivatives
\(\Delta_x=\varphi(H)-\varphi(u)\) and \(\Delta_m=H-u\).
Write \(l=\partial_x L\). On a regular rectangle subtract from \(L\)
the quantity
\[
 \frac{l h_1(x_r-x_l)^2}{4(x_r+h_1)x_l}.
\]
On a first-piece rectangle subtract instead
\[
 \frac{l h_1(w_r-w_l)^2}{4(w_r+1)w_l}.
\]
Call the resulting affine function \(\bar L\). Positive lower values
of \(\bar L\) at the two row endpoints, times \(\psi=x/(x+h)\)
there, interpolate into a lower bound for \(D\) at fixed \(m,h\).
Indeed \(\psi\) is concave in the chosen row coordinate. The product
of its chord and \(L\) falls below the chord of that product by at
most \((\psi_r-\psi_l)(L_r-L_l)/4\). The displayed correction times
\(\psi_l\) covers this loss. The actual tangent is positive throughout
any accepted rectangle by the endpoint checks.

At a row endpoint and price endpoint, take a lower value \(d\) of
\(\bar L\) at \(h_0\). For regular rows it stays constant. On the first
piece take \(d(h)=d+g(h-h_0)\), with \(g\) a nonnegative lower
enclosure of \(lw\). This remains a lower bound. All these estimates
interpolate linearly in price.

### From the corners to (1)

At each row endpoint the checker seeks a common \(f\ge0\), and a
separate \(0\le a\le\theta\) at each of the two prices. Both are
fixed across the two shift endpoints. The untrusted search eliminates
\(a\) to obtain quadratic constraints on \(f\). The selected numbers
are checked anew by outward arithmetic at every partner knot.

On a first-piece row, replace \(R(y)\) for regular partners by
\(1/(h_0+y)\) when used. The checker subtracts
\[
   \frac{a g(h_1-h_0)^2}{4d(h)}
\]
from the residual at the shift endpoints. Indeed, multiply the
residual using \(D=\psi d(h)\) by \(d(h)\). Here \(\psi=w/(1+w)\)
is fixed in this step. The pressure term is concave in \(h\)
after its minus sign. The only possible positive quadratic term has
coefficient \(g(a-\beta(y)(w-1))\le ga\). The subtraction covers the
linear interpolation error. On regular rows \(d(h)\) is constant.

Now at fixed \(h\) interpolate in price with \(f\) unchanged, and
interpolate \(a\) with weights proportional to the ordinary interpolation
weights times the two denominator bounds. This works by convexity of
\(J\) in price. Finally interpolate the two resulting \(f,a\) linearly
in the first-row coordinate. The numerator \(J\) is fixed in this
step, and \(f^2/D\) is jointly convex. The charged denominator bounds
and the affine potential on the piece prove (1).

### Tails and directed arithmetic

For each finite row piece with right endpoint \(x_r\), the program
selects a price ceiling \(m_*\) and checks that
\(H_*=m_*+1-U>x_r+2\) and
\(H_*-(x_r+2)\log H_*> U+1\), where \(U\) bounds \(E_n\)
from above. Thus larger prices contradict the first pruning constraint
and the high equation.

For first rows \(x\ge M\), use \(a=0,\ f=\kappa x\), where
\(\kappa=c L_0/(1+h_1/M)\) and \(L_0>1\) is a lower bound for
the larger solution to \(L_0-\log L_0=\log M-1\).
The program starts at \(\log M-1\) and iterates the increasing
fixed-point map eight times. The [finite comparison, Section 2](../uniform-high/finite.md)
gives \(\Delta/(m+1)\ge(x+2)L_0\). Since \(J\le m+1\), the first
two terms in (1) total at least \(\kappa x\).
The two scalar checks at the start of **cover** use \(R\le2\) and
ensure this dominates the remaining terms at \(M\) and in slope.

The arithmetic follows [the interval header](../uniform-small/interval.hpp).
The adjacent-binary64 operations in **corner** round the pressure loss
up, all other signed costs up, and the coefficient of \(a\) down.
The final strict sign is evaluated downward. The low and high roots use
untrusted native proposals enclosed by directed residual signs.
For faster sign checks, **reduced** writes a positive input as
\(2^k r(1+t)\) with \(r=1+j/256,\ 0\le t\le1/256\).
Directed MPFR supplies the logarithms at the dyadic knots. The
alternating series at \(t\) is enclosed by degrees 5 and 6.

See [the replay script](cone.sh) and the separate logs of the
singleton and pressure comparisons. This is a computer-assisted proof
outside Lean.

