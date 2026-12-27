# An exceptional multiplier below five quarters

Consider a global maximizer with $d=n+1$ positive input masses,
$2\le n\le423$, and $d$ independent ordinary cost columns of positive
scale in the [cone problem](../uniform-cone/quadratic.md). Use the
dual multipliers $s_0=\sigma=2-h<2$ and $s_i=2+x_i>2$ otherwise.
This note proves
\[
  \sigma\le5/4\quad\Longrightarrow\quad
  V=\sum p_i s_i < \max(E_{n-1},B_{n+1}).
\]
Thus this case is impossible at a maximum. An essential point is
that $\sigma$ may even be negative. The argument for a missing
positive contact below is needed in that case.

## The conditional law

Take $K$ equal to the larger of the two lower bounds from the
[certified slope file](../uniform-small/all.log) and
$B_{n+1}=(n-1/n)/\log n$ evaluated downwards. Suppose $V\ge K$.
The [dimension theorem](../uniform/classification.pdf) gives
$V\le K_1(n+2)<\min(70,K+1)$ by padding the columns. The
numerical comparisons are checked by **init**. Condition on the
ordinary rows by setting
\[
 Z=p_0/(1-p_0),\qquad \mu_i=p_i/(1-p_0),\qquad M=\sum_{i>0}\mu_i s_i.
\]
We have
\[
 \frac h{M-2}\le h\sum_i\frac{\mu_i}{x_i}\le Z
 =\frac{M-V}{V-2+h}\le\frac{M-K}{K-2+h},\qquad Z<1.72.       \tag{1}
\]
Use Jensen, the Hessian at one and the bound $p_0\le 1-1/e$
from the [quadratic note](../uniform-cone/quadratic.md). In
particular $M\ge K+h$ by factoring the difference of the outer
products as $(M-K-h)(M-2+h)$. For $h\le2$, $M<3(K+1)$.
For $h\ge2$ the [origin identities](../uniform-input/origin.md)
give $h\le(e-1)(V-1)<200$, whence $M=V+Z(V-2+h)<6(K+1)$.

Use the notation of [the contact test](../uniform-input/contacts.md).
At price $l\ge0$ put
\[
 z_t=1-U_t,\quad W_t=l+(2-t)z_t-z_t^2,\quad
 G_s=(H_s-1)(H_s+1-s)-l,\quad
 \Delta_s=(H_s-U_s)(H_s+U_s-s).
\]
$H_s$ is the high root for $s>2$, $U_t$ the low for $t>0$.
Take right limits at zero price, and $U_t=0$ for $t\le0$.
Balancing the exceptional low at zero price with row $i$ gives
$p_iG_{s_i}(0)\ge p_0 W_\sigma(0)$. Thus
$x_iG_{s_i}(0)\ge h W_\sigma(0)$ by the Hessian. The left side
increases in $s_i$ and the right side increases in $h$.
On a slab $h_0\le h\le h_1$, **pricefloor** uses this necessary
condition at $h_0$ to verify a strict lower bound $s_i>s_*>2.65$.

## Counting the ordinary rows

When $0<\sigma\le1.25$, select on each ordinary row a strong
contact with the strict priced comparison of
[the nonpositive-price test](../uniform-input/nonpositive.md),
Section 1. Its price can be taken positive. Indeed all strong
contacts are positive except for a possible nonpositive one at
the minimum multiplier, and the proof in that note shows that
such an exception cannot give the strict comparison.
For $\sigma\le0$ choose the largest entry on each ordinary row as in
[the origin note](../uniform-input/origin.md). If its price is
positive the same strict comparison holds because $H_s>s$.

Write $s=s_i$, $H=H_s$, $Y=H-U_s$ at a chosen positive price $l$.
Use $j=3$ for $0\le l\le3$ and $j=0$ for $l\ge3$, either at 3.
By the equality and balance of the contact,
\[
 \mu_i D=\mathbb E_\mu J(t),\quad
 D=\Delta_s+jY,\quad
 J(t)=W_t+jz_t+Z(W_\sigma+j z_\sigma).                          \tag{2}
\]
Each partner $t$ is an ordinary multiplier. Necessary conditions are
\[
 l+1-70\le H,\quad
 H+1-s-l/(H-1)\le W_\sigma/z_\sigma,\quad
 s<J_*(H,U_\sigma)=\frac{(H-U_\sigma)^2}
                     {H-U_\sigma-U_\sigma\log(H/U_\sigma)}.       \tag{3}
\]
The rightmost expression is $H$ at $U_\sigma=0$. Use $W_t\ge
l+1-t$, $p_i\Delta_s\le p_i H^2\le H$, then the
[quotient bound](../uniform-low/strict-charge.md) by averaging
over nonowners, then the strict comparison. The quotient increases
in $l$ and decreases in $\sigma$, by the formula in that proof
and monotonicity of $z$ (for $\sigma\le0$ use $l+1-\sigma$).
$J_*$ increases in both variables by its reciprocal integral in
the nonpositive-price test.

A chosen nonpositive price is possible here only when $h\ge2$.
The [origin bounds](../uniform-input/origin.md) imply
\[
 s>4.92,\quad h>1+\varphi(s/2),\quad
 s<2+(M-2)Z,\qquad \mu_i(s-1)\le Z.                             \tag{4}
\]
The third uses $p_0>x_i\sum_{j>0}p_j/x_j$ and Jensen.
Use $D=s-1$ and $J(t)=Z$ in this case. Thus (2), weakened to
$\mu_iD\le\mathbb E_\mu J(t)$, always holds.

## A strict supporting inequality

For each slab in $h,M$ choose a positive reference $m$, and put
$c=m/n$. The check constructs piecewise affine $P=P_M,\beta$ on
the ordinary multiplier axis with $0\le\beta\le\tau$. For each
admissible $s,l$ it proves that there exist $f\ge0,\ 0\le a\le\theta$
independent of $t$ with
\[
  2f-f^2\frac{J(t)}{cD}-m-P_M(s)+P_M(t)
     -\beta(t)(s-M)+a(M-t)>0.                                \tag{5}
\]
Indeed, average in $t$ with law $\mu$. By (2) or (4) the first
two terms are at most $c/\mu_i$ by completing the square.
Average over the owner $i$ with the same law. The first two terms
now give at most $nc=m$, the potential differences cancel, and
the last two corrections average to zero by definition of $M$.
This contradicts strict positivity, proving the result.

The rest specifies the computer-assisted proof of (5). In
[outer.cpp](outer.cpp), **propose** merely chooses endpoint
potentials and the constants. The acceptance tests below do not
depend on any accuracy of that optimization. The finite knot
abscissae, $m,\tau,\theta$, endpoint potentials and values of
$\beta$ are interpreted as their parsed or calculated binary64
numbers. $c=m/n$ is the exact quotient. On the final ray beyond
the last knot $B$ use slope $\theta$ for $P_M$ and constant
$\beta$. Interpolate $P_M$ linearly in $M$ on each slab
$[M_0,M_1]$. Each slab can have separate test data.

### Upper bounds for the extra terms

For (2) use the following upper bound on the exceptional part of
$J$ by (1),
\[
 (M-K)\left[
    \max_{b=h_0,h_1}\frac{W_{2-b}}{K-2+b}
       +j\frac{z_{2-h_1}}{K-2+h_0}\right].
\]
The ratio test at the endpoints follows because the numerator is a
supremum of affine functions of $b$, and the denominator is positive
affine. For $h\ge2$ an alternative bound used on some full slabs is
$M-K+1.72\max(0,l+1+j-K)$, since $W_\sigma=l+1-\sigma$ and
$Z(K-\sigma)\le M-K$. For (4), use $1.72$ or
$(M-K)/(K-2+h_*)$ where $h_*$ is a lower bound for $h$ on the
box using $h_0$ and (4). These replacements apply to whole boxes.
For positive prices the upper bounds depend affinely on $M$.
In particular no choice of the unknown value of $h$ is needed.

### Corner tests

The finite check partitions the first variable at consecutive knots
and uses price intervals on each piece. A box can be excluded by
(3) or (4), using monotonicities above and interval bounds for the
roots. Otherwise **corner** and **prove** use these rules.

* In $t$ knots suffice. $W_t$ is convex, and when $j=3$, $W_t+3z_t$
  is convex too on $t\ge2.65$, $0\le l\le3$. To see this let
  $u=U_t,\ v=-\log u,\ b=t-2u$. Its second derivative is
  \[
       \frac{uv}{b^3}\,[vb^2-3(tv-2b)].
  \]
  For $u\ge1/4$, $v\le2(1-u)$ by the endpoint test and concavity
  of $2(1-u)+\log u$, so $tv\le2b$. For $u<1/4$, $b>2.15$ and
  $tv-2b=l+2+2u-2t\le .20$, again sufficient. On the final ray
  the expression in (5) cannot decrease since $J$ decreases and
  $a\le\theta$.
* Replace $\Delta_s$ by its midpoint tangent in $s,l$, using the
  [joint convexity and derivative formulas](../uniform-ordinary/ordinary.md).
  When $j>0$, bound $Y$ from below at each endpoint price by
  its left value plus a lower bound on
  $\log H/(2-s/H)-U_s(-\log U_s)/(s-2U_s)$ times the displacement
  from the left. The code uses monotonicity of the roots in $s$,
  and $-\log U_s=(l+2-2U_s)/s$. Interpolate in price by concavity
  of $Y$ in $l$. Thus $D$ has a positive bilinear minorant checked
  at all corners. For (4) simply use $s-1$.
* At each partner knot use upper endpoint values of $W_t$ and
  the endpoint maximum for the extra $W$ ratio, interpolating in
  price by convexity. For the concave functions $z_t,z_{2-h_1}$,
  add to both endpoint values the chord error allowance
  $(l_1-l_0)(z'(l_0)-z'(l_1))/4$. This follows by writing the
  interpolation error as the product of the two linear weights
  times the length and the difference of two secant slopes.
  Use $z'=U_t/(t-2U_t)$ at positive multipliers, zero otherwise.
  The resulting majorants are used at the test corners.
* At a fixed first endpoint use one $f$ for both prices and both
  means. At each price use $a_0\ge a_1$ for the lower and upper
  means. These choices must work for all partners. The routine
  **prove** searches for these numbers, then checks the inequalities
  strictly, with the value rounded down. First interpolate $a$ in
  $M$. The product $a(M)(M-t)$ is concave, and all other terms with
  the stated replacements are affine in $M$. Then interpolate $a$
  in price with weights proportional to the linear weights times
  the endpoint minorants of $D$. Multiplying (5) by that minorant
  justifies this step. Finally interpolate $f,a$ linearly in $s$
  at fixed price and mean, using convexity of $f^2/D$ and the
  nonnegative majorant of $J$, independent of $s$.
  At a new first-coordinate knot the potential is rounded upwards,
  which strengthens the required inequality.

An open box at either subdivision limit is a failure of that
candidate certificate. Mean slabs can then be bisected and retried.
A run cannot pass with an unproved slab.

### Price ceilings and the last ray

At the top price $l_*$ of each finite piece with right endpoint
$s_r$, the check requires $H_*=l_*+1-70>s_r$ and
$H_*-s_r\log H_*>71$. By (3), a price beyond this ceiling would
give $H\ge H_*$ and contradict
$H-s\log H=l+2-H\le71$ by monotonicity above $s$.

For $s\ge B\ge750$, (4) is impossible by $\varphi(s/2)>200$.
Use (2) with $j=0$ at any positive price. Then
\[
 J(t)\le F(l+200),\qquad F=1+(M_1-K)/(K-2+h_0)
\]
or take an upward bound for $F$. This uses $W_t\le l$ for $t\ge2$,
and $W_\sigma\le l+h$. Since $2(s-1)-s\log s<0$, we have $b=H/s>1$.
Let $u>1$ be the larger root of $u-\log u=\log B-1-200/B$.
Then
\[
 (l+200)/s\le2b-\log(Bb)+200/B\le b(b-1)/u .
\]
The right side minus the middle has derivative
$(2b-1)(1/u-1/b)$ and vanishes at its minimum $u$.
Since $\Delta_s\ge H(H-s)$, the first two terms of (5)
sum to at least $\kappa s$ for $f=\kappa s$ and
$\kappa=c u_0/F$, with $u_0$ any positive lower bound on $u$.
Use eight iterations adding the log of the preceding iterate to
$\log B-1-200/B$, starting at this constant. The strict checks
\[
  \kappa>\tau+\theta,\qquad
  B(\kappa-\tau)>m+\max_M P_M(B)-\min_{M,t}P_M(t)
\]
prove (5) with $a=0$. The extrema in the checks use only endpoint
means and knots.

## Replay

From this directory use C++17, pkg-config, MPFR and GMP.
The first command covers all $n=2,\ldots,423$ and the next two
restrict $n=d-1$.

~~~sh
sh replay.sh
sh replay.sh 71 74
sh replay.sh --mpfr 72 72
~~~

See [the full log](complete.log). The arithmetic assumptions are
those of [the relaxed comparison](../uniform-small/relaxation.md).
The log routine uses dyadic reduction, MPFR for the knot logs,
then the alternating series through orders 5 and 6 on $[0,1/256]$.
Ordinary floating point guesses for roots are accepted only after
the required directed residual signs. The optional MPFR switch
changes elementary operations in the shared interval header.
Explicit adjacent binary64 bounds in the inner loop remain in use.
This proof is computer-assisted and is outside Lean.

