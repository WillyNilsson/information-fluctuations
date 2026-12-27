# A strict signed comparison below the crossover

Throughout this note \(220\le k=d-2\le422,\ n=k+1\). Use
\(B\) for the lower enclosure of \(E_k\) in
[the relaxation calculation](../uniform-small/all.log), in its
stated units of \(10^{-9}\), and \(c=B/n\). Thus \(B\) is the
downward bound on the relaxed slope, including the additive two.
It differs from the value used in the [comparison above the
crossover](../uniform-signed/comparison.md). Keep all notation from
that comparison except as specified here. Decimals are exact rationals.

## Result and how it is used

Suppose a reduced saturated maximizing law uses \(n\) rare columns.
Its slope \(\bar s\) is at least \(E_k\ge B\), by the slack split.
The proof below excludes an optimizer in which every row has a high,
including any repeated column. If a supported all-low row of mass
\(p_0\) occurs, it proves
\[
 p_0\le \begin{cases}
  (.67+1.33s_0)/(7.50+.16s_0)&0<s_0<2,\\
  (.67-.10w)/(7.50+1.03w)&s_0=-w\le0 .
 \end{cases} \tag{1}
\]
In particular \(p_0(2-s_0)<.32\). These inequalities imply all the
inputs in (1) of the [centered exclusion](../uniform-bridge/bridge.md).
For the positive row bound compare by cross multiplication on \([0,2]\),
and for the negative bound use \(w\le6.7\). The excess bound follows
by the negative discriminants after clearing denominators. Thus the
two arguments together exclude every saturated optimizer with \(k+1\)
rare columns. The exact relaxed theorem and the profile theorem then
give \(K_1(k+2)=E_k\).

## The count

At price \(\lambda>0\) and shifted multiplier \(t\), let
\(U_t=U(\lambda,t)\) be the subunit root of
\(2(U-1)-t\log U=\lambda\) when \(t>0\), zero otherwise. Write
\[
 z_t=1-U_t,\quad W_t=\lambda+(2-t)z_t-z_t^2,\quad
 u=U_s,\quad X=H-u,\quad A=H+u-s,\quad
 \lambda=2(H-1)-s\log H
\]
on the first high row of a comparison. Define as before
\[
 D=cX(A+j),\quad Y=f^2/D,\quad
 R_s(t)=2f-s+\alpha(B-t)-Y(W_t+jz_t).
\]
Here \(j\) is common to the column, while \(f,\alpha\) are
row-dependent. We prove \(R_s(t)+R_t(s)>0\) for pairs of high rows
and the following lower bounds on a partner with no high.
\[
 R_s(s_0)\ \ge\ -\eta(B-s)-C-
 \begin{cases}.33s_0&0<s_0<2,\\ .90w&s_0=-w\le0.\end{cases} \tag{2}
\]
Use the independent-draw count from [the signed proof](../uniform-signed/comparison.md),
specifically the tangent bound with denominator
\(\mathbb E_t[W_t+jz_t]\) computed over the **entire** row law.
Strict positivity on high pairs excludes a law with every row high.
Otherwise it gives \(0\ge-s_0+\sum_{i\ne0}p_iR_{s_i}(s_0)\).
Use \(\sum_{i\ne0}p_i(s_i-B)\ge p_0(B-s_0)\) and (2).
The numerical ranges \(C\le .67,\ .13\le\eta\le.17,\ C+\eta B>7.50\)
give (1).

## Coefficient table

The rows of [settings.tsv](settings.tsv) cover all integers. Use
\(\eta=m/1000,\ C=\mathrm{cc}/100,\ \sigma=.90+\eta\).
Put \(B_*=(k-1/k)/\log k,\ L_*=k+1/k-2,\)
\[
 d_*=\frac{B_*\varphi(1/k)}
 {L_*-(B_*-2)(1-1/k)-(1-1/k)^2}.
\]
On a nonnegative high start with \(j=0\) for \(\lambda\ge3\), taking
\[
 f=F(s)=\begin{cases}
 .63s+.47&s<5,\\
 (\mathrm{a5}\,s+\mathrm{b5})/100&5\le s<6,\\
 .75s+.30&6\le s<12,\\
 s&12\le s.
 \end{cases}
\]
For \(0<\lambda<3\) start at \(j=5\), with \(f=G(s)\) equal to
\(.54s+\mathrm{flo}/100\) on \([2,4)\), \(.55s+.40\) elsewhere
below 8, and \(F(s)\) at and above 8. Write \(a=\mathrm{cut}\).
The base coefficient is
\[
 \alpha_0=\begin{cases}
 \eta+.016&a=12,\quad 10\le s<12,\\
 \eta&s<a\quad\text{otherwise},\\
 d_*+(s-B)b_s/10^5&s\ge a,
 \end{cases}
\]
where \(b_s=95,42,24,0\) on the successive intervals cut at
\(14,96,300\). Use \(\alpha=\alpha_0\), except at \(j=0\)
in \(12\le s\le300\), where we take
\[
 \alpha=\max\{\alpha_0,\,[Y(\lambda+1)-2f+s-K(s)]/B\},
 \qquad K(s)=C+\eta(B-s).
\]
At breakpoints either adjacent formula checked on the appropriate
slab is allowed. The base and corrected coefficients lie in
\([\eta,.33]\) by **ranges** and **clipCap** in [sub.cpp](sub.cpp).

If a strictly negative high multiplier occurs, or if the all-low row
has nonpositive multiplier, the [axis and origin arguments](../negative-axis.md)
give \(H\ge e\), \(\lambda\ge e-2\) in every column. For \(Y>\sigma\)
on a nonnegative high use
\[
 f_0=\min(f,.72s+.30),\quad f'=\max(f_0,\sqrt{\sigma D}),\quad
 j'=\max(j,f_0^2/(c\sigma X)-A)
\]
so the new coefficient \(Y'=\sigma\). Use the same \(j'\) on its
negative companion, if any. This adjustment is unnecessary at
\(s\ge240\) or \(H\ge800\) by the bounds in the signed proof and
\(c>.165\). On the adjusted nonnegative high replace
\(1000\alpha\) by
\[
 \begin{cases}
 m&s<8,\\
 \mathrm{r8}&8\le s<12,\\
 \mathrm{r12}+\mathrm{tilt}\,(s-12)&12\le s<14,\\
 \mathrm{r14}+2\,\mathbf 1_{\mathrm{tilt}>0}\min(2,s-14)&14\le s<24,\\
 \mathrm{r24}&s\ge24 .
 \end{cases}
\]
These rates lie in the same interval. On a negative high, use
\(f_-=.47,\ \alpha=\eta\).

## Intercepts and negative multipliers

On a nonnegative high the intercept calculation uses, in place of
\(C\), the smaller number
\[
 C_s=\begin{cases}.13&s<2,\\ .31&2\le s<5,\\
 .60&5\le s<12,\\ C&s\ge12.\end{cases}
\]
As in [the earlier comparison](../uniform-signed/comparison.md),
an intercept at a tiny price means that the **actual** loss at the
partner is bounded using the cost-mate deficit restriction, setting
only the affine coefficient to its value at zero. This proves (2)
on positive all-low partners because \(\alpha\le.33\).
At a partner \(-w\) the price is at least \(e-2\). The extra debit
relative to zero is \((Y-\alpha)w\le.90 w\) by the adjustment.

For a negative high \(s=-w\), keep its own \(H\ge e\), the shift and
the partner \(t\ge0\) fixed. The derivative estimate from the
[axis calculation](../negative-axis.md) gives
\[
 \frac{d}{dw}R_{-w}(t)\ge 1-\frac{.47^2}{2ce^2}>.90 .
\]
At \(w=0\) the first high has \(X=H,\ A=H,\ \lambda=2(H-1)\).
The loss is at most \(.47^2 M(t)/c\), using a common upper bound
\(M(t)\) on \(W_t/H^2\) and \(z_t/H\), since the ratio with shift
is a weighted average. In successive ranges take
\[
 M(t)=\begin{cases}
 (2e-1)/e^2&t<2,\\
 2(e-1)/e^2&2\le t<5,\\
 .25&5\le t<12,\\
 2/(t-2)&t\ge12.
 \end{cases}
\]
The first two use \(z_t\le1\) and respectively \(W_t\le1+\lambda\)
and \(W_t\le\lambda\). The last follows from
\(z_t\le\lambda/(t-2),\ W_t\le\lambda^2/[2(t-2)]\).
For \(t\ge5\), \(z_t/H\le(1-e^{-2H/5})/H<.25\) by monotonicity.
Also \(W_t\le\lambda z_t\) by \(\varphi(1-z)\ge z^2/2\).
Use \(W_t\le.4\lambda\) when \(z_t\le.4\). Otherwise
\(W_t\le\lambda-3.4z_t\), and combining the two lines gives
\[
 \frac{W_t}{H^2}\le\frac{4(H-1)^2}{H^2(2H+1.4)}<.25
\]
by checking the maximum at \((3+\sqrt{14.6})/2\).
Consequently \(.94-.47^2 M(t)/c>C_t\) on each range. This proves
strict mixed pair positivity. The only other pair involving the
negative row is its self-pair. There the bound \(2(.47)^2/(ce)\)
on the loss from the axis proof is less than \(.94+\eta B\).

## Directed finite comparison and infinite ends

We use Sections “Nonnegative finite pairs” and “Arithmetic” of
[the earlier comparison](../uniform-signed/comparison.md), with the
following explicit changes.

1. There is no exceptional central square. **reg** covers *all*
ordinary pairs on \([0,65536]^2\) with strict inequalities.
The helper **peak** retains a harmless auxiliary factor \(f(s)^2\)
from the earlier proof. It is divided out with outward rounding
in **upperRatio** before applying the present \(F\).
The convex partner argument and the one-variable interpolation
remainder apply with the new coefficients because both \(F\)
and \(\alpha_0\) are affine on each slab. The clipping alternative
uses \(K(s)\) and the upper cap .33. **ends** calls **clipCap**
on \([12,300]\).
2. In **lowcheck**, for \(s\le4\) and a positive lower bound \(l\)
on the price, let \(n_0=\max(2,\sup s)\). The low deficit \(y=1-u\)
satisfies
\[
 l\le(n_0-2)y+\frac{n_0y^2}{2(1-y)},\qquad
 y\ge\frac{2l}{n_0-2+l+\sqrt{(n_0-2)^2+4l+l^2}} .
\]
The first follows from the logarithm series and the second from
the smaller root, equivalently by rationalizing it. They apply
also at \(u=0\) by a limit. This tightens the upper bound on
\(u\) in **fill**. For \(z=z_t,\ t\ge0\), use both
\[
 W_t\le\lambda z+(1-\min(t,2)/2)z^2,\qquad
 W_t\le\lambda+(2-t)^2/4
\]
by the low variational expression and by completing a square.
For \(H\le1.1\), put \(x=H-1\). Then \(z\le\sqrt{3\lambda}\le
\min(.8 X,x)\) as in the earlier proof. For \(t\ge2\) improve
\(z/X\) to \(.8/\sqrt3<.462\). Use \(s\le2.1\) in bounding \(G\).
These give the formulas in **mixed**. The mixed and shifted
orientation bounds use a common lower endpoint in the partner
below 6 and the convex \(1/(t-2)\) comparison above 6.
3. **scheck** covers the intercepts and the adjusted rows as in
the earlier proof. The new knots include 16. The adjusted rate
is enclosed on the full first interval. All parameters describing
an adjusted row are enclosed before testing against a partner.
The cost adjustment is based on the actual shift of its column.
4. For the infinite ends take \(t\ge65536\), \(0\le s\le t\).
The same bound \(1/[c(\log H-1.05)]\) on loss divided by
the first multiplier \(v\) gives .71 for \(v\ge t/20\)
and .53 for \(v\ge65536\), since \(c>.165\). Small prices
give these bounds directly from \(W+5z\le9\).
Thus the first orientation satisfies \(R_t(s)\ge.47t-.33s\),
including the intercept at zero. In the reverse direction
\(R_s(t)\ge.29s-.33t-3000\). For \(12\le s\le t/20\)
on the unadjusted branch use \(2s^2/[c(t-2)]<.61s\).
Below 12 or with an adjustment, the estimates of the earlier
comparison suffice with this larger \(c\), since \(f\le12\)
below 12 and \(\sigma\le1.07\). The sum exceeds
\(.10t-3000>0\).

## Replay

The proof is computer-assisted and is outside Lean. Use Python 3,
C++17, pkg-config, MPFR and GMP. The [driver](replay.py) checks the
table coverage, loads the certified witness enclosures and compiles
in a temporary directory. Basic interval arithmetic, transcendental
enclosures and the optional full MPFR mode are as in
[the signed comparison](../uniform-signed/comparison.md). In
particular the fast exponential enclosure uses a degree 14 Taylor
polynomial with a rigorous absolute error allowance.

~~~sh
python3 -B replay.py > replay.log
python3 -B replay.py --mpfr 220 235 266 422
~~~

The first command covers all 203 integers. Optional arguments select
individual cases. The [full log](replay.log) gives the integer lower
endpoint, the accepted box counts for clipping, ordinary pairs,
small-price pairs and adjusted rows, followed by three diagnostic
margins. Strict signs use the enclosing endpoints internally.
