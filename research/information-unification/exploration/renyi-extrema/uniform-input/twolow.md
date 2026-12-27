# Two positive-price contacts near the origin

Use the hypotheses and notation of [the exceptional-row note](exceptional.md).
Assume \(0<h=2-\sigma\le .75\). Suppose there is a positive-price
contact on row 0 at price \(\mu\), and another on an ordinary row
\(a\) at price \(\lambda>0\). Put
\[
 s=s_a=2+x,\quad q=p_0/p_a,\quad
 L=\sum_{j\ne0,a}\frac{p_j}{p_a x_j},\qquad e=x-qh.
\]

**Theorem.** We have \(\mu\le\lambda\). If \(\lambda\le .05\), then
\[
 \boxed{ L>.632,\qquad e+.025(1+q)<.08 L.}
\]
There is no need to assume \(a\) has minimum multiplier or that the
input masses are optimal.

## Price order

For a multiplier \(y>0\) and price \(t>0\), use the two roots
\(H_y=1+r_y>1>U_y=1-z_y\) of \(2(u-1)-y\log u=t\). At zero take
limits from the right. Put
\[
 W_y=t+(2-y)z_y-z_y^2,\quad G_y=r_y(r_y+2-y)-t,\quad
 A_y=H_y+U_y-y,\quad\Delta_y=W_y+G_y=(H_y-U_y)A_y.
\]
These are the priced low value and the negative priced high value,
with \(\partial_t(W_y,G_y)=(z_y,r_y)\) and
\(\partial_y(W_y,G_y)=(-\varphi(U_y),\varphi(H_y))\).

As in Section 5 of [the exceptional-row note](exceptional.md),
\(P=\sum_i p_i W_{s_i}\le p_j\Delta_{s_j}\) for every \(j\) by using
the other lows and balancing with row \(j\) on the high side. Equality
holds at an owner price. Row 0 has equality at price zero as well,
since \(G_\sigma(0)=0\) and all ordinary low values then vanish.
Consequently
\[
 \delta(\lambda)\le q\le\min(\delta(\mu),\delta(0)),\qquad
 \delta(t)=\Delta_s(t)/\Delta_\sigma(t).
\]
Its derivative has the sign of \(A_\sigma-A_s\), since
\(\partial_t\log\Delta_y=1/A_y\). At any equality \(A_\sigma=A_s\),
the derivative of \(A_s\) is strictly larger. Indeed set
\[
 \theta=\tfrac12\log(H_y/U_y),\quad a=\theta\coth\theta-1,\quad
 b=\log(\sinh\theta/\theta),\quad
 M=t+2\varphi(y/2)=y(a+b),\qquad A_y=ya .
\]
Then \(\partial_t A_y=a'/(a'+b')\) is strictly decreasing in
\(\theta\) by Section 3 of the same note, and the larger multiplier
has smaller \(\theta\) at equality. Thus \(\delta\) is monotone or
turns once from increasing to decreasing. Since
\(\delta(\lambda)\le\delta(0)\), it is strictly decreasing from
\(\lambda\) onwards, proving the order.

Throughout the rest assume \(\lambda\le\Lambda=.05\). Define the
matched multiplier \(s_*=2+x_*>2\) by
\(\varphi(s_*/2)=\varphi(\sigma/2)\). We will use
\[
 h+h^2/6\le x_*\le h+.20h^2.                                 \tag{1}
\]
The lower bound is in Section 1 of [the pressure note](../uniform-cone/pressure.md).
For the upper bound put \(t=h/2,\ w=t+(2/5)t^2\) and check
\(\varphi(1+w)-\varphi(1-t)\ge0\), replacing each logarithm by its
degree-12 series in \(w,t\) respectively, a lower and an upper bound.
This is the second polynomial verification below.

## Case \(x\le x_*\)

The Hessian at one and the zero-price comparison give
\[
 h(1/x+L)\le q\le G_{s_*}(0)/W_\sigma(0)<\sqrt{s_*/\sigma}\le1+.7h.
\]
The strict inequality is (8) of [the exceptional-row note](exceptional.md),
and the last follows by squaring and using (1).

We use \(g(u)=(u-1)^2-2\varphi(u)\) and the strengthened scalar test
\[
 g(1+r)+b^3g(1-z)<\gamma\max(1,b)(r-bz)^2,\quad
 0<r\le1.4,\quad0\le z\le1,\quad b>0,\quad\gamma=.79.             \tag{2}
\]
For \(b=1\) minimize the difference between right and left over
\(z\), with unique minimizer satisfying
\(r=z+(v-z)/\gamma,\ v=-\log(1-z)\). Thus \(z<.8\) in this range.
Half the derivative of the minimized difference in \(r\) is
\(\log(1+r)-z-c(v-z)\) with \(c=1/\gamma-1\).
Its derivative in \(v\), multiplied by \(1+r\), is
\[
 \beta z^2-(1+c)(1-\beta z)(v-z),\qquad\beta=1-c .
\]
This is positive. Indeed \((1-\beta z)(v-z)/z^2\) is convex on
\([0,.8]\) by its power series, since \(1/n-\beta/(n-1)>0\) for
\(n\ge4\). Both endpoints are at most \(.53<\beta/(1+c)=.58\),
using \(\log 5<1.61\). The functions being integrated vanish at
the origin. This proves (2) for \(b=1\), and the scaling argument
of [the quadratic note](../uniform-cone/quadratic.md) applies unchanged,
testing \(r,bz\) for \(b\le1\) and \(r/b,z\) for \(b>1\).

Take \(b=q/(1+xL)\), so \(bx\ge h\). At the ordinary high contact,
write \(r=r_s(\lambda),z=z_\sigma(\lambda)\). By Cauchy and balance
the other lows contribute at most \(-(r-qz)^2/(2L)\) in units
of \(p_a\). Completing the square gives
\[
 0\le s g(1+r)+q\sigma g(1-z)-(x+1/L)(r-bz)^2-q(bx-h)z^2.
\]
The other contact, with \(R=r_\sigma(\mu),Z=z_s(\mu)\), gives
\[
 0\le s g(1-Z)+q\sigma g(1+R)-(x+1/L)(Z-bR)^2-q(bx-h)R^2.
\]
Both high displacements are below 1.4 by testing at \(y=3,t=.05\).
Suppose \(L\le1/(2\gamma)\). If \(q\sigma\ge sb^3\), then
\(b^2\le\sigma(1+xL)/s<1\) using \(x\le1.15h\), so the first
contact and (2) force \(x+1/L<\gamma s\), impossible.
Otherwise use (2) with \(1/b\) on the second contact. For \(b\le1\)
this forces \(x+1/L<\gamma q\sigma/b^3<\gamma s\).
For \(b>1\) it forces
\(x+1/L<\gamma q\sigma/b^2=\gamma\sigma(1+xL)/b\), also impossible.
Therefore \(L>1/(2\gamma)\). Finally
\[
 e+.025(1+q)\le x-h^2/x-h^2L+.05+.0175h
 \le(.4-L)h^2+.05+.0175h<.05034<.08L
\]
by (1) and the quadratic maximum in \(h\).

## Case \(x\ge x_*\)

At fixed \(M\), \(A_y=M a/(a+b)\) is strictly increasing in \(y\),
since \(\theta\) decreases and \(a/b\) decreases with \(\theta\)
by the derivative ratio above. Also \(A_y\) increases with \(M\) at
fixed \(y\), so \(A_s>A_\sigma\). Hence \(\delta\) is decreasing.
For \(Q=1+.48h+.10h^2\) we claim
\[
 q\ge\delta(\Lambda)>
 Q+\frac{\Delta_s(\Lambda)-\Delta_{s_*}(\Lambda)}
          {\Delta_\sigma(\Lambda)}.                            \tag{3}
\]
Indeed at fixed \(M=\Lambda+2\varphi(\sigma/2)\),
\(\Delta_y=y^2\theta a\) gives
\[
 \left.\frac{d\log\Delta_y}{d\log y}\right|_M=1-b/a
\]
since \(b'=a/\theta\). For \(y\) from \(\sigma\) to \(s_*\) we have
\(M/y<.171\), so \(\theta<1\) and \(b/a<.52\), using
\(a(1)>.313,\ b(1)<.162\). Integrating gives
\(\Delta_{s_*}(\Lambda)/\Delta_\sigma(\Lambda)>(s_*/\sigma)^{.48}
\ge\exp(.48h)>Q\), as desired.

At the exceptional contact,
\[
 L\ge 2[qG_\sigma(\mu)-W_s(\mu)]/\mu^2                           \tag{4}
\]
by bounding every other \(W_{2+y}\le\mu^2/(2y)\), since
\(\varphi(1-z)\ge z^2/2\). We first prove
\[
 2[Q G_\sigma(t)-W_{s_*}(t)]/t^2\ge .635,\quad 0<t\le\Lambda.    \tag{5}
\]
It suffices by integration to show \(Q r_\sigma(t)-z_{s_*}(t)\ge .635t\).
Put \(z=z_{s_*}(t)\le\sqrt t\le .224\) and
\[
 m=(2+h+h^2/6)\sum_{j=1}^6 z^j/j-2z\le t .
\]
The function \(Q r_\sigma(t)-.635t\) increases, since
\(H_\sigma\le H_2(.05)<1.25\) and \(Q/(2-\sigma/H_\sigma)>.635\).
It thus suffices to show \(r_\sigma(m)\ge R/Q\) where
\(R=z+.635m\). With \(B=2Q+R\), use
\(\log(1+R/Q)\ge2(R/B+(R/B)^3/3)\). The desired inequality follows
from the following first polynomial check,
\[
 (mQ-2R)B^3+2(2-h)Q(RB^2+R^3/3)\ge0 .
\]

Both \(G_\sigma(t)/t^2\) and \([W_{s_*}(t)-W_s(t)]/t^2\) decrease
weakly in \(t\). For the first use concavity of \(r_\sigma\) starting
at zero. For the second integrate \(\varphi(U_y(t))/t^2\) in \(y\)
from \(s_*\) to \(s\). Each integrand decreases, since with
\(U=U_y,\ v=-\log U,\ z=1-U\),
\[
 2\varphi(U)(y-2U)-t vU
 =y[2\varphi(U)-Uv^2]+2U[zv-2\varphi(U)]\ge0
\]
by the exponential series and the logarithmic mean inequality.
Now (3) and \(\partial_y\Delta_y>0\) for \(y\ge2\) imply \(q>Q\).
Thus (4) and (5) give \(L\ge.635\) and
\[
 \begin{split}
 .08L-e-.025(1+q)\ \ge{}&
 .08(.635)-x-.025+(h-.025)Q\\
 &+(h-.025+64G_\sigma(\Lambda))(q-Q)
 +64[W_{s_*}(\Lambda)-W_s(\Lambda)] .
 \end{split}
\]
At fixed price \(\Lambda\) the last two numerical checks below prove
\[
 (h-.025+64 G_\sigma)/\Delta_\sigma>7.5,\qquad
 7.5\varphi(H_y)+56.5\varphi(U_y)>1\quad(y\ge2).
\]
The second check goes to \(y=3\), where the high term alone
already suffices and increases thereafter. By (3) and integration
in \(y\), the second line of the preceding estimate exceeds
\[
 7.5(\Delta_s-\Delta_{s_*})+64(W_{s_*}-W_s)\ge x-x_* .
\]
The remaining bound \(.08(.635)-x_*-.025+(h-.025)Q>0\) follows
from (1) by substitution. This finishes the proof.

## Short rational checks

Run `python3 -B twolow.py` in this directory with assertions enabled.
The [script](twolow.py) tests both polynomials by substituting the
box coordinates \(H u/(1+u),Z v/(1+v)\) using their respective
upper endpoints \(H,Z\), clearing the denominators and checking
all coefficients nonnegative. For the price bounds it divides
\(0\le h\le .75\) into 48 equal intervals, checking
\(h-.025+56.5G_\sigma-7.5W_\sigma>0\) at lower bounds for \(h\) and
\(\sigma\), by their separate monotonicities. On 128 equal intervals
of \(2\le y\le3\), it takes the high root at the left endpoint and
the low root at the right, both increasing in \(y\). Floating estimates
only propose brackets verified with rational logarithms from
[low-check.py](low-check.py). The returned lower high and upper low
bound \(\varphi\) from below. For \(G_\sigma,W_\sigma\) the same
brackets give a lower value of \(G_\sigma\) and an upper value of
\(W_\sigma\), using \(2z>2-\sigma\) even at the lower bound on \(z\).
