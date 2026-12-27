# Full contact systems above price 1/20

Let \(3\le d\le424\). Use (1) of [the low-price argument](low.md)
with \(d\) positive masses \(p_i\) and \(s_i\ge2\). Suppose every
index owns a contact at a price \(\lambda_i\ge1/20\).

**Theorem.** For \(d\le72\) we have \(V<E_{d-2}\).
For \(73\le d\le424\) we have \(V\le B_d\), with equality only at
the uniform law, multipliers \(B_d\), and contact entries
\(d-1,1/(d-1),\ldots,1/(d-1)\) with the high on the owner.

In particular, given one positive-price contact per index, without
the price restriction,
\(V\le\max(E_{d-2},B_d)\) by the [low-price case](low.md).
The two numbers switch order at 74 by [the witness comparison](../uniform/compare.py).
The choice to start a sharp test at 73 gives more information at
that dimension than is needed.

## A two-variable supporting inequality

Take \(K\) equal to the certified lower endpoint for \(E_{d-2}\)
for \(d\le72\), and \(B_d\) otherwise. Let \(L=K\) in the former
case and \(d-3+1/(d-1)\) in the latter. Normalize by
\(S=s/K,\ T=t/K,\ v=\lambda/L\). Use the roots \(H_s,U_s\)
and \(W_t,\Delta_s\) of [low.md](low.md) at the common price
\(\lambda\), writing
\[
  D=D(S,v)=\Delta_s/d,\qquad
  h(S,v,T)=W_t/D .
\]
At a contact of row \(i\), with \(S=s_i/K\) and \(v=\lambda_i/L\),
\[
             \mathbb E_T h(S,v,T)=d p_i,                     \tag{1}
\]
where \(T\) has law \(s_j/K\) with probabilities \(p_j\). This
follows by subtracting the low values from the contact equality.

For functions \(P,\beta\) specified below, at each admissible pair
\(S,v\) we certify numbers \(f,a\) depending on the pair, with
\(f\ge0,\ -.95-\beta(S)\le a\le\theta\), such that for every
\(T\ge2/K\)
\[
 2f -S-P(S)+P(T)+(1-S)\beta(T)+(1-T)a
                  - f^2 h(S,v,T)\ \ge0.                     \tag{2}
\]
The inequality is strict except possibly when \(d\ge73\)
and \(S=v=T=1\).

Average (2) first over \(T\). By (1),
\(2f-f^2 d p_i\le1/(d p_i)\). Now average over \(i\) with
weights \(p_i\). Writing \(\bar S=V/K\), we have
\[
   0\le (1-\bar S)(1+\mathbb E[a+\beta(S)]),
\]
and the second factor is at least .05. This proves \(V\le K\),
strictly for \(d\le72\). Equality forces \(S=v=1\) for every
owner. At these parameters the roots are \(d-1\) and \(1/(d-1)\).
Column balance gives \(p_i=1/d\). This argument does not require
the prices to be ordered.

## Certificate data

[knots.txt](knots.txt) contains consecutive blocks. Each header
specifies \(d,\theta\) and a count. Each triple gives an abscissa
and the values of \(P,\beta\). The coefficients are the actual
parsed binary64 numbers. The first abscissa is replaced by \(2/K\).
Between knots the functions are affine, except that, for \(d\ge73\),
on the closed interval between the binary64 endpoints .95 and
1.05 one uses
\[
                  P(T)=\xi(T-1)^2,\quad \beta(T)=0,
                 \qquad \xi=65/1000 .
\]
This rule takes precedence at both ends, including for interpolation
on the neighboring intervals. Beyond the last abscissa \(M\), use
slope \(\theta\) for \(P\) and constant \(\beta\).
The coefficients are proposals. Their construction is immaterial
to the proof.

### Tails and price range

In the second variable \(T\) it suffices to check up to \(M\),
since \(W_t\) decreases and \(a\le\theta\).

In the first variable \(S\ge M\), take \(a=0\). Here \(s\ge KM>100\),
so \(H_s>s\) by evaluating the high equation at \(s\).
Starting at \(z=\log(KM)\), apply
\(z\gets\log(KM z/2)\) twelve times to get \(\ell\le\log H_s\).
Indeed \(H_s>s\log H_s/2\). The test checks \(\ell>6.05\).
Set \(\rho=K(\ell-1.05)/d,\ f=\rho S\). Since \(W_t\le\lambda\),
\(\Delta_s\ge H_s(H_s-s)\), and \(y=H_s/s>1\), we have
\[
  \rho S\,h(S,v,T)
    \le (\ell-1.05)(2y-\ell)/(y(y-1))\le1.
\]
For the last inequality the quadratic in \(y\) has leading
coefficient one and discriminant \(1.21-.2\ell<0\).
The table checks \(\beta(M)>-.95\) and
\[
 \rho>1+\max(0,\sup\beta)-\min(0,\inf P)/M
                          +\max\{\theta,P(M)/M\}.
\]
Thus (2) holds strictly.

For \(S\le M\) the contact has
\(\lambda+1-70\le\mathbb E W_t=p_i\Delta_s\le H_s\),
by evaluating the low objective at zero, using \(V\le70\),
\(\Delta_s\le H_s^2\) and \(p_i H_s\le1\).
Thus \(H_s-s\log H_s\le71\). Since \(KM<18000\), this gives
\(H_s<500000,\ \lambda<10^6\) by monotonicity on the upper ray.
One can also discard boxes violating
\[
 r-(s-2)-\lambda/r\le W_2/z_2,\qquad r=H_s-1.
\]
This is the high-to-low quotient comparison of [low.md](low.md).
The lower bound uses the lower \(r\), upper \(s,\lambda\).
The right side increases in price since \(z_2=W_2'\) is positive
and concave with \(z_2(0)=0\), so use the upper price there.

### Rectangles away from the contact of equality

In \(T\), the function \(W_t\) is convex, with derivative in \(t\)
equal to \(-\varphi(U_t)\). Thus knots suffice where \(P,\beta\)
are affine. In the quadratic region use a piecewise linear
minorant. Include the two endpoints and the points \(1\pm w\)
for \(w=2^{-5}(5/8)^j>10^{-7},\ j=0,1,\dots\), with the
abscissae computed in binary64. At each point subtract
\(\xi b^2/4\) from \(P\), where \(b\) is the larger adjacent
length within this region. This pays for the maximum chord error
on each intervening interval. Using the decreased values also on
the outside of the two ends is safe.

At fixed \(T\), \(W_t\) is convex in \(\lambda\), since its derivative
is \(1-U_t\). On a rectangle in \(S,v\) replace \(D\) by its tangent
plane \(D_0\) at the center. This is a lower bound. Indeed in variables
\(s,\lambda\) the derivatives of \(\Delta_s\) are
\(\varphi(H_s)-\varphi(U_s), H_s-U_s\), respectively.
Its Hessian is
\[
 A\binom{\log H_s}1(\log H_s,1)+B\binom{\log U_s}1(\log U_s,1),
 \qquad A=\frac1{2-s/H_s},\quad B=\frac{U_s}{s-2U_s}.
\]
Test \(D_0>0\) and (2) using \(D_0\) at all four corners, with
one \(f\) at each \(S\) endpoint common to its two prices.
The two values of \(a\) there may differ. Interpolate first in
price, weighting \(a\) by the linearly interpolated endpoint
contributions to \(D_0\). Multiplying (2) by \(D_0\) proves
validity by convexity of \(W_t\). Now interpolate \(f,a\) linearly
in \(S\). The left side is concave, since \(f^2/D_0\) is convex
in \((f,D_0)\), \(W_t\ge0\), and \(-P(S)\) is concave on the
given interval. The admissibility bounds on \(a\) persist
as \(\beta\) is affine on it.

The code first proposes a common \(f\) by ordinary real-valued
search in binary64. The acceptance loop in `corner`
checks with enclosures. Given \(f\), each partner gives a lower
or upper bound on \(a\), or a direct strict inequality. The
intersection must have positive width, so an interior choice gives
strict inequalities, including where a coefficient vanishes.
Unresolved rectangles are split into two at an interior point.
A depth or test limit aborts the proof.

### The central square for \(d\ge73\)

When \(|S-1|,|v-1|\le2^{-10}\), take
\[
   f=S,\qquad a=S^2 K\varphi(U_K)/D.
\]
Write \(W_K=W_K(Lv)\). For \(T=1\) multiply (2) by \(D\)
to get
\[
                  F=D(S-P(S))-S^2 W_K .
\]
At \(S=v=1\), \(D=D_S=W_K,\ D_v=(W_K)_v\) by substitution of
the two roots. Thus \(F\) and its gradient vanish there. The
interval test `center` proves positive definiteness of its Hessian on
the whole square using the Hessian above and
\((W_K)_{vv}=L^2 U_K/(K-2U_K)\). It also checks \(0<a<\theta\).

It remains to show
\[
 D[P(T)+(1-S)\beta(T)]
    \ \ge\ S^2[W_{KT}-W_K-K\varphi(U_K)(1-T)].               \tag{3}
\]
On the quadratic region in \(T\), the second derivative of
\(W_{KT}\) in \(T\) is
\(K^2 U_{KT}\log^2(U_{KT})/(KT-2U_{KT})\).
The test bounds half this quantity times \(S^2\) strictly below
\(\xi D\), so Taylor's theorem proves (3), strictly away from one.
On the outer knots bound the bracket by its value at \(v=1\)
plus the mean-value enclosure using its price derivative
\[
  U_K-U_{KT}-K(-\log U_K)U_K(1-T)/(K-2U_K).
\]
Each test is strict. Convexity between knots and the tail argument
complete the proof of (2).

## Replay

[ordinary.cpp](ordinary.cpp) uses [directed intervals](../uniform-small/interval.hpp)
with the arithmetic assumptions of Section 8 of the
[relaxed comparison](../uniform-small/relaxation.md). Newton
estimates for the two scalar roots are accepted only after
interval residuals of the correct signs. A very small low root
can instead use \(0\le U_s\le e^{-\lambda/s}\). Monotonicity
gives enclosures for boxes. Both roots increase with multiplier,
the high increases with price and the low decreases with price.
The first abscissa, the central data and the targets include
their interval errors. From this folder, run

~~~sh
sh ordinary.sh
sh ordinary.sh --mpfr 3 47 72 73 74 75 90 91 225 424
~~~

The first run tests the entire range. The second uses MPFR for
elementary arithmetic too on the indicated sample. Results are in
[ordinary.log](ordinary.log) and [corners.log](corners.log).
The slope file for the lower endpoints is regenerated by the
relaxed group of the main proof. No numerical optimization package
is used in verification. This proof is computer-assisted, outside Lean.

