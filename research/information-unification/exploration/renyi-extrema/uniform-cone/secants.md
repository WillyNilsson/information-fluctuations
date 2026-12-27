# The two removed rows at the remaining input counts

Assume the signed quadratic hypotheses of [pressure.md](pressure.md),
\(0<h=2-\sigma\le .1\), and \(n=d-1\) either \(2,\ldots,7\) or
\(74,\ldots,423\). We prove \(V<\max(E_{n-1},B_{n+1})\) in these ranges.
At \(n=423\) the relaxation already suffices. The intervening range
\(8\le n\le73\) uses [smallh.md](smallh.md).

## 1. Removing the smallest ordinary multiplier

Keep the notation of [smallh.md](smallh.md). Its proof that \(x=x_a\le
2/19\), \(q=p_0/p_a<1.15\), and all other ordinary \(y>.4\)
uses no dimension or objective bound. Put \(a_*=h/x\),
\(m=p_0+p_a,\ I=\sum_{i\ne0,a}p_i/x_i,\ L=I/p_a\),
\(e=p_0h-p_a x,\ G=(x-h^2/x)/h^2\).
By the multiplier floor in [pressure.md](pressure.md),
\(.95\le a_*<1\). As in [smallh.md](smallh.md),
\[
 q=a_*+hL,\quad e=p_a h^2(L-G),\quad
 \sigma(1-\rho)L=a_*(1+a_*)-2a_*^2G,\quad 0\le \rho<.08 .
\]
Here \(\rho\) denotes the weighted ratio in that note, unrelated to
the optional correction for larger shifts. Since \(L>1/2\),
\[
  0\le G\le\frac{a_*(1+a_*)-1.9\cdot .92\cdot .5}{2a_*^2}
       \le .563,\qquad
  -.00126 I \le e\le .0103m.
\]
Use monotonicity of the displayed fraction up to \(a_*=1\).
For the upper bound on \(e\),
\(e/m\le h(q-a_*)/(1+q)< .02/1.95\).

For \(74\le n\le76\), we have \(L>.595\). Indeed the Cauchy
step of [smallh.md](smallh.md) with \(E_n<17.72\) gives
\(1/p_a\le 2(1+q)+15.72 L <13.5\) whenever \(L\le.595\).
The .84 Young argument there then proves the assertion. It also
gives \(G<.48\) by using .595 instead of .5 in the last display.
Thus \(e>0\).

For \(n\le7\) we claim \(L>20/31\), which likewise implies \(e>0\).
Suppose \(L\le20/31\) and put \(t=1/p_a\). The unabridged Cauchy
inequality, using \(E_n<4\), is
\[
  (t-1-q)^2\le L(2t+qh).
\]
Since \(.95\le q\le 1+.1L\), it implies \(t^2-5.43t+3.73<0\),
so \(t<4.8\). The high at this index is \(1+r\le t\).
It suffices to prove
\[
 g(1+r)+g(1-z)\le .775 (r-z)^2,\quad
 0\le z\le1,\quad 0\le r\le3.8. \tag{1}
\]
Indeed applying it at \(a_* z\) in place of \(z\) gives
\(.775(2+x)\ge x+1/L\) by the contact argument in
[quadratic.md](quadratic.md), impossible. Its strict inequality (6)
already rules out \(r=a_*z\).

Set \(c=.225\) and minimize
\(F(r,z)=\varphi(1+r)+\varphi(1-z)-rz-c(r-z)^2/2\) in \(z\).
The unique minimum uses
\(1-z=\exp(-w)=u,\ r=(w-cz)/(1-c)\), with \(w\ge0\)
increasing in \(r\). The minimized function starts at zero
with zero derivative. Its second derivative has the sign of
\[
 (1-c)(1-cu)-(c+(1-2c)u)(1-2c+w+cu)
\]
by implicit differentiation. After multiplication by \(\exp(2w)\),
the constant and linear terms vanish. For \(j\ge2\) the coefficient
times \(j!\) is
\[
 2^j(1-2c+2c^2-cj/2)-c-(1-2c)^2-(1-2c)j .
\]
This is positive through \(j=4\), negative from \(j=5\) on.
Dividing by \(w^4\) proves at most one sign change, from positive
to negative. Hence the minimum on the specified interval occurs at
an endpoint. At \(r=3.8\) the optimizer is between .95 and .97
and the tangent lower bound in \(z\) at .9576 is positive there,
as verified by [secants.cpp](secants.cpp). This proves (1).

## 2. A fixed certificate with a choice of shift

Write \(k=n-1,\ b=E_k-2,\ R=1/40,\ B=b+R\), as in
[the ordinary low-price comparison](../uniform-ordinary/low.md).
Assume \(V\ge\max(E_k,B_{n+1})\). Use an actual shift \(r_*\)
from the table, keeping the certificate shift \(R\) fixed.

| \(n\) | \(r_*\) | Lower bound on \(V-E_k\) |
| --- | --- | --- |
| 2 through 7 | .025 | 0 |
| 74 through 76 | .0229 | .0021 |
| 77 through 423 | .0191 | .0059 |

[secants.cpp](secants.cpp) checks these gaps by the explicit \(B_{n+1}\)
formula and [the witness log](../uniform-small/all.log). It also checks
the upper bounds on \(E_n\) used here.

For retained indices put \(\delta=(r_*m-e)/I\),
\(X_i=x_i+r_*+\delta/x_i\). Then \(0\le\delta\le.08\).
Indeed \(r_*m\ge e\) and \(m/I=(1+a_*)/L+h\le 2/L+.1\).
The three upper estimates, in order, are
\(.025(3.1+.1)\), \(.0229(2/.595+.1)\), and
\(.0191(4+.1)+.00126\), by Section 1. Thus
\[
 v=\sum_{\rm retained}p_iX_i=V-2+r_*\ge B,\qquad
 X_i\le X^+(x_i):=x_i+R+.08/x_i .
\]
Use the probability law \(\pi_i=p_iX_i/v\).

For each retained price \(\lambda\), use \(J,D\) from
[smallh.md](smallh.md). Thus \(p_i D=\sum_jp_j J_{s_j}\).
The price floor there gives \(\lambda>.25\), and \(\lambda>6.6\)
if \(x_i\ge4\). Define
\[
 D_y=(J_2-J_{2+y})/y,\qquad
 d=\begin{cases}1/2&J=z,\\1&J=W+z\text{ or }J=W.\end{cases}
\]
The following inequality is the only additional scalar estimate needed,
along with monotonicity \(d\ge D_0\ge D_y\ge0\) for \(y\ge0\)
and the secants \(D_y\) decreasing on \([-.1,\infty)\), using \(D_0=-J'_2\):
\[
 D_{-.1}-D_{.106}\le \tfrac14(d-D_{.4}). \tag{2}
\]
Indeed the total correction added to the retained multipliers is
\(r_*-e\). Hence
\[
\begin{split}
 \sum_j p_j J_{s_j}
 &=J_2-v E_\pi D_y
   +p_0hD_{-h}-p_a x D_x
       +\sum_{\rm retained}p_j(X_j-x_j)D_{x_j}\\
 &\le J_2-B E_\pi D_y+r_*D_{.4}
    +p_0h(D_{-h}-D_x)+ e(D_x-D_{.4})\\
 &\le J_2-B E_\pi D_y+R d .
\end{split}
\]
For the last step use \(p_0h\le .05\) by [the quadratic note](quadratic.md),
\(e\le .0103\), and \(.05/4+.0103<R\).

## 3. Checking (2)

The monotonicity on \(t=2+y\ge2\) and the upper bound \(D_0\le d\)
are in [the ordinary comparison](../uniform-ordinary/low.md).
On \(1.9\le t\le2\), writing \(u=U_t,\ w=-\log u\), use the
same derivatives. In the case \(J=z\), \(.4<w<1.4\)
by the root equation, and \(2(t-2u)-tw>0\) by
\(1.9(2-w)>4e^{-w}\) at both endpoints and concavity.
Hence \(z''\ge0\). For \(J=W+z\) this also works as long as
\(w\le1.4\), and for larger \(w\) the bound
\((t-2u)^2\ge t\) holds by the check at \(t=1.9,w=1.4\).
This gives \(W''+z''\ge0\). The function \(W\) is convex on its own.

The numbers \(d-D_y\) are secants, between \(t=2\) and \(t=2+y\),
of \(J_t+d t\). After removing constants in \(t\), the three functions
to test are \(t/2-u,\ u(t-u-1),\ u(t-u)\).
[secants.cpp](secants.cpp) encloses these at \(t=1.9,2,2.106,2.4\)
through price 90 by directed intervals. It uses both adjacent
formulas at each change of \(J\). Low roots are enclosed by opposite
residual signs and monotonicity in price. For \(\lambda\ge90\)
use
\[
 (t-1)e^{-(\lambda+2)/t}\le u(t-u)\le t e^{-\lambda/t}.
\]
It suffices that
\[
 \frac{4\cdot .4}{.106}(2.106)e^{-\lambda/2.106}
       +2e^{-\lambda/2} < 1.4 e^{-(\lambda+2)/2.4}.
\]
Indeed \(d-D_{-.1}\ge0\) for \(W\), and this inequality gives
\(4(d-D_{.106})<d-D_{.4}\). It is checked at 90 and persists
by the exponents.

## 4. Counting and the signed weak rows

Apply the counting proof and the fixed pair certificate in
[the ordinary low-price comparison](../uniform-ordinary/low.md)
using the actual \(X_i\) and the certificate's \(B,X^+\).
All inputs for the count hold. In particular
\(E_\pi[B/X^+(x_i)]\le1\), and the pressure upper bounds just proved
are exactly those in that certificate. The regular-regular and ray
inequalities therefore apply unchanged.

One domain needs attention. In the weak-row pruning step the quotient
upper bound is \(W_{1.9}/z_{1.9}\) instead of \(W_2/z_2\), because the
minimum multiplier can be 1.9. The weak price ceiling 256 still applies
since \(V\le E_n<70\). [rerun.py](rerun.py) derives the corresponding
checker from [low.cpp](../uniform-ordinary/low.cpp), changing the two
lines that compute this cap and selecting only weak and mixed tests in
the required dimensions. It keeps both sides of the endpoint splits.
The [short log](short.log) records all these checks.
Their strict pair upper bound contradicts the counting lower bound.

These arithmetic checks are outside Lean. Reproduce the additional
comparisons from here with `sh cone.sh --short-only`.
The ordinary regular and ray comparisons use the existing
[ordinary replay](../uniform-ordinary/low.sh).

