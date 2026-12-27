# A common reciprocal-mass bound

Use the full ordinary basis of the [extra-column argument](../uniform-double/double.md)
at a maximizer, with \(1.25\le\sigma=2-h<2\), and its notation
\(s_i=2+x_i,\ a\in\arg\min_{i>0}x_i,\ x=x_a,\ q=p_0/p_a\).

**Lemma.** For \(x\le1\) one has
\[
           L=\sum_{j\ne0,a}\frac{p_j}{p_a x_j}>\frac12.
\]
There is no bound on the positive contact prices. In the case
where row 0 has a high, the [two-contact argument](smallprice.md)
already gives the assertion for \(0<\sigma<2\), without \(x\le1\).
We strengthen the no-high case. This also improves the \(2/5\)
input in the small-price theorem, which itself needs only \(2/5\).

## Reductions with \(L\le1/2\)

Suppose row 0 has no high and \(L\le1/2\). Use Sections 1 and 2 of
[the extra-column argument](../uniform-double/double.md), which apply
through \(L=1/2\). In particular \(h<x\), \(q>t=1+x/2\), and two
positive-price contacts on \(a\) are impossible. The proof of (9)
there still gives
\[
 x_j\ge (2x^3)^{1/4}>19x/16\qquad(j\ne0,a).                \tag{1}
\]
Indeed \(p_j/p_a\ge x^3/x_j^3\) and \(L\ge p_j/(p_a x_j)\).
Thus \(a\) is unique. By the owner count and
[the nonpositive-price test](../uniform-input/nonpositive.md)
there are three cases left.

We first sharpen the estimate on \(q\) to
\[
                      q>Q:=t+x^2/13.                         \tag{2}
\]
Use (8) of the extra-column argument and its zero-price quantities
\(Z,r_0\). Set \(\ell=\log(1+r_0)=r_0/t\). Then
\[
 q>r_0/Z,\quad
 B(Z)=2-Z-\frac{2Z}{-\log(1-Z)}<
 A(\ell)=2+(e^\ell-1)-\frac{2(e^\ell-1)}\ell.
\]
Here \(B\) increases. We have \(\ell<.77\) since
\(e^{.77}-1>1.5(.77)\). Put
\[
 U=1+\ell/2,\qquad V=U+\ell^2(1+.42\ell)^2/13.
\]
Two exact polynomial tests below give
\[
 x\le\ell(1+.42\ell),\qquad B(\ell U/V)>A(\ell).
\]
Since \(x\ge\ell\) by the exponential series, \(t\ge U\).
It follows that \(Z<\ell U/V\) and \(q>t V/U\ge Q\).

For the tests take the power series for \(x=2(e^\ell-1)/\ell-2\)
and \(A(\ell)\) through degree nine, adding \(10^{-6}\ell^{10}\)
to each as an upper tail bound. Indeed their respective coefficients
are \(2/(n+1)!\) for \(n\ge1\) and \((n-1)/(n+1)!\) for \(n\ge2\).
Use the series for \(B(z)\) through degree ten as a lower bound,
by the positive coefficients in that series. They equal \(-2b_n\)
for \(n\ge2\), where \(b_0=1,\ b_n=-\sum_{j<n}b_j/(n-j+1)\)
from the reciprocal series for \(z/[-\log(1-z)]\).
Their positivity follows by integrating the binomial series
for \((1-z)^u\) over \(0<u<1\). After multiplying the second
test by \(V^{10}\) and dividing the differences by
\(\ell^2,\ell^4\) respectively, [half.py](half.py) confirms positive
Bernstein coefficients on \([0,.77]\).

## A nonpositive strong high

The high must be on \(a\) with \(h>h_*\) in the matched notation
of the extra-column argument. Thus \(x<.8625\), since
\(\varphi(1+.8625/2)>\varphi(.625)\). In (5) there we have the
stronger bound
\[
              \beta_H-\rho\beta_{0,*}>
                         (1+\sqrt{t})/3
            \qquad(-2\varphi(t)<\lambda\le0).
\]
Indeed the proof of (5) bounds this below by
\((1+\rho y^{1/3})/3\), where
\(y=U_*(0)/u_*,\ \rho=\sqrt{t/u_*}\).
Now \(U_*(0)>u_*^{5/2}\) since \(u_*>\sigma/2\ge.625\)
and \(1-v^{5/2}+(5/2)v\log v<0\) on \([.625,1)\).
The last expression increases to zero by
\(1+\log v-v^{3/2}>0\), using concavity and its endpoint values.

Write the nonpositive price as \(-c\). On each other ordinary
entry \(1+y_j\), \(0\le y_j<x_j/2\), we have
\[
 x_j y_j\le K c,\qquad
 K=\begin{cases}4/3& x\le.6,\\ 7/5 & .6<x<.8625.\end{cases}
\]
For \(c=0\) this is immediate. Otherwise test \(Y=K c/x_j<x_j/2\)
in the increasing weak equation. By the logarithmic mean inequality
\[
 (2+x_j)\log(1+Y)-2Y\ge\frac{Y(x_j-Y)}{1+Y/2}>c
\]
provided \(c(K/x_j^2+1/(2x_j))<1-1/K\).
For \(x\le.6\), use \(c\le x^2/4,\ x_j>1.35x\) by (1).
For \(.6<x<.8625\), use \(x_j>1.23x\) and
\[
 c\le2\varphi(t)\le x^2(1/4-x/24+x^2/96).
\]
The alternating series gives the last bound. The exact test
**strong high** checks that the product of the bracket with
\(1.4/1.23^2+x/(2\cdot1.23)\) is less than \(2/7\).

Now \((1+\sqrt{t})/3>K/2\). The integration in Section 3 of
the extra-column argument yields
\(r_0-qz_0\ge(K/2-KL)c\ge0\), contradicting that argument's
Section 2 in the case \(h\ge h_*\).

## A nonpositive column with every ordinary entry weak

Use the notation of the corresponding case of Section 3, with
entries \(1+r,1-z,1+y_j\), \(b=r/x\in(0,1/2]\) and
price \(-c<0\). Replace the auxiliary parameters by
\[
 D=1-b/10-6b^2/5,\quad B=1+x D/2,\quad T=1+r/2,
 \quad E=1+(2+x)b\sum_{n=2}^9(-1)^{n+1}r^{n-2}/n.
\]
The alternating series gives \(c\le xrE\). As in that argument
\(Y=xrD/x_j<x_j/2\), and (1) gives
\[
 \frac{Y(x_j-Y)}{1+Y/2}
 \ge xr\,\frac{D(1-256 bD/361)}{1+8rD/19}>c.
\]
Thus \(x_j y_j\le xrD\), so \(qz\le r(1+xLD)\le rB\).
Use \(z<z_*=rB/Q\le r\) by (2). The same stationary comparison
and logarithm bound as in the extra-column argument therefore give
\[
 2t\le B\left(\frac{2B}Q-\frac{x-r}T\right)\frac BQ
 \left(1+\frac{z_*}2+\frac{z_*^2}{3(1-z_*)}\right)T^2 .
\]
The strict trial inequality and the reverse of the last comparison
are certified by checking that the following polynomials have
positive Bernstein coefficients on \(0\le x\le1,\ 0\le b\le1/2\).
\[
 \frac{D(1-256bD/361)-(1+8rD/19)E}b,\qquad
 \frac{12tQ^3(Q-rB)-B^2[2BT-Q(x-r)]T[6Q^2-3QrB-r^2B^2]}x.
\]
The exact checks in [half.py](half.py) give minima
\(1/32490,\ 3/10\) in degrees \((9,10),(9,14)\) respectively.

## A repeated positive-price owner other than \(a\)

Use the proof of Section 4 with the following changes. For the
repeated owner's offset \(X\) take \(\mu=\max(1,2/X)\).
The lower bounds \(\eta=p_a/p_i\ge\mu\) and
\(\beta=p_0/p_i>(1+h/2)\mu\) follow from \(L\le1/2\),
the ordinary mass order, \(x>h\) and (2).
For (10) of that proof, use (1) and
\(\varphi(1+19h/32)>\varphi(1-h/2)\) for \(0<h\le.75\).
After division by \(h^2\) it suffices to check at .75 by
Taylor's integral formula. This follows from
\(19(.75)/16>.8625\) and the earlier matched cost check.
Now \(H>\max(1+X,2/X)\ge2\). At an upward or tangent zero
in the proof of (12), \(\sigma\ge1.25\) gives \(w<3.125\)
by \(e\,g(3.125)<1.25\), and \(e^{\Phi(3.125)}<2\).
Thus the lower-price sign assertion still holds.

The remaining comparison (13) is checked by generating a variant
of [other.cpp](../uniform-double/other.cpp) with \(2/X\) replacing
\(2.5/X\), \(X\ge2/H\), \(1\le r\le54\), and the two strips
\([1.25,1.5],[1.5,2]\) in \(\sigma\). Bounds (11) and (14)
are unchanged with the new \(\mu\), and the proof on \(H\ge55\)
uses only the weaker \(\sigma\ge9/8\). The check of (13) therefore
excludes this last case by the same curvature argument.

## Reproduction

Run `sh half.sh` from this folder. This uses the exact Bernstein
routine in [weak.py](../uniform-double/weak.py) and the C++17
interval test with all elementary operations directed via MPFR.
The [log](half.log) records the two original polynomial checks,
the five additional checks, the scalar endpoints and the two
compact strips. They took 1,403 and 893 nodes respectively.
These comparisons are outside Lean.

