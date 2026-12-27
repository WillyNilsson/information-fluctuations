# A cubic obstruction from a weak column

Use the [exceptional-row convention](../uniform-input/exceptional.md).
There is a positive exceptional multiplier \(\sigma=2-h<2\), with exceptional
mass \(p_0\). Every other multiplier \(s_i=2+x_i\) is above two.
Write \(\varphi(r)=r\log r-r+1\), \(u=\sigma/2\), and choose \(t>1\)
so that \(\varphi(t)=\varphi(u)\). This note needs only the conditions
at one and the indicated column, with fixed masses.

**Lemma.** Suppose all \(s_i\ge2t\). If a nonconstant contact has
nonpositive price, and all its ordinary entries are at most \(s_i/2\),
then
\[
 h\sum_{i>0}\frac{p_i}{x_i}\ \le\ p_0
 \ <\ \frac{h^3}{\sigma}\sum_{i>0}\frac{p_i s_i}{x_i^3}.          \tag{1}
\]
In particular \(\min_{i>0} s_i<4/\sigma\). A strict inequality in the
second direction is significant here.

The left inequality is the Hessian test at one. Use the ordinary
displacements \(1/x_i\), balanced on row zero. The corollary follows by
comparing the sums, since \(s h^2/(\sigma(s-2)^2)\) decreases from
infinity to zero for \(s>2\) and equals one at \(s=4/\sigma\).

## A derivative comparison

For \(c\in[0,c_*]\) with \(c_*=2\varphi(u)\), let \(H_i=1+y_i(c)\)
be the ordinary weak root and \(U=1-z(c)\) the **larger** exceptional
root, determined by
\[
 \begin{split}
 c &= 2t_i\log H_i-2(H_i-1),\qquad 1\le H_i\le t_i=s_i/2,\\
 c &= 2u\log U+2(1-U),\qquad u\le U\le1 .
 \end{split}
\]
These solutions are continuous from zero to the endpoints. Write
\(D(v)=v-1-\log v\). We claim
\[
      \frac{t_i+2H_i}{(t_i-H_i)^2}
       <\frac{u+2U}{(U-u)^2}\qquad(0\le c<c_*).                  \tag{2}
\]
For fixed \(c\), increasing \(t_i\) decreases \(H_i\). The left side
increases in \(H_i\) and decreases in \(t_i\), so use \(t_i=t\).

At \(c=0\) the desired inequality is equivalent to
\(tu+2t+2u>5\), or \(t>(5-2u)/(u+2)\).
To verify this compare \(\varphi(u)\) with
\(\varphi(t_0)\), \(t_0=(5-2u)/(u+2)\). Their difference vanishes at
one. Its derivative in \(u\) is
\(\log u+9\log(t_0)/(u+2)^2<0\).
Indeed, putting \(w=(1-u)/3\), the sign is equivalent to
\[
 -(1-w)^2\log(1-3w)-\log(1+2w)+\log(1-w)>0.
\]
The coefficients through degree three vanish. In degree four the
coefficient is \(21/2\). For \(n\ge5\) it equals
\[
 \frac{3^n}{n}-\frac{2\cdot3^{n-1}}{n-1}
       +\frac{3^{n-2}}{n-2}+\frac{(-2)^n-1}{n}>0
\]
since \(3^n/6>2^n+1\). This proves the comparison at zero.

For every \(v>0,\ v\ne1\), define
\[
 C(v)=\frac{1+2v}{(v-1)^2}-\frac{3}{2D(v)}.
\]
It decreases on each side of one. In fact
\[
 C'(v)=-\frac{2(v+2)}{(v-1)^3}+\frac{3(v-1)}{2vD(v)^2}.
\]
The sign of \(D(v)-\sqrt3(v-1)^2/(2\sqrt{v(v+2)})\) is that of
\(v-1\). This difference vanishes at one and has derivative
\[
 \frac{v-1}{v}
 \left[1-\frac{\sqrt3(v^2+4v+1)}{2\sqrt v\,(v+2)^{3/2}}\right]>0
\]
away from one, by the identity
\(4v(v+2)^3-3(v^2+4v+1)^2=(v-1)^3(v+3)\). Thus \(C'<0\).

For \(R=H_i/t,\ T=U/u\) at the matched choice \(t_i=t\), we have
\(tD(R)=uD(T)=\varphi(u)-c/2\).
Consequently (2) reduces to \(C(R)/t<C(T)/u\). As \(c\) increases,
\(R\) increases from \(1/t\) towards one, and \(T\) decreases from
\(1/u\) towards one. The inequality at zero persists, proving (2).

## Curvature and balance

Differentiating in \(c\) gives
\[
 y_i'=\frac{H_i}{2(t_i-H_i)},\quad
 z'=\frac{U}{2(U-u)},\qquad
 y_i''=\frac{t_iH_i}{4(t_i-H_i)^3},\quad
 z''=\frac{uU}{4(U-u)^3}.
\]
The two sides of (2) are twice the logarithmic derivatives of the
last two quantities. Thus \(y_i''/z''\) is strictly decreasing,
starting at \(s_i h^3/(\sigma x_i^3)\).

If the strict inequality in (1) failed, the function
\[
 B(c)=p_0 z(c)-\sum_{i>0} p_i y_i(c)
\]
would satisfy \(B(0)=0,\ B'(0)\ge0\), and \(B''(c)>0\) for
\(0<c<c_*\). Hence \(B(c)>0\) for positive \(c\), including the
endpoint by continuity and monotonicity. But at a nonpositive weak
contact the price must be \(-c\) with \(0<c\le c_*\). At zero price
all ordinary weak entries are one, forcing a constant column. At
negative price the exceptional entry is at most \(U\) even if it is
on the other branch. Balance therefore requires \(B(c)\le0\), a
contradiction.

This proves (1). When a strong ordinary entry occurs at nonpositive
price, [the matched-parameter test](../uniform-input/exceptional.md)
already gives \(\min_{i>0}s_i<2t\). Hence for every nonpositive
additional column either the minimum is below the matched multiplier
or (1) holds. The proof uses no floating-point estimates.

