# Local and global critical orders for the symmetric channel

Fix \(0<C<\log2\) and define
\[
  x=\tanh r,\qquad C=c(x)=r\tanh r-\log\cosh r,\qquad
  c(x)=\tfrac12[(1+x)\log(1+x)+(1-x)\log(1-x)] .
\]
Thus \(r\) increases strictly from zero to infinity. Write \(t=\alpha-1\) and \(b_t(C)\) for the binary symmetric channel (BSC) moment. We use the notation and fixed-prior theorems of [order.tex](../uniform-order/order.tex).

[The quartic sign](quartic-sign.md) settles local equality at the transition. [The meeting proof](meeting.md) shows that the exact local threshold with any output alphabet is the smaller of the two analytic curves below. They intersect only once, at order \(12.094421300\ldots\) and capacity \(.690962035575\ldots\) nats.

There are three useful thresholds in \(t\).

1. \(t_A(C)\) is where the BSC second derivative vanishes among two-output channels at capacity \(C\). It is analytic and strictly increasing from \(5/3\) to infinity. At and below this threshold the BSC is a strict local maximum in this family, and above it a strict local minimum, except for the identity at order one.
2. \(t_U(C)\) is the upper threshold for a **uniform prior** with any output alphabet. It is analytic and strictly increasing from 3 to infinity.
3. \(t_G(C)\) is the upper threshold allowing any optimal prior and any finite output alphabet. It is finite and continuous, with
\[
         5/3<t_G(C)\le\min(t_A(C),t_U(C)).
\]
The BSC maximizes exactly for \(-1<t\le t_G(C)\). It is the unique maximizer for \(-1<t<t_G(C)\), \(t\ne0\), up to the usual identifications. Above \(t_G\), strict improvement is possible at every order.

The thresholds \(t_G,t_A\) agree for all sufficiently small \(C>0\), and also on an open interval around the cubic transition \(C_*=0.50577015395\ldots\). For \(C\) sufficiently close to \(\log2\), \(t_G=t_U<t_A\). The proofs of these global statements are in [global-transition.md](global-transition.md). Identifying the entire intermediate global curve and proving monotonicity of \(t_G\) on it are separate problems.

## 1. The quadratic coefficient on the two-output family

Put \(m=1-2y\) for the output bias, with rows \(u>y>v\) as in [the cubic proof](../uniform-cubic/cubic.tex). Let \(x(m)=2u-1\). By reflection \(2v-1=-x(-m)\) and the equal-divergence condition is
\[
 c(x(m))+x(m)\operatorname{atanh}m-\tfrac12\log(1-m^2)=C .
\]
This determines \(x(m)\) analytically near zero. Write \(g=x/r,\ d=1-g,\ U=1-x^2\). Then
\[
 x(m)=x-gm+h m^2+O(m^3),\quad
 h=-[g^2/(2U)-g+1/2]/r,\quad
 p(m)=\frac{y-v}{u-v}=\tfrac12(1-dm/x)+O(m^3).
\]

Let \(A_f\) denote the quadratic coefficient of \(\mathbb E f(R)\) in \(m\) under the product law, with \(H=1+x,\ L=1-x\). Expanding the four atoms gives
\[
 \begin{split}
 2A_f={}&(d/x)[f(H)-f(L)]+[h-d-d^2/x]f'(H)
                 +[-h-d+d^2/x]f'(L)\\
       &+\tfrac12(x+d)^2 f''(H)+\tfrac12(x-d)^2f''(L).
 \end{split}
\]
For example, the high-ratio atom of the first row is
\(H+(x+d)m+(x+d+h)m^2+O(m^3)\) of product mass
\([1-(1+d/x)m+(d/x)m^2]/4+O(m^3)\). Its high-ratio partner in the second row has \(m\) replaced by \(-m\). Define
\[
 B(s)=\coth s-1/s,\quad B(0)=0,\quad S=\sinh(r)/r,\quad
 a=d/x=B(r),\qquad \gamma=-h-dg/x=(S^2-1)/(2r).
\]
Integration by parts combines the first three terms into
\(-\int_L^H(\gamma+a z)f''(z)\,dz\). With \(f(z)=z^{1+t}\), write \(A=A_f\). Using \(H=e^r/\cosh r,\ L=e^{-r}/\cosh r\) gives
\[
 \boxed{
 A=\frac{t(1+t)}{2}\frac{\sinh(tr)}{\cosh^t r}(S^2-1)\,D(t,r),\quad
 D(t,r)=B(tr)-x+\frac{2d}{S^2-1}\frac{tB(tr)-B(r)}{t+1}.}
\]
For the two endpoint terms after division by \(t(1+t)\), the weights on \(H^t,L^t\) are \((x+d)^2/(2H),(x-d)^2/(2L)\), with sum \(S^2-1+2d\) and difference \(-x(S^2-1)\).

For fixed \(r>0\), \(D\) increases strictly in \(t>0\) since \(B'(z)=z^{-2}-(\sinh z)^{-2}>0\) and
\[
 \frac{\partial}{\partial t}\left[\frac{tB(tr)-B(r)}{t+1}\right]
 =\frac{B(tr)+B(r)}{(t+1)^2}+\frac{tr B'(tr)}{t+1}>0.
\]
At \(t=1\), \(D=B(r)-x<0\) by \(\sinh r\cosh r>r\), and its limit at infinity is positive. For \(-1<t<0\), \(B(tr)<0\) and \(tB(tr)<B(r)\), so \(D<0\) as well. This already proves a unique simple positive transition at each \(r\).

## 2. Strict increase with capacity

For \(t>1\) set
\[
 \begin{split}
 P_t(r)&=t\sinh r\cosh(tr)-\cosh r\sinh(tr),\\
 Q_t(r)&=\cosh r\sinh(tr)-tr\cosh((t-1)r),\\
 W(r)&=\frac{\sinh^3 r-r^2\sinh r}{r^2(r\cosh r-\sinh r)}.
 \end{split}
\]
Here \(P_t>0\) since \(t\coth(tr)-\coth r=tB(tr)-B(r)>0\).
The sign of \(D\) is the sign of
\[
  1-\frac{t+1}{2t}\,W(r)\frac{Q_t(r)}{P_t(r)} .
\]
Indeed \(x-B(tr)=Q_t(r)/(tr\cosh r\sinh(tr))\) and \(d=(r\cosh r-\sinh r)/(r\cosh r)\).

Both \(W\) and \(Q_t/P_t\) have strictly positive derivatives on the positive ray. For a ratio of power series with positive denominator coefficients, strict increase of the coefficient ratios suffices. Expand the derivative numerator by pairing exponents in increasing order. In \(W\) the odd-power coefficient ratios, starting at \(n=5\), are
\[
 \frac{(3^n-3)/4-n(n-1)}{n(n-1)(n-3)}.
\]
These increase strictly. Indeed \(3^n/[n(n-1)(n-3)]\) increases at odd \(n\ge5\) by the ratio of successive terms, and both subtracted fractions decrease. Thus \(W\) increases from 1 to infinity.

For the other ratio put \(h_0=(t-1)/(t+1)\). The identities
\[
 \begin{split}
 2P_t&=(t-1)\sinh((t+1)r)-(t+1)\sinh((t-1)r),\\
 2Q_t&=\sinh((t+1)r)+\sinh((t-1)r)-2tr\cosh((t-1)r)
 \end{split}
\]
give positive denominator coefficients from \(r^3\) on and ratios at \(n=2k+1,\ k\ge1\)
\[
 \frac1{t-1}\left[1-\frac{4t}{t+1}\frac{k}{h_0^{-2k}-1}\right].
\]
These increase strictly because \((e^y-1)/y\) increases for \(y>0\). The ratio \(Q_t/P_t\) therefore increases from \(t(3-t)/(t^2-1)\) to \(1/(t-1)\).

Consequently \((t+1)WQ_t/(2tP_t)\) starts at \((3-t)/(2(t-1))\), increases strictly wherever positive, and tends to \(+\infty\). For \(1<t\le5/3\) the quadratic coefficient is negative for every \(C>0\). For \(t>5/3\) it changes sign once from positive to negative as \(C\) increases. At the zero, \(D_r<0<D_t\). The implicit function theorem now proves all the claims for \(t_A\), including the strictly positive derivative. The simple zero, its uniqueness and its monotonicity use no interval computation. Strictness of local optimality at the zero itself follows from [the quartic coefficient](quartic-sign.md).

## 3. Endpoint scales

As \(C\downarrow0\),
\[
 t_A(C)=5/3+\frac{32}{135}C+O(C^2).
\]
Indeed \(W=1+r^2/5+O(r^4)\). Expanding the formula for \(D\) at \(t=5/3\) gives
\(D(5/3,r)=-16r^3/135+O(r^5)\) and \(\partial_tD(5/3,r)=r+O(r^3)\). Use \(C=r^2/2+O(r^4)\).

As \(C\uparrow\log2\), put \(\delta=\log2-C\). Then
\[
       t_A(C)\sim \frac{e^{2r}}{8r^3}
             \sim\frac1{\delta\log^2(1/\delta)} .
\]
Indeed \(t_A\to\infty\), \(B(t_A r)=1-1/(t_A r)+O(e^{-2t_A r})\), \(1-x\sim 2e^{-2r}\) and \(2d/(S^2-1)\sim 8r^2e^{-2r}\). Insert these in \(D=0\) and use \(\delta\sim 2r e^{-2r}\).
