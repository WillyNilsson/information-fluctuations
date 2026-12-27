# Excluding a supported all-low row for large alphabets

This note supplies the all-low argument using two inputs from [the uniform comparisons](../uniform/shifted.tex), namely the relaxation bound and the directed estimate in range 2. It permits an arbitrarily negative shifted multiplier on the low row. All numerical constants are rational. The [short check](signed-low.py) verifies the elementary numerical estimates without a grid.

## Statement and inputs

Let \(n=d-1,\ k=n-1,\ L=\log k\ge15\), and define
\[
 B=(k-1/k)/L,\qquad h=20\exp((L-15)/6),\qquad b=B-h,\qquad c=b/k.
\]
Thus \(.999/L<c<1/L\), since \(e^{-2L}+hLe^{-L}\) decreases. Assume a reduced saturated optimizer has \(n\) columns, a supported all-low row of mass \(p_0\) and one high row of mass \(p_i\) for each column. Write \(s_i\) for the shifted multiplier. By [the support argument](../support-audit.md), \(s_0<2\), each high has \(s_i>2\), the smallest price \(\lambda_a\) satisfies \(\lambda_a\le s_a-2\), and \(\bar s=\sum p_i s_i\ge B\), including row zero in this last sum.

Use \(U(\lambda,t)\), \(W_t=W(\lambda,t)\), \(P(\lambda)\), \(P'(\lambda)\) as in [the endpoint proof](../low/endpoint.tex). For a high at \(s\) with entry \(H\), set \(u=U(\lambda,s)\), \(A=H+u-s\), \(X=H-u\) and \(\Delta=XA\). Then
\[
 \lambda=2(H-1)-s\log H>0,\quad P=p_i\Delta,\quad P'=p_iX,\quad A=P/P'.
\]
For \(s,t>h\) put \(x=s-h,\ y=t-h,\ p=b/x,\ w=\min(1,b/y)\), and let
\[
 D_t=\frac{W_h-W_t}{t-h},\quad
 F(s,t)=\frac{x}{c\Delta}(W_h-bD_t),\quad Y=\frac{x^2}{c\Delta}.
\]
The first argument selects the price of the high. The quotient \(D_t\) also applies below \(h\) and is defined by continuity at \(h\).

The two inputs needed here are

1. Each column has gain at least \(.6/L\). This follows by deletion whenever \(2+R(k)\le B-.6/L\).
2. The ordinary directed comparison
   \[
   L(1-F(s,t))+G(t)(p-1)+J(t)-J(s)\ \ge0
   \]
   holds for \(Y\le .9\). The functions satisfy \(G(t)\ge .14(1-w)\), \(J(t)\ge0\), \(J(s)=0\) for \(x\le b\). Here \(J\) denotes the comparison potential called \(U\) in the numerical formulas, distinct from the low root. For the linear interpolation of \(G\) in \(1/w\), the required bound follows from \(G=.14(1/w-1)\) through \(1/w=1.5\), and \(G\ge.14(1- w)\) afterwards by its steeper slope up to \(2.6\) and \(G\ge.29\) beyond.

Under these inputs there is no such supported all-low row. It is enough that the ordinary comparison be non-strict.

## A uniform upper bound for the error coefficient

On every retained high \(s>h\), the entry equation implies \(H>37\). Indeed \(2(H-1)/\log H\) is increasing and is below 20 at 37. Put \(Z=\log H>3.6\). Then \(s<2H/Z<H\) and \(\Delta=H(H-s)+u(s-u)\ge H(H-s)\). Write \(D=(L-15)/6,\ z=Z-D\). From \(s>h\) we have \(e^z>10Z>36\), so \(z>3.5\). It follows that
\[
 Y < \frac{L(2-hZ e^{-Z})^2}{.999 Z(Z-2)}
 \le \frac{L(2-20z e^{-z})^2}{.999 Z(Z-2)}.
\]

For \(3.5<z\le6\), \(Z(Z-2)/L\ge z(z-2)/15\) by expanding and using \(15(2z-2)\ge6z(z-2)\). On the admissible part where \(e^z>10z\), the maximum of
\((2-20z e^{-z})^2/[z(z-2)]\) is at the unique root of \(e^z=10z(z-1)\) on that interval, by differentiation. That root exceeds \(5.5\), and there the quotient equals \(4(z-2)/[z(z-1)^2]\), a decreasing function on this range. Thus \(Y<1.89\).

For \(z\ge6\), division and the arithmetic-geometric mean inequality give
\[
 \frac{Z(Z-2)}L
 \ge\frac{2z-7+2\sqrt{(z-3.5)^2-1}}6
 \ge \frac{2z-7.25}3 .
\]
The quotient \((2-20z e^{-z})^2/(2z-7.25)\) decreases on this ray. Its derivative has the desired sign when
\(10e^{-z}[z+(2z-7.25)(z-1)]<1\), which holds at six and then decreases by differentiation. This gives \(Y<1.84\) on this part. In particular **\(Y<1.9\) throughout**.

## The modified directed comparison

Choose \(\alpha=1\) if \(Y\le.9\) and \(\alpha=.68\) otherwise. Then \(\alpha^2Y\le .9\). We claim
\[
 L(2\alpha-1-\alpha^2 F(s,t))+G(t)(p-1)+J(t)-J(s)\ \ge0.
\]
Only \(Y>.9\) needs proof. In this case with \(a=1+\sqrt{1+4L/.899}\),
\[
 (H/s)(H/s-1)<L/.899,\qquad H/s<a/2,\qquad Z<a.
\]
Consequently \(x<H<e^a<.2b\), and
\[
 \lambda<2e^Z(1-Z/a)\le 2e^{a-1}/a<.06\,b/L .
\]
For the last numerical comparisons use \(b>.999 e^L/L\). The ratios \(Le^{a-L}\) and \(L^2e^{a-1-L}/a\) decrease, since \(a'<.28\) on \(L\ge15\). Also
\[
 x^2>.899 H^2(1-2/Z)/L,\qquad x>.63H/\sqrt L,\qquad
 \lambda/x<3.2\sqrt L .
\]
Hence \(\lambda^2/(2bx)<.025\).

The secant \(D_t\) is the average of \(\varphi(U(\lambda,\cdot))\) between \(h\) and \(t\), so lies in \([0,1]\) and decreases in \(t\). If \(t\le B\) then \(W_h-bD_t\le W_B\le\lambda^2/[2(B-2)]\) by integrating \(1-U\le\lambda/(B-2)\) in price. For \(t>B\) use the convex combination \((1-w)W_h+w W_t\), with \(W_h\le\lambda\) and \(W_t\le W_B\). Thus in both cases
\[
 \alpha^2 F(s,t)\le .9\left[(1-w)\lambda/x+.025\right].
\]
Since \(J(s)=0\) and \(p-1>.8b/x\), the left side in the claimed comparison is at least
\[
 L(.36-.9\cdot.025)+(.14\cdot.8-.9\cdot.06)(1-w)b/x>0 .
\]

## Averaging, including a signed low row

Let \(M\) contain all highs with \(s_i>h\), let \(m=n-|M|\) count the discarded highs, and include the low row in the complement of \(M\). Put
\[
 E=\sum_{i\notin M}p_i(h-s_i)>0,\quad v=\sum_M p_i x_i=\bar s-h+E\ge b+E,
 \qquad \pi_i=p_i x_i/v\quad (i\in M).
\]
In particular \(M\) is nonempty. For each price, writing \(\bar D\) for the \(\pi\)-average of \(D_t\), one has
\[
 P=W_h-v\bar D+\sum_{i\notin M}p_i(h-s_i)D_{s_i}
 \le W_h-b\bar D+E .
\]
Use \(T_i=c\Delta_i/P_i=c/p_i\) for each retained high and \(T_i\ge 2\alpha_i x_i-\alpha_i^2 x_i^2/T_i\). Since \(\sum_M p_i\alpha_i^2 Y_i\le.9\), the preceding bound gives
\[
 (n-m)c\ge v\,\mathbb E_{\pi\otimes\pi}[2\alpha_i-\alpha_i^2 F(s_i,s_j)]-.9E
 \ge v-.9E\ge b+.1E .
\]
The second inequality uses the modified directed comparison. The potentials cancel and the \(G\)-term has nonpositive average because \(\mathbb E_\pi[b/x_i-1]=b\sum_Mp_i/v-1\le0\). Since \((n-1)c=b\), this already contradicts \(m\ge1\).

## The case with no discarded high

Suppose \(m=0\). At the smallest price \(H_a>37\), \(Z=\log H_a>3.6\), and \(\lambda_a\le s_a-2\) gives \(s_a\ge2H_a/(1+Z)\). Thus
\[
 A_a-\lambda_a=s_a(Z-1)-H_a+u_a+2
 \ge H_a(Z-3)/(Z+1)+2>6.82 .
\]
At this price \(W_t\le\lambda_a(1-U)\) for every \(t\ge2\) by nonpositivity of the low gain. At row zero,
\(W_{s_0}-\lambda_a(1-U)\le h-s_0\) by the same nonpositivity and \(\varphi(U)\le1\). Hence \(E\ge P'_a(A_a-\lambda_a)\).

The contribution of the column to gain is at most \(p_a(H_a-1)^2/\varphi(H_a)\) by the high budget. By the deletion input and \(P'_a=p_a(H_a-u_a)\),
\[
 P'_a>\frac{.6}{L}\frac{\varphi(H_a)}{H_a-1}>
 \frac{.6}{L}(Z-1)>\frac{.6\cdot2.6}L.
\]
Therefore \(.1E>1/L>c\), contradicting the preceding count even when \(m=0\). No lower bound on \(s_0\), and no estimate on the total scale, has entered this argument.

Run **python3 -B signed-low.py** in this directory for the numerical checks.
