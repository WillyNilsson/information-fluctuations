# Excluding a supported all-low row for \(10\le L\le15\)

The proof uses the unshifted directed estimate on the higher multipliers. A second comparison handles the smaller multipliers through the derivatives of the column pressures. It only needs a one-dimensional bound on a symmetric expression.

## Inputs and notation

Let \(n=d-1,\ k=n-1,\ L=\log k,\ B=(k-1/k)/L\), and set
\[
 b=B-2-.5/L,\qquad c=b/k.
\]
Assume \(10\le L\le15\). Then \(.999/L<c<1/L\) by the left endpoint. Assume a reduced saturated optimizer has \(n\) columns and a supported all-low row 0. As in [the large-alphabet argument](signed-low.md) there is one distinct high row per column. Denote the masses by \(p_i\), the shifted multipliers by \(s_i\), and put \(x_i=s_i-2\). The [support argument](../support-audit.md) gives \(s_0<2,\ x_i>0\) on highs, and \(\lambda_a\le s_a-2\) at a least-price column \(a\). Also \(\bar s=\sum_i p_i s_i\ge B\), including row zero.

Write \(H\) for the high on a given row \(i\), \(s=s_i\), \(\lambda=\lambda_i\), \(x=s-2\), \(r=H-1\), \(Z=\log H\). With the definitions \(u=U(\lambda,s)\), \(X=H-u,\ A=H+u-s,\ \Delta=XA,\ W_t=W(\lambda,t),\ z_t=1-U(\lambda,t)\) of the endpoint argument,
\[
 \lambda=2r-sZ,\qquad P=\sum_jp_jW_{s_j}=p_i\Delta,\qquad
 P'=\sum_jp_jz_{s_j}=p_i X,\qquad A=P/P'.
\]
Here \(W_t=\lambda-(t-2)z_t-z_t^2\). The high branch gives \(x<2r/Z-2<r\). We also use \(0<\lambda<r\). For \(H<e\) this follows by the equal-cost switch. For \(H\ge e\) the low-row comparison in Section 3 of [endpoint.tex](../low/endpoint.tex) gives \(\lambda\le H-2\), hence \(H\le s\log H\). These facts do not require a bound on \(s_0\) from below.

For a second retained multiplier \(t\), put \(y=t-2\), \(p=b/x\), \(w=\min(1,b/y)\) and
\[
 D_t=\frac{W_2-W_t}{t-2},\qquad
 F(s,t)=\frac{x}{c\Delta}(W_2-bD_t).
\]
We use the continuous extension of \(D_t\) and allow \(t<2\) in this secant. It lies in \([0,1]\) and decreases, as an average of \(\varphi(U(\lambda,\cdot))\).

Both inputs follow from [the shifted comparison](../uniform/shifted.tex), using its relaxation bound and the directed comparison in range 3 at the upper endpoint of the allowed parameter.

1. Each column has gain at least \(.5/L\), for example by deletion if \(2+R(k)\le B-.5/L\).
2. On the retained domain below, the ordinary directed estimate holds for \(\alpha=1\) in
   \[
   L(2\alpha-1-\alpha^2 F(s,t))+G(t)(p-1)+J(t)-J(s)
   \ \ge\ .12(1-p)_+^2 . \tag{1}
   \]
   Here the comparison potential \(J\) is nonnegative, vanishing for \(x\le b\). The coefficient \(G\) is nonnegative and at least the following function of \(1/w\), linearly interpolated and then constant.
   \[
   \begin{array}{c|rrrrrrr}
      1/w&1&1.3&1.5&2.6&4&8&18\\ \hline
      1000G_{\rm lower}&0&42&70&290&450&730&960
   \end{array}
   \]
   In particular the comparison with last value 1100 suffices.

## Retained rows and a modified scalar inequality

Use the following bands, with either adjacent choice valid at shared endpoints. Retain the high rows \(M=\{i:x_i>T\}\). The other high rows form \(W\) and \(m=|W|\). Use \(H_0\) for a numerical lower bound on the retained highs.
\[
 \begin{array}{c|rrrr}
 [l,u_*]&[10,10.6]&[10.6,11.8]&[11.8,13.8]&[13.8,15]\\ \hline
 T&30&37&50&62\\
 H_0&68.5&88&126&164
 \end{array}
\]
On every retained row \(H>H_0\), by testing \(2(H_0-1)/\log H_0<T+2\) and using monotonicity. Thus \(s<2H/Z<H\) and \(\Delta\ge H(H-s)\).

Let \(\eta=.97,\ Y_0=x^2/[cH(H-s)]\), and choose \(\alpha=\min(1,\sqrt{\eta/Y_0})\). Then \(\alpha^2 x^2/(c\Delta)\le\eta\). We verify (1) with this choice when \(Y_0>\eta\). Put \(c_*=.999/u_*, b_*=.999 e^l/l,\ d_*=(1+\sqrt{1+4/(c_*\eta)})/2\). Then
\[
 H/s<d_*,\quad Z<2d_*,\qquad x<s<2e^Z/Z<e^{2d_*}/d_*<b_*.
\]
So \(J(s)=0\), \(p>1\). As in the large-alphabet argument,
\[
 W_2-bD_t\le (1-w)\lambda+w^2\lambda^2/(2b).
\]
Indeed for \(y\le b\) use the secant at \(y=b\), and otherwise use \(W_t\le\lambda^2/(2y)\). Multiplying (1) by \(x/L\), it suffices to prove
\[
 2\sqrt{\eta c_*H(H-s)}-x
 -\eta\lambda(1-w+w^2\lambda/(2b_*))
 +G_{\rm lower}(t)(b_*-x)/u_* >0 . \tag{2}
\]
For this test keep \(w\) fixed. At fixed \(H\) the left side is concave in \(s\) since \(\lambda\) is affine in \(s\). Thus only the two endpoints
\[
 \max(T+2,H/d_*)\le s\le 2(H-1)/Z
\]
need testing. At the upper endpoint \(\lambda=0\). There
\[
 \frac{x^2}{c_* H(H-s)}
 \le\frac{(2-(2+2Z)e^{-Z})^2}{c_*Z(Z-2)} <4\eta .
\]
The right expression decreases for \(Z>4.2\). Its logarithmic derivative is negative by \(2Z^2 e^{-Z}<2-(2+2Z)e^{-Z}\), first checked at \(4.2\) and then preserved by monotonicity. The bound at \(H_0\) suffices. This proves (2) at the upper endpoint.

At the lower endpoint [middle.cpp](middle.cpp) covers \(4\le Z\le12\) in intervals of width \(1/200\), skipping only when \(H<H_0,\ Z>2d_*\), or the upper price is negative. The displayed \(d_*\) satisfy \(2d_*<12\). Each finite piece of \(G_{\rm lower}\) is split into 16 equal intervals in \(1/w\), with one more interval \(0\le w\le1/18\). On these use the lower endpoint for \(G_{\rm lower}\), the upper endpoint for \(1-w\), and the upper endpoint for \(w^2\). The smallest recorded lower bound in (2) exceeded .15.

## The mass seen by the retained comparison

Define
\[
 E=p_0(2-s_0)>0,\quad q=1-\sum_M p_i,\quad
 Q=q+\sum_M p_i(1-x_i/b)_+,\quad
 v=\sum_M p_i x_i,\quad \pi_i=p_i x_i/v .
\]
We have \(v\ge b+.5/L+E-\sum_Wp_i x_i\ge b-TQ>0\). For any price, with \(\bar D=\mathbb E_\pi D_t\), monotonicity of \(D_t\) gives
\[
 P-(W_2-b\bar D)
 =-(\bar s-2-b)\bar D+E(D_{s_0}-\bar D)
    +\sum_{j\in W} p_j x_j(\bar D-D_{s_j})\le E.
\]
Apply \(T_i=c\Delta_i/P_i=c/p_i\ge2\alpha_i x_i-\alpha_i^2 x_i^2/T_i\) to \(M\), then use (1) with two independent \(\pi\)-distributed arguments. The potentials cancel. The coefficient term has nonpositive average since
\(\mathbb E_\pi[p-1]=b(1-q)/v-1\le0\), as \(v\ge b-Tq\). Thus
\[
 (n-m)c\ge v+\mathcal D-.97 E,\qquad
 \mathcal D=\frac{.12v}{L}\mathbb E_\pi(1-p)_+^2 .
\]
Since \((n-1)c=b\), this gives
\[
 (m-1)c+.5/L+.03E+\mathcal D\le\sum_{i\in W}p_i x_i . \tag{3}
\]
The key identity is \(v\mathbb E_\pi(1-p)_+=v-b(1-Q)\). Consequently
\[
 \mathcal D\ge\frac{.12}{L}\frac{(v-b(1-Q))^2}{v}
 \ge \frac{.12(b-T)^2}{Lb}Q^2\ge C L Q^2,\qquad
 C=\frac{.12(b_*-T)^2}{l^2 b_*}.
\]
The second inequality uses monotonicity in \(v\ge b-TQ\). For the last, replace \(b\) from below by \(.999 e^L/L\), then use increase of \(e^L/L^3\) and \(1-TL/(.999e^L)\). In every band \(C>2.5\).

If \(m=0\), the least price has \(H_a>68,\ Z>4.2\). As in the large-alphabet argument
\(A_a-\lambda_a\ge H_a(Z-3)/(Z+1)+2>17\) and \(E\ge P'_a(A_a-\lambda_a)\). The deletion input gives \(P'_a>.5(Z-1)/L\), since the column gain is at most \(p_a(H_a-1)^2/\varphi(H_a)\). Hence \(.03E>.5/L\), contradicting (3) since \(c<1/L\).

## The smaller multipliers

Suppose \(m\ge1\). Give the weak rows \(W\) and row zero weights \(q_j=p_j\), and each retained row weight \(q_j=p_j(1-x_j/b)_+\). These weights sum to \(Q\). Put \(Z_\lambda(y)=1-\exp(-\lambda/y)\) for \(y>0\), with value 1 for \(y\le0\). At any positive price the derivative identity gives
\[
 P'(\lambda)\le\lambda/b+\sum_j q_j Z_\lambda(x_j)\le\lambda/b+Q. \tag{4}
\]
Indeed for \(y>0\) the low equation gives \(z_{y+2}\le Z_\lambda(y)\le\lambda/y\), since \(-\log(1-z)\ge z\). Thus on retained rows \(z_{y+2}\le(1-y/b)_+ Z_\lambda(y)+\lambda/b\).

If \(Q\le1.10/L\), (4) and \(X\ge r\) give the following bounds on each weak \(\gamma_i=p_i x_i\). For \(r<1\), \(x<.886\), so \(\gamma_i\le.886Q\). For \(1\le r\le4\), \(x/r<.886,\ x<3\) give \(\gamma_i\le.886Q+3/b\). For \(r\ge4\), \(x/r<.744\) gives \(\gamma_i\le.744Q+T/b\). These use decrease of \(2/\log(1+r)-2/r\), and \(\lambda<r\). In every band \(3L/b<.014,\ TL/b<.14\). Thus \(\gamma_i<c\) in all cases. With \(m-1\) rows paid by \((m-1)c\), (3) would give
\[
 .5/L+2.5L Q^2\le .886 Q+.14/L ,
\]
impossible by completing a square.

For larger \(Q\), transfer the weak-row contributions using (4). Put
\[
 f_i=\frac{x_i^2}{4(c X_i-x_i\lambda_i/b)}.
\]
The denominator is positive since \(x_i\le T,\ \lambda_i<r_i\) and \(T/(bc)<1\). We claim
\[
 (\gamma_i-c)_+\le p_i f_i \sum_j q_j Z_{\lambda_i}(x_j). \tag{5}
\]
Indeed when \(\gamma_i>c\) put \(\tau=\lambda_i/b\). This gives \(P'_i>\tau\) and
\[
 x_i-\frac{cX_i}{P'_i}
 =\left(1-\frac{\tau}{P'_i}\right)
   \left(x_i-\frac{cX_i-x_i\tau}{P'_i-\tau}\right)
 \le f_i(P'_i-\tau)
\]
by a square. This proves (5).

## A symmetric bound in one variable

Let \(R(x)>0\) solve \(2R=(x+2)\log(1+R)\) for \(x>0\). For each weak row with \(s=x+2\le64\), \(H\le6s\). This is immediate below \(e\), and otherwise follows from \(H\le s\log H\) by testing \(6s\) and \(\log384<6\). The price derivative \(2-s/H\) along the high branch up to \(H\) is at most \(11/6\). Thus \(r\ge R(x)+(6/11)\lambda\). Write
\[
 d_0=\frac6{11}-\frac{Tl}{.999 b_*}>0,\qquad
 K(x,y)=\sup_{\lambda>0}
 \frac{x^2 Z_{\lambda}(y)}{4(.999)(R(x)+d_0\lambda)}.
\]
Define \(K(0,y)=0\). Since \(L^2e^{-L}\) decreases,
\(6/11-T/(bc)\ge d_0\). Hence \(f_i Z_{\lambda_i}(y)\le L K(x_i,y)\).

The function \(K\) increases in its first argument and decreases in the second. For the first assertion it suffices that \(R(x)/x^2\) decreases. With \(H=1+R,\ Z=\log H\), differentiating \(x=2R/Z-2\) reduces this to \(HZ(R+Z)\ge 2R^2\), a consequence of \(Z\ge2R/(H+1)\). For \(y>0\) the supremum is at \(\lambda=y\rho\), where \(e^\rho=1+\rho+R(x)/(d_0 y)\), giving
\[
 K(x,y)=\frac{x^2}{4(.999)[R(x)+d_0 y(1+\rho)]}.
\]
For \(y=0\) omit the last term. Lower bounds on \(R(x)\) follow by 36 iterations of \(R\mapsto(x+2)\log(1+R)/2\) starting at \(x\), since \(x<R(x)\). Lower bounds on \(\rho\) follow by seven iterations of its logarithmic equation starting at zero with the lower \(R\). All interval operations, square roots, exponentials and logarithms in the checker use MPFR-directed endpoints from the counting proof.

For \(0\le y\le x\le T\), the symmetric average of \(K(x,y),K(y,x)\) is bounded by the average of \(K(T,y),K(y,y)\). On each of 512 equal closed subintervals \([a_0,a_1]\) of \([0,T]\) use \(K(T,a_0),K(a_1,a_0)\). The resulting maximum \(C_0\) also covers a partner outside \(W\), for which only one term occurs, bounded by \(K(T,0)\). The checker gives \(C-C_0>.42\) on all four bands. Summing (5) with the weights \(q_i q_j\) and symmetrizing therefore gives
\[
 \sum_W(\gamma_i-c)\le C_0 L Q^2 .
\]
By (3) this would imply \(.42L Q^2<c-.5/L<.5/L\), impossible for \(Q>1.10/L\). This concludes the exclusion.

## Replay

Run from the directory of this note with C++17, MPFR and GMP installed.

~~~sh
set -eu
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check"; rmdir "$tmp"' EXIT
c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
    middle.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
"$tmp/check"
~~~

The lower bounds for \(C-C_0\) exceeded \(.452,1.48,6.54,41.20\), respectively.
