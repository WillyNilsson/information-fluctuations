# Lower bounds on high rows of a relaxed optimizer with slack

**Claim.** Suppose a maximizing finite law for \(R(423)\) has a supported slack row. For each high entry \(H>1\), let \(m\) be its row cost multiplier and \(a_i\lambda\) the supporting price of its column. Then
\[
 H>12,\qquad s=m+2>6,\qquad \lambda>3 .
\]
This includes high rows of the original law before weight reduction. No restriction on the ratios of the scales is needed.

Here \(\phi(x)=x\log x-x+1\), \(h(x)=(x-1)^2-2\phi(x)\), and \(R(k)\) maximizes \(\sum_i a_i\mathbb E h(r_i)\) over positive scales and finite laws of nonnegative ratios with \(\mathbb E r_i=1\) and \(\sum_i a_i\phi(r_i)\le1\) on each row. A supported row is slack if this last inequality is strict.

## Deleting a column

Set \(k=423,\ T=k\log k,\ a=1/\phi(T)\). The construction in [rigidity, Section 2](../all-d/rigidity.tex) multiplies the old scales and weights of an \(R(k-1)\) optimizer by \(1-a\) and \(1-1/T\), respectively. The new column has scale \(a\), ratio zero on the old rows and ratio \(T\) on an added row of weight \(1/T\) whose other ratios equal one. This preserves means and feasibility.

Put \(g(x)=(x-1)^2/\phi(x)\) for \(x>1\), \(g(1)=2\). As in [effective, Section 1](../cutoff/effective.tex), \(g\) is increasing and concave. Indeed \(1/g=\int_0^1(1-t)/(1+t(x-1))\,dt\) is decreasing, and Cauchy–Schwarz gives \((1/g)(1/g)''\ge2((1/g)')^2\). The row gain is at most \(g(X)-2\) for \(X\) the maximum of one and all ratios, since \(h\le0\) below one. In \(k-1\) columns, \(\mathbb E X\le1+\sum_j\mathbb E r_j=k\). Hence \(R(k-1)\le g(k)-2\).

Deleting any column \(i\) of any \(R(k)\) optimizer and using the construction above gives
\[
 a_i\mathbb E h(r_i)\ \ge\ R(k)-R(k-1)
 \ \ge\ a(T-1-2\log T)-(1/T+a)(g(k)-2)>.10863 .
\]
The last comparison is directed in [small.cpp](small.cpp). Since \(g(x)-2\le x-1\) for \(x>1\) by \(\log x\ge 2(x-1)/(x+1)\), the largest high in each column exceeds \(1.1\).

## The necessary comparison

Use [rigidity, Sections 3–4](../all-d/rigidity.tex) to reduce the weights while retaining a slack row. These steps require only optimality and slack. The reduced law has one high per column and \(m\ge0\). Following [pressure](../cutoff/pressure.tex), use the shifted multiplier \(s=m+2\). For \(\lambda>0,\ s\ge2\) write
\[
 2(U-1)-s\log U=\lambda,\quad 0<U=U(\lambda,s)<1,\quad
 W(\lambda,s)=h(U)-\lambda(U-1)-(s-2)\phi(U).
\]
Write \(L=U(\lambda,2)\), \(b=W(\lambda,2)=\lambda-(1-L)^2\) and \(B(\lambda)=b/(1-L)\).

Fix a high \(H\) and put \(Z=\log H\). Stationarity gives
\(s=s(H,\lambda)=(2(H-1)-\lambda)/Z\). Comparison of the high row with the slack contact gives \(h(H)-\lambda(H-1)\ge b\). In fact all other entries are low and their priced gains are at most the corresponding low maxima. Since \(b\ge0\) and \(h(H)=H^2-1-2HZ\), this yields
\[
 0<\lambda\le q(H):=h(H)/(H-1),\qquad
 \lambda\le H-2Z,\qquad s\ge 2+(H-2)/Z .
\]
The second inequality follows by inserting \(b=\lambda-(1-L)^2\) and dropping \(L(2-L)/H>0\). These contact bounds apply also to any original supported high.

For the reduced law put \(P(\lambda)=\mathbb E W(\lambda,s_\alpha)\) using its row multipliers. With \(u=U(\lambda,s(H,\lambda))\), the paired identity in [rigidity](../all-d/rigidity.tex) gives
\[
 A(H,\lambda):=H+u-s(H,\lambda)=P/P'\le B(\lambda).
\]
Indeed \(W_\lambda=1-U\), so \(P/P'\) is a weighted average of \(W/(1-U)\). This quotient decreases with \(s\) by [the low-root calculation in Section 4](../cutoff-roots/roots.tex). Explicitly, with \(y=1-U,\ z=-\log U\), its negative \(s\)-derivative multiplied by \(y^2(s-2U)\) is
\[
 s(y^2-Uz^2)+Uy((1+U)z-2y)\ge0
\]
by \(2\sinh(z/2)\ge z\) and \(z\ge2(1-U)/(1+U)\).

## Reducing the interval check to one dimension

For fixed \(H>1\) consider the larger range \(0<\lambda\le(H-1)^2/H\). Then \(sZ\ge H-1/H>2Z\) and \(u\ge1/H\) by evaluating the decreasing low equation at \(1/H\). Put \(t=\log(H/u)\), so \(0<t\le2Z\) and \(s=2u(e^t-1)/t\). Differentiating at fixed \(H\) gives
\[
 A_\lambda=\frac{1-u t/(s-2u)}{Z}
 =\frac{1-t^2/[2(e^t-1-t)]}{Z}
 \le\frac{t}{3Z}\le\frac23.
\]
For \(0<t<3\) the middle inequality uses \(e^t-1-t\le t^2/[2(1-t/3)]\) from \(n!\ge2\cdot3^{n-2}\) for \(n\ge2\). For \(t\ge3\) it is immediate. On the other hand,
\[
 B'=1-\frac{bL}{2(1-L)^3}\ge\frac23,
 \qquad b=2\sum_{n\ge3}(1-L)^n/n\le\frac{2(1-L)^3}{3L}.
\]
Thus \(A-B\) is nonincreasing in price. It suffices to prove a positive gap at one upper price for each \(H\). Use \(q(H)\) on \([1.1,8]\) and \(H-2\log H\) on \([8,12]\). Both lie in the larger range. For the first use \(\phi(H)\ge(H-1)^2/(2H)\) by the integral above. For the second use \(\log H>1\). The first price increases by convexity of \(h\) above one and the second increases on its stated interval.

For a closed interval \([x,y]\) let \([l,r]\) enclose the endpoint prices. The multiplier increases with \(H\) at fixed positive price since \(s_H=(2-s/H)/Z>0\), using \(\log H>1-1/H\). It decreases in price. Hence it lies between \(s_-=\max(2,s(x,r))\) and \(s_+=s(y,l)\). Since \(U\) increases with \(s\) and decreases with price, the code checks
\[
 x+U(r,s_-)-s_+-B(r)>0.
\]
On failure it bisects the interval into two closed children. MPFR imports the dyadic endpoints exactly and rounds every arithmetic operation and logarithm outwards. Native Newton steps only propose low-root endpoints, whose residual signs must pass directed tests. The recorded run covered both intervals with 548 leaves and verified a minimum lower gap greater than \(2\cdot10^{-6}\).

## Large highs and the original law

Consequently \(H>12\) on every high row of the reduced law. Since \(B(\lambda)\le\lambda\), the paired comparison gives \(s(Z-1)\le H-2-u\). Therefore
\[
 s\ge2+(H-2)/Z>6,\qquad
 \lambda\ge H-(H-2)/(Z-1)>3 .
\]
For the first bound \((H-2)/Z\) increases on this ray. For the second use \(12(1-1/(\log12-1))>3\).

The supporting plane at the same scales has equality on every original supported row because its nonnegative gap averages to zero. The slack row fixes the prices by differentiation, hence every original column has the same \(\lambda>3\) as in the reduced law. Suppose an additional high \(H\le12\) occurs. The contact bound \(\lambda\le H-2\log H\) forces \(H>6\), since the convex right side is below three at both 1 and 6. Let \(H_0>12\) denote the reduced high of this column. At fixed price the contact bound persists throughout \([H,H_0]\) by monotonicity of \(H-2\log H\). Thus \(s\ge2+(H-2)/Z\ge H/Z\), so
\[
 0<s_H\le(2-1/Z)/Z<1,\qquad A_H=1-s_H+U_s s_H>0 .
\]
This implies \(A(H,\lambda)<A(H_0,\lambda)\le B(\lambda)\), contradicting the same interval exclusion. Every additional high therefore exceeds 12 and its contact bound gives \(s>6\) as well.

## Replay

From the directory containing this file, use C++17 with ordinary floating-point semantics, pkg-config, MPFR and GMP.

~~~sh
build=$(mktemp -d)
c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off small.cpp \
  $(pkg-config --cflags --libs mpfr gmp) -o "$build/small"
"$build/small"
~~~
