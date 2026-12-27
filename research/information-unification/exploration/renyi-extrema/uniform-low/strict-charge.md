# A strictly negative low-row contribution

This strengthens the charge estimate of the [support calculation](../support-audit.md) for a supported all-low row. It is independent of the number of columns.

## Statement

Let \(p_0\) be the mass of the all-low row at multiplier \(s_0<2\). Write \(h_0=2-s_0\). The high rows have multipliers \(s_j=2+x_j>2\), one per column. Choose a minimum-price column \(a\), and put \(r=H_a-1\), \(x=x_a\), \(Z=\log(1+r)\), \(\lambda=\lambda_a\). As in the [original charge estimate](../low/charge.md), let
\[
 d=\frac{x(1+r)+\lambda-r^2}{r},\qquad
 T(t)=W(\lambda,t)+d(1-U(\lambda,t)),\qquad F=h_0-T(s_0).
\]
Here \(U\) is the low maximizer for the priced scalar function
\((u-1)^2-t\varphi(u)-\lambda(u-1)\) on \(0\le u\le1\), with \(\varphi(u)=u\log u-u+1\), and \(W\) is its value. Thus \(U=0\) for \(t\le0\), and for \(t>0\) it solves \(2(U-1)-t\log U=\lambda\) on the decreasing branch. In the saturated optimizer setting of the [endpoint proof](../low/endpoint.tex), we have
\[
 \boxed{F\ge\frac{r^2}{8(1+r)^2}>0,\qquad
 (t-2)T(t)\le\frac32 F\quad(t>2).}
\]
In particular, writing \(I=\sum_{j\ne0,a}p_j/x_j\), the charge identity implies
\[
 p_a x-p_0h_0
 \le \min(.16,1.5F)I-Fp_0.
\]
If \(I<2p_0/3\), the two discarded rows therefore contribute a strictly negative total. This lemma by itself does not establish that inequality on \(I\).

## Scalar reductions

The previous support calculation gives the following necessary bounds:
\[
 x=(2r-\lambda)/Z-2,\qquad
 0<\lambda\le x,\qquad \lambda\le r^2/3.
\]
In particular \(\lambda\le2(r-Z)/(1+Z)\), an increasing function of \(r\). For \(H=1+r\ge e\) we also have \(\lambda\le r-1\), by the comparison at \(t=\max(0,s_0)\) in Section 3 of the endpoint proof. For \(H<e\), switching to the equal-cost low \(1-w\) gives \(\lambda\le r-w\), where \(r-w\) increases with \(r\) since \(1-w<1/H\) and \(w'=Z/[-\log(1-w)]\).

For \(z=1-U(\lambda,t)\in(0,1)\) write \(v=-\log(1-z)\). Then
\[
 t=t(z)=\frac{\lambda+2z}v,\qquad
 B(z)=\frac{W(\lambda,t)}{z}=\lambda/z+2-t(z)-z
      =\lambda p(z)+z(2p(z)-1),\qquad
 p(z)=1/z-1/v .
\]
The continuous extension of \(p\) increases from \(1/2\) to 1, so \(B\) increases. Write \(z_0=1-U(\lambda,s_0)\). In the case \(z_0<1\), the low quotient at this row dominates every other actual low quotient in column \(a\). By stationarity and balance, excluding the high itself gives the sharper comparison
\[
 B(z_0)\ge
 \frac{\sum_{j\ne a}p_jW(\lambda,s_j)}
      {\sum_{j\ne a}p_j(1-U(\lambda,s_j))}
 =\frac{p_a(r^2-xr-\lambda)}{p_a r}
 =:C=r-x-\lambda/r.
\]
Indeed the priced scalar value at the high is \(\lambda+xr-r^2\). This also gives \(C+d=x/r\), proving the charge identity used above.

Define \(L(w)=(p(w)-1/2)/w\) for \(w<1\), extended at zero and one. For negative \(w\) the same logarithmic formula applies. Taylor's integral remainder in \(\int_0^1(1-w)^u\,du=w/[-\log(1-w)]\) gives
\[
 L(w)=\int_0^1\int_0^1 u(1-u)(1-v)(1-vw)^{u-2}\,dv\,du.
\]
It is positive and increasing. Put \(\tau=\lambda/r^2,\ A=\lambda/r\). Substitution into \(C\) gives
\[
 C/r^2=\tau/2+(2-A)L(-r),\qquad
 (B(ry)-\lambda/2)/r^2=y(2y+A)L(ry).
\]
If \(C>1+\lambda=B(1)\), then \(z_0=1\). Otherwise there is a unique \(y\in(0,\min(1,1/r)]\) satisfying
\[
 y(2y+A)L(ry)=(2-A)L(-r).
\]
We have \(z_0\ge ry\).

For \(0<z<1\) set
\[
 F(z)=(2-t(z))(1-z)-\lambda+z^2-dz.
\]
Then \(F=F(z_0)\), including the continuous endpoint \(F(1)=1-\lambda-d\) even if \(s_0<0\). On any closed interval \([z,1]\) the minimum is attained at one of the endpoints. To see this, \(t(z)\) is strictly decreasing and
\[
 \frac{d}{dt}\big(T(t)+t-2\big)
 =U\left(1+v-\frac{d v^2}{\lambda+2\varphi(e^{-v})}\right).
\]
Since \(d\le1\) by the original charge proof, this is nonnegative for \(v\le1\) by \(2(1+v)\varphi(e^{-v})\ge v^2\). Multiplication by \(e^v\) and the cubic Taylor lower bound reduce the latter to \(v^3(2-v-v^2)/6\ge0\). For \(v\ge1\) the function \((1+v)(\lambda+2\varphi(e^{-v}))/v^2\) decreases. Indeed \((2+v)e^v\ge(1+v)(2+v+v^2)\) follows from the fourth-order Taylor polynomial. Thus \(F(z)\) can only change from increasing to decreasing. At the special lower endpoint \(ry\),
\[
 F(ry)=(1+y)r^2\left[C/r^2+(1-1/y)\tau/r\right],
\]
using \(B(ry)=C\) and \(C+d=x/r\).

## Two analytic ends

For \(r\ge49\) one has \(Z>15/4\). Then \(C>1+\lambda\) since
\[
 C-1-\lambda\ge 1+r-2r/Z-2(1+r)/(1+Z)>0.
\]
Also \(d+\lambda<0\) by the original charge proof. Consequently \(F>1\) and \(T(t)<0\) for \(t>2\).

For \(0<r\le1/16\) put \(Y=1-137r/200\). Then \(y\ge Y\) whenever the root exists. In fact
\(L(-r)\ge1/12-r/24\) by convexity, and \(L(z)\le1/12+z/(24(1-z))\) for \(0\le z<1\) because the nonnegative Taylor coefficients from the integral of \((1-z)^u\) decrease after the linear term in that expansion. Using \(A\le r/3\), the sufficient polynomial
\[
 (2-r/3)(1-r/2)(1-rY)-(2Y^2+rY/3)(1-rY/2)
 =\tfrac{11}{150}r+\tfrac{5431}{20000}r^2+
 \tfrac{11921}{120000}r^3-\tfrac{3097159}{24000000}r^4
\]
is positive. It follows that
\[
 F(ry)/r^2\ge
 (1+Y)\left[(2-r/3)(1-r/2)/12+
    (1/2-137/(200Y))/3\right]>.17 .
\]
Also \(F(1)=2r(1+r)L(-r)+\tau((1+r-Z)r/Z-r^2)\ge r/6\).
Finally, for \(t>2\) one has \(B(z)\le\lambda\) by \(\varphi(1-z)\ge z^2/2\), and \(0<z(t-2)\le\lambda\). Thus \((t-2)T(t)\le \lambda(d+\lambda)_+\le r^2\tau(1-\tau+\tau r^2)<.224r^2\), proving both conclusions.

## Directed interval check of the remaining domain

The program [strict-charge.cpp](strict-charge.cpp) covers \([1/16,49]\times[0,1/3]\) in \(r,\tau\), using the variable name **x** for \(r\). It applies the price bounds above, discarding the cost-mate box for \(H<e\) only if the upper \(r\) and lower \(\lambda\) satisfy \(1-r+\lambda>0\) and \(\varphi(1-r+\lambda)<\varphi(1+r)\). It uses the upper bound \(r-1\) only above \(r=1.72\). The formula in the original charge proof gives an upper bound on \(d\) at the lower corner. Take lower bounds for \(C/r^2\) by using the lower \(\tau\), upper \(A\) and upper \(r\).

If \(C>1+\lambda\) is certified, only the endpoint at one is needed. Otherwise a proposed \(Y>0\) is certified as a lower bound for \(y\) by the root inequality using upper \(A,r\). In the expression for \(F(ry)\), replace \(1-1/y\) by \(1-1/Y\) and use interval division for \(\tau/r\). Use \(1+Y\) and the lower \(r\) in the prefactor only for a positive bracket. The comparison with \(F(1)\) covers any point without a root.

A second lower bound for \(z_0\) uses the common low contact, as in the support calculation. For a proposal \(z\) satisfying \(\varphi(1-z)\le\varphi(H)\), define
\[
 J(H,t,\lambda)=r^2-\lambda r-t\varphi(H)-W(\lambda,t).
\]
If \(z_0\le z\), then \(s_0\ge t(z)>0\). At the common multiplier \(s_0\) the high row ties the low row, and its other entries are bounded by their low maxima. Thus \(J(H,s_0,\lambda)\ge0\). Since \(J\) decreases weakly in \(t\ge t(z)\), we must have \(J(H,t(z),\lambda)\ge0\). This last expression decreases in price because \(t(z)\) and \(W(\lambda,t(z))=zB(z)\) increase in price at fixed \(z\). At fixed \(t,\lambda\) the maximum over an interval of \(H\) is attained at one of its endpoints, since \(2r-t\log H-\lambda\) starts negative at one and crosses zero only once above one. The code therefore takes the lower price and tests both endpoints for strict negativity to certify \(z_0>z\). It then uses the smaller lower bound at \(z,1\), taking the upper price and upper \(d\) in \(F(z)\). This can improve the first lower bound.

Let \(q\) denote the certified positive lower bound for \(F\). The program checks \(q\ge r^2/(8(1+r)^2)\) using the upper \(r\). The partner proof uses the same slab test as the original charge bound with \(3q/2\) as the upper target on \((t-2)T(t)\). More precisely it uses \(q/C_*\) with \(C_*\) rounded up from \(2/3\), then rounds the quotient down. For \(r\le1/2\) the simpler estimate \(\lambda(d+\lambda)_+\) is tried first.

Every certified comparison uses MPFR-directed operations on binary64 endpoints. Native bisections propose only trial bounds or common endpoints for both children. Any unresolved box causes a nonzero exit. The run covered **8,834 closed boxes** with **32,972 positive partner slabs**.

~~~sh
set -eu
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check"; rmdir "$tmp"' EXIT
c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
   strict-charge.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
"$tmp/check"
~~~
