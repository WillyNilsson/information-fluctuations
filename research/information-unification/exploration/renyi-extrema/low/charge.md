# Uniform charge bound for the minimum-price column

Let \(H=1+x>1\), \(Z=\log H\), and \(\lambda>0\). Assume only
\[
 s_a=\frac{2x-\lambda}{Z},\qquad \lambda\le s_a-2 .
\]
These are the high entry equation and the minimum-price lemma of [the support audit](../support-audit.md). In particular no restriction on the sign of the all-low multiplier is needed for this estimate. Put
\[
 d=\frac{(s_a-2)H+\lambda-x^2}{x},
 \qquad \varphi(u)=u\log u-u+1 .
\]
For \(s>2\), let \(u=U(\lambda,s)\in(0,1)\) solve
\(2(u-1)-s\log u=\lambda\). This root exists and is unique by strict decrease on \((0,1)\). Define
\[
 W(\lambda,s)=(u-1)^2-s\varphi(u)-\lambda(u-1),
 \qquad T_a(s)=W(\lambda,s)+d(1-u).
\]
Then
\[
 \boxed{\quad T_a(s)<\min\left\{.235,\frac{.16}{s-2}\right\}
 <\min\left\{.25,\frac{.18}{s-2}\right\}.\quad}
\]
Thus every other high row in the charge identity of the support audit obeys the bound. The estimate does not apply to a partner with \(s\le2\).

## A bounded variable for the partner

Write \(z=1-u\), \(v=-\log(1-z)\) and
\[
 p(z)=\frac1z-\frac1v,\qquad p(0)=\tfrac12,\qquad p(1)=1.
\]
The continuous extension is increasing. In fact
\(p'(z)=1/((1-z)v^2)-1/z^2>0\) because
\(z/\sqrt{1-z}=2\sinh(v/2)>v\). Substituting \(sv=\lambda+2z\) gives
\[
 \begin{aligned}
 G(\lambda,z)&=z(s-2)=\lambda-zp(z)(\lambda+2z),\\
 W(\lambda,s)&=\lambda-z(s-2)-z^2,\\
 B(\lambda,z)&=W(\lambda,s)/z=\lambda p(z)+z(2p(z)-1),\\
 T_a(s)&=z(B+d),\qquad (s-2)T_a(s)=G(B+d).
 \end{aligned}
\]
In these formulas \(G\) decreases in \(z\), while \(B\) increases. Both are nondecreasing in \(\lambda\) at fixed \(z\), since \(zp(z)\le1\). These monotonicities hold on the entire closed unit interval. The feasible points have \(0<G\le\lambda\) and \(B\le\lambda\), the latter because \(\varphi''(u)=1/u\ge1\) for \(0<u\le1\). This includes arbitrarily large finite \(s\) without truncation.

## The high parameters and the two ends

From the price ceiling,
\[
 0<\lambda\le L(x):=\frac{2(x-Z)}{1+Z}\le x^2 .
\]
The last step uses \(x-Z=\int_0^x t/(1+t)\,dt\). Also \(L\) is increasing, with derivative \(2Z/(1+Z)^2\). Put \(\tau=\lambda/x^2\in(0,1]\). The identity
\[
 d=1-H\left(1-\left(\frac2Z-\frac2x\right)\right)
       -\tau(H-Z)\frac{x}{Z}
\]
shows that \(d\le1\) and that \(d\) decreases in \(x,\tau\) separately. Indeed \(2/Z-2/x\) decreases from one because \(x/\sqrt H=2\sinh(Z/2)>Z\), and \(H-Z,x/Z\) are both positive and increasing.

For \(0<x\le1/8\), the equation
\(\lambda=sv-2z\ge2(v-z)\ge z^2\) gives \(z\le1/8\). Consequently
\[
 T_a(s)\le (1+1/64)/8,\qquad (s-2)T_a(s)\le (1+1/64)/64 .
\]
For \(H\ge50\), the identity for \(d\) gives
\[
 (d+\lambda)/x\le \frac{2H}{xZ}-1+\frac{2}{1+Z}
 \le \frac{100}{49}\frac4{15}-1+\frac8{19}<0.
\]
Here \(\log 50>15/4\) follows from \(e<11/4\) by its exponential series and \(11^{15}<4^{15}50^4\). Thus \(T_a(s)<0\) on this end.

## Finite certificate

[charge.cpp](charge.cpp) covers \([1/8,49]\times[0,1]\) in \(x,\tau\) by closed boxes with shared boundaries. On a box it encloses \(\lambda=x^2\tau\) and takes \(D\) to be an upper bound on \(d\) evaluated at the lower corner. A box may be discarded if its lower price exceeds \(L\) at the upper \(x\), or if its upper price \(\Lambda\) satisfies \(\Lambda+D\le0\).

For each remaining box and a closed deficit interval \([a,b]\), take upper bounds on
\[
 G_*=G(\Lambda,a),\qquad C_*=B(\Lambda,b)+D .
\]
A nonpositive upper bound on \(G_*\) excludes all feasible points there. A nonpositive upper bound on \(C_*\) excludes all positive charges. Otherwise the program certifies the two strict comparisons
\[
 b C_* <235/1000,\qquad G_* C_* <16/100.
\]
These suffice by the monotonicities and the two product identities above. If a comparison fails, the program bisects the interval, down to width \(1/4096\) if necessary. A failure at that width triggers subdivision of the \(x,\tau\) box and a fresh check of the full deficit interval in both children. Any unresolved box causes a nonzero exit.

The native binary64 values used for subdivisions specify exact dyadic endpoints and both children use the same split point. Interval operations and logarithms are directed with MPFR at 53 bits and the two thresholds are rounded downward. The final printed bounds are rounded summaries of the positive slices. All decisions use the directed endpoints.

Run from this directory with C++17, MPFR and GMP installed.

~~~sh
set -eu
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check"; rmdir "$tmp"' EXIT
c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
    charge.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
"$tmp/check"
~~~

The local replay returned

~~~text
PASS 6446 closed boxes (712 pruned), 39584 positive slices
Largest recorded upper bounds 0.2349997427 and 0.1599993046
~~~
