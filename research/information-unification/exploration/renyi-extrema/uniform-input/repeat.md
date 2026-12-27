# Upper bounds for the exceptional mass, including repeated owners

Take a maximizing law in the unlimited-output cone with an independent ordinary basis of \(d\ge3\) columns and one exceptional multiplier \(s_0=\sigma\) below two, as in [the exceptional-row note](exceptional.md). All scales and input masses are positive. Put \(x_i=s_i-2>0\) for \(i>0\).

**Theorem.** Every ordinary row has a positive-price strong high. Moreover
\[
              p_0 < \sum_{i>0}\frac{2p_i}{x_i+k}             \tag{1}
\]
holds with each applicable coefficient below.

| Lower bound on \(\sigma\) | \(k\) |
| --- | --- |
| 1.25 | .0625 |
| 1.28125 | .1875 |
| 1.3125 | .3125 |
| 1.375 | .5 |
| 1.5 | .75 |
| 1.625 | .9375 |
| 1.75 | 1.25 |
| 1.8 | 1.375 |
| 1.85 | 1.5 |
| 1.875 | 1.6 |
| 1.9 | 1.6875 |
| 1.9375 | 1.75 |
| 1.95 | 1.8 |
| 1.96875 | 1.875 |
| 1.98 | 1.9 |
| 1.984375 | 1.9375 |

The first assertion applies throughout \(0\le\sigma<2\) by [the nonpositive-price test](nonpositive.md). Each estimate in (1) follows from the applicable bounds in [the mass calculation](clips.md) when there is a nonpositive column or an exceptional high.

It remains to consider a basis with every price positive and the exceptional row on the low branch throughout. Each ordinary row then owns one column except for a repeated owner \(i\). Assume (1) fails. We rule out repetition.

## 1. Contact conditions

Keep \(s=s_i=2+x\) fixed. For any positive price \(\lambda\), write \(H=1+r>1\) for the high on row \(i\), \(U=1-z=e^{-v}\) for the exceptional low, and \(L=\log H\). Thus
\[
  s=(2r-\lambda)/L,\qquad \sigma=(2z+\lambda)/v.
\]
Write \(z_j=1-U_j\) for other low deficits at their own multipliers. As in [the contact test](contacts.md), put
\[
 G=r(r-x)-\lambda,\qquad W=\lambda+(2-\sigma)z-z^2,\qquad
 W_j=\lambda-x_j z_j-z_j^2.
\]
These are the negative priced value at the high and the priced values at the lows, respectively. Their derivatives are \(r,z,z_j\). With \(\beta=p_0/p_i, q_j=p_j/p_i\), both prices of the repeated owner have
\[
                 G=\beta W+\sum_{j\ne0,i} q_j W_j,
       \qquad r=\beta z+\sum_{j\ne0,i} q_j z_j.              \tag{2}
\]
At each contact
\[
 s\psi(r)=G/r-\lambda/2\le W/z-\lambda/2=\sigma\psi(-z),\quad
 \beta\le\min\{r/z, r s\psi(r)/(z\sigma\psi(-z))\}.           \tag{3}
\]
Indeed the low quotient decreases with multiplier by [the quotient proof](../uniform-low/strict-charge.md) and \(W_j/z_j>\lambda/2\). Here \(\psi\) is the function of (2) in the mass calculation.

For \(w_i=2/(x+k)\) and \(M=\lambda+(k-\lambda/2)_+^2/4\), failure of (1) implies
\[
         \beta\ge w_i,\qquad
         \beta\ge \frac{2r+w_i M}{2z+M}.                    \tag{4}
\]
Indeed \((x_j+k) z_j\le (\lambda+2z_j)(1-z_j/2)-(2-k)z_j\le M\) by the logarithmic mean inequality. Substitute in the second identity of (2).

## 2. A comparison at the lower price

The function \(\psi(y)\) increases with \(|\log(1+y)|\), by the hyperbolic formula in the mass calculation. Hence \(v>L\) by (3). Also \(x<r\) since \(\lambda>0\) and \(\log(1+r)>2r/(2+r)\). Therefore
\[
                 2/H<2z/r\le x+k< H-1+k                      \tag{4a}
\]
by (3) and (4). In particular \(H>1.015625\) at both prices and throughout the interval between them. The outer inequality of (4a) also holds throughout that interval by monotonicity.

Define
\[
 C(\lambda)=r^2-\lambda r-\sigma\varphi(H)-W
           =(H-U)^2-\sigma[H\log(H/U)-H+U].
\]
At least one price of the repeated owner has \(C\ge0\). Indeed subtract \(\sigma\) times unit cost in the common row value (3) of the exceptional-row note. In every column owned by another ordinary row the repeated owner's low entry attains less than the exceptional low maximum. The latter is the unique maximum on \([0,1]\), since the derivative at one is negative, the derivative at zero is positive infinite and the derivative is convex with a single zero in this interval.

In fact the **lower** price must satisfy \(C\ge0\). At a zero of \(C\) put \(w=L+v\),
\[
 g(w)=\frac{(1-e^{-w})^2}{w-1+e^{-w}},
 \quad \Phi(w)=2-\frac{w(1-e^{-w})}{w-1+e^{-w}}.
\]
Then \(\sigma=H g(w)\). Differentiating gives
\[
 C'=\frac{s(H-U)/H-\sigma\log(H/U)}{2-s/H}.
\]
If this is nonnegative, the zero equation gives \(s\ge\sigma+H-U\). The two stationary equations now give \(L\le\Phi(w)\). But \(g\) decreases, \(\Phi\) increases and \(\Phi<1\). Differentiate and use \(\sinh w>w\) and \(2\sinh(w/2)>w\). Thus \(H<e\), so \(w<3.125\) by \(e g(3.125)<1.25\). The short **crossing** test in [repeat.cpp](repeat.cpp) rules out \(0<w\le3.125\) separately for each pair of lower threshold \(\sigma_*\) and coefficient \(k\). On \([a,b]\) we have \(H\le B=\exp(\Phi(b))\). The test verifies either \(2/B>B-1+k\) contrary to (4a), or \(a>0\) and \(B g(a)<\sigma_*\). A zero there can only be crossed downwards, as claimed.

## 3. The curvature criterion

The rest of the proof concerns the lower price \(\lambda\). The scalar test below proves
\[
 \begin{split}
 \varphi(s/2)&>\varphi(\sigma/2),\\
  2T&<\min\left(\frac12,
     \frac{H}{2H-s}-\beta\frac U{\sigma-2U}\right),\qquad
 T=\frac{\lambda r-G-\beta(\lambda z-W)}{\lambda^2}.         \tag{5}
 \end{split}
\]
These imply uniqueness to the right of this price. Indeed, for \(t=s/2\), \(u=\sigma/2\), the ratio
\[
                  \frac{U/(\sigma-2U)}{H/(2H-s)-1/2}
\]
decreases with price. Its logarithmic derivative is \(H/[2(H-t)^2]-u/[2(u-U)^2]\). To prove negativity let \(R=H/t>1,\ y=U/u<1,\ D(a)=a-1-\log a\). We have \(tD(R)>uD(y)\) by (5) and the stationary equations. Consequently
\[
 \frac{(H-t)^2}{H}\ \ge\ t(\log R)^2\ >\ u(1-y)^2.
\]
For the strict step, if \(\log R\ge1\) it is immediate. Otherwise expand the two series for \(D(R)\) in \(\log R\) and \(D(y)\) in \(1-y\). If \(\sqrt{t}\log R\le\sqrt u(1-y)\), termwise \(t(\log R)^n/n!\le u(1-y)^n/n\) for \(n\ge2\), contradicting the strict inequality of \(D\) values.

It follows that \(G''-\beta W''\) stays above \(2T\) to the right of \(\lambda\). Indeed \(G''-1/2>0\) is decreasing, so \((G''-1/2)(1-\beta W''/(G''-1/2))\) stays above or equal to the lesser of zero and its initial value. But \(\sum q_j W_j''\) starts strictly below \(2T\) and decreases, since (2) gives
\[
 T = \sum q_j \int_0^1 a W_j''(a\lambda)\,da
\]
and each \(W_j''=U_j/(s_j-2U_j)\) decreases strictly. Thus the difference in the first equation of (2) has positive second derivative thereafter, ruling out a second contact. Identical prices give identical columns and violate independence.

## 4. Scalar verification

We test (5) assuming (3), (4), \(C\ge0\), and the ranges above. For the second test
\[
 \lambda^2(T-1/4)=A-\beta B,\quad
 A=s[r-L-sL^2/4],\quad B=\sigma(z-Uv)-z^2.                    \tag{6}
\]
First take \(H\ge55\). As \(W\ge\lambda+1-\sigma\) by testing at zero,
\[
  \lambda\le H-2-\sigma(L-1),\qquad s\ge\sigma+(H-\sigma)/L.
\]
So \(s>H/L>13\) and \(A<0\). Also \(G/r\le W/z<\lambda+1\) by the formula for the low quotient, giving \(\lambda> r/2\) since \(x<2r/L-2\). Thus \(U<e^{-r/4}\), \(v<H\), \(B>0\), and
\[
 \beta\frac U{\sigma-2U}\le 2r e^{-r/4}
   <\frac1{4\log H}<\frac{H}{2H-s}-\frac12 .
\]
The exponential bounds follow by testing at 55 and monotonicity of \(r e^{-r/4}\log(1+r)\) and \((2+r)e^{-r/4}\) on \(r\ge54\). This proves (5) on the ray.

For the compact range \(1.015625\le H\le55\), the same ceiling on \(\lambda\) gives \(\lambda\le60\) and \(v\le48\) using \(\sigma\ge1.25\) and \(\sigma\le2\). The bound on \(v\) from Section 2 gives \(v>.015\). The program [repeat.cpp](repeat.cpp) starts with \(.015625\le r\le54\), \(.0146484375\le v\le48\), \(0\le\lambda\le60\). It uses the interval arithmetic and residual conventions of [the relaxed proof](../uniform-small/relaxation.md), with MPFR log and exp, and caches some enclosed values at recurring endpoints.

* \(C\ge0\) gives \(\sigma\le H g(L+v)\), maximized at largest \(H\) and smallest \(v\). Indeed \(g+g'>0\) by \(w>2\tanh(w/2)\).
* At fixed price both \(s\) and its zero-price upper bound increase with \(r\). The function \(\psi\) increases on each ray away from zero by (2) of the mass calculation and its series proof. With \(p=\psi(r)/L,\ q_z=\psi(-z)/v\), (3) gives \(\lambda\ge(2rp-2zq_z)/(p+q_z)\). The remaining tests (3)–(4) are direct.
* For \(s\ge4\) the first inequality of (5) is automatic, since \(\varphi(2)>\varphi(.625)\). Otherwise the proof evaluates the two costs at the respective lower multiplier endpoints.
* For (6) only an upper bound on the bracket in \(A\) is needed. When \(2r-2L\ge\lambda\) even at the smallest \(r\) and largest price, use this corner for the upper bound. Indeed \(r-L-(2r-\lambda)L/4\) decreases in \(r\) there, its derivative being \((\lambda-2\varphi(H))/(4H)\), and \(\varphi(H)>r-L\) by the logarithmic mean inequality. The curvature denominator bounds use \(2H-s>r\) and \(\sigma-2U\ge2[1-(1+v)e^{-v}]/v\).
* A box succeeds only by excluding all possible contacts or by proving (5). Inconclusive boxes are bisected with shared boundaries. Intersecting the price interval before bisecting discards only impossible points. The depth limit raises an error if reached.

Run from this directory with C++17, MPFR and GMP. The [default log](repeat.log) covers all 16 lower endpoints and coefficient choices. The program expands each lower threshold down by one binary64 step and each coefficient upward by one step, covering the rational decimals in the table.

~~~sh
tmp=$(mktemp -d)
c++ -O3 -std=c++17 -ffp-contract=off -Wall -Wextra repeat.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/repeat"
"$tmp/repeat"
python3 -B clips.py
python3 -B low-check.py
~~~
