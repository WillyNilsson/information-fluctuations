# A price bound for all high rows at 425

**Claim.** In a reduced saturated optimizer at \(d=425\) with a supported all-low row, every high with \(s\ge9\) has \(\lambda>3\).

Use the notation and mass bounds of [the low-row review](../low-support-review.md). For any high write \(u=U(\lambda,s)\), \(A=H+u-s=P/P'\), and \(G=A-\lambda\). If the low-row multiplier \(s_0\ge0\), the bound \(W/(1-U)\le\lambda+1\) gives \(G\le1\).

If \(s_0=-w\le0\), the origin is supported, so \(\lambda\ge e-2>.718\) by switching its zero to \(e\). The estimates in that review give
\[
 G\le\frac{(1+w)p_0}{p_0+.86\lambda/(85+\lambda)},\qquad
 p_0\le\frac{.65-.10w}{9.74+1.03w}.
\]
These estimates apply to **every** column. They use the positive-row bound \(W/(1-U)\le\lambda\), the value \(\lambda+1+w\) at the origin and the Jensen lower bound on \(P'\).

For \(\lambda\ge l\), a sufficient condition for \(G<a\) is negativity of
\[
 (1+w-a)(.65-.10w)-\frac{.86al}{85+l}(9.74+1.03w).
\]
Indeed the conclusion is immediate if \(1+w-a\le0\), and otherwise follows by inserting the mass bound. This quadratic has leading coefficient \(-.10\). For \((a,l)=(3.7,.718)\) and \((3,1.5)\) the discriminants are respectively below \(-.009\) and \(-.048\).

Now suppose \(s\ge9\), \(0<\lambda\le3\). The high branch satisfies \(H>s\), since \(2(s-1)-s\log s<0\) and \(2(H-1)-s\log H\) increases for \(H\ge s\). Thus
\[
 H_\lambda=\frac1{2-s/H}<1,\qquad
 H_s=\frac{\log H}{2-s/H}>1.
\]
The low root satisfies \(u_\lambda<0,\ u_s>0\). Hence \(G=H+u-s-\lambda\) increases with \(s\) and decreases with \(\lambda\). Testing the two branches of \(2(r-1)-9\log r=\lambda\) gives

| \(\lambda\) | \(H(9,\lambda)\) | \(u(9,\lambda)\) | \(G(9,\lambda)\) |
|---:|---:|---:|---:|
| 1.5 | \(>13.4\) | \(>.8\) | \(>3.7\) |
| 3 | \(>14.5\) | \(>.6\) | \(>3.1\) |

The first line contradicts the upper bounds when \(\lambda\le1.5\), and the second when \(1.5\le\lambda\le3\). This proves the claim without requiring that the column attain a minimum price.

The following rational check passed from the review directory.

~~~python
from fractions import Fraction as Q
import sys
sys.path.insert(0,'all-d')
from crossover import lo,hi,require
require(hi(Q('2.718'))<1 and lo(9)>2)
for a,l,bound in [('3.7','.718','-.009'),('3','1.5','-.048')]:
    a,l=Q(a),Q(l)
    r=Q('.86')*a*l/(85+l)
    b=Q('.65')-Q('.10')*(1-a)-Q('1.03')*r
    c=Q('.65')*(1-a)-Q('9.74')*r
    require(b*b+Q('.4')*c<Q(bound))
for price,H,u in [('1.5','13.4','.8'),('3','14.5','.6')]:
    price,H,u=map(Q,(price,H,u))
    require(2*(H-1)-9*lo(H)<price<2*(u-1)-9*hi(u))
print('Both price ranges passed.')
~~~
