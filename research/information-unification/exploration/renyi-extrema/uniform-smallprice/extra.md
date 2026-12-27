# Parameters forced by a nonpositive additional column

In the maximizing full independent basis use \(s_0=\sigma=2-h\),
\(s_i=2+x_i\) for \(i>0\), \(x=x_a=\min_{i>0}x_i\),
\(q=p_0/p_a,\ L=\sum_{i\ne0,a}p_i/(p_a x_i)\).
Assume \(0<h\le .75,\ h+.04<x<1\). Suppose a contact in the basis has
nonpositive price.

**Lemma.** One has \(h>.30\) and
\[
  h\sum_{i>0}p_i/x_i\le p_0
    < h(1+\gamma h)\sum_{i>0}p_i/x_i,
\]
with these choices, valid up to the endpoints on either side.

| \(h\) | \(\gamma\) |
| --- | ---: |
| \([.30,.375]\) | .38 |
| \([.375,.50]\) | .48 |
| \([.50,.625]\) | .55 |
| \([.625,.75]\) | .64 |

The [reciprocal-mass lemma](half.md) gives \(L>1/2\). The Hessian and
zero-price tests in [the extra-column argument](../uniform-double/double.md)
give
\[
     h(1/x+L)\le q\le Q:=G_{2+x}(0)/W_{2-h}(0).             \tag{1}
\]
Let \(x_*\) satisfy \(\varphi(1+x_*/2)=\varphi(1-h/2)\).

If \(x<x_*\), use \(x_*\le h+.20h^2\) and
\(G_{2+x_*}(0)/W_{2-h}(0)<1+.7h\) from
[the matched comparison](../uniform-input/twolow.md). These two
bounds are independent of the contact prices. Then \(.20h^2>.04\),
so \(h>.375\). We have \(h(1/x+L)>1+.3h\) and
\(q/(h(1/x+L))<(1+.7h)/(1+.3h)<1+.4h\), as needed.

Otherwise the extra column is weak on all ordinary indices by the
[matched-parameter test](../uniform-input/exceptional.md).
Define \(T(v)=h^2(2+v)/(\sigma v^2)\), strictly decreasing on \(v>0\).
The [weak-column lemma](../uniform-noowner/weak.md) gives
\[
       q/h< T(x)/x+\sum_{j\ne0,a}p_jT(x_j)/(p_a x_j).
                                                                    \tag{2}
\]
In particular \(x<2h/\sigma\). Hence \(h^2/(2-h)>.04\), so \(h>.26\).
For \(j\ne0,a\) the ordinary mass order in the proof of (9) of
the extra-column argument gives \(p_j/p_a\ge x^3/x_j^3\)
independently of \(L\). Thus \(x_j\ge (x^3/L)^{1/4}\).

On each interval let \(K=1+\gamma h\), including \(\gamma=0\) on
\([.26,.30]\). We rule out \(q\ge hK(1/x+L)\). In the first interval
this is the mandatory lower bound (1), so that interval is excluded.
A putative example must have \(T(x)>K\), by (2), and
\[
 \tfrac12<L\le Q/(hK)-1/x,\qquad
 C(L):=\frac{T(x)-K}{x}
       +L\left[T((x^3/L)^{1/4})-K\right]>0.
\]
At fixed \(h,x\) this last function is convex in \(L>0\). Its two
nonlinear terms are positive multiples of \(L^{3/2},L^{5/4}\).
Consequently it suffices to check \(C\le0\) at \(1/2\) and any upper
bound on \(Q/(hK)-1/x\).

[extra.cpp](extra.cpp) covers each closed interval in \(h\), with
\(h+.04\le x\le\min(1,2h/(2-h))\), by bisections. It uses upper
\(x\), lower \(h\) in \(Q\), by monotonicity of the zero-price
values, and evaluates the two convexity tests at the resulting
endpoints for \(L\). For the first term of \(C\) the lower \(x\)
gives an upper bound whenever \(T(x)>K\). For each second term
a native estimate \(v>0\) is accepted only after checking
\(Lv^4<x^3\) even at the lower \(x\). The remaining operations
use [the scalar enclosure rules](smallprice.md).

Run from this directory with C++17, pkg-config, MPFR and GMP.

~~~sh
sh extra.sh
sh extra.sh --mpfr
~~~

The [default log](extra.log) and [full MPFR log](extra-mpfr.log)
each record 671 certified leaves. This is a written proof with
interval checks outside Lean.
