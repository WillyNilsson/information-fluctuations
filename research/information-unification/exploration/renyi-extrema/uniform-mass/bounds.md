# Five signed mass bounds from the finite potentials

Suppose \(70\le k=d-2\le219\), and a reduced saturated optimizer
uses \(k+1\) columns and has an all-low row of mass \(p_0\) at
multiplier \(s_0<2\). Use \(K\) and the notation of the
[finite high-pair proof](../uniform-high/finite.md). In particular
\(K\) is the downward bound on the relaxed slope. Put
\(D_0=C+\eta K\). We obtain
\[
 p_0\le \begin{cases}
 (C+s_0)/(D_0-\eta s_0)&0\le s_0<2,\\
 (C-.10w)/(D_0+(.90+\eta)w)&s_0=-w<0 .
 \end{cases} \tag{1}
\]
Here are the constants and two consequences, with \(E=p_0(2-s_0)\).

| \(k\) | \(\eta\) | \(C\) | \(D_0>\) | \(E<\) |
|---|---:|---:|---:|---:|
| 70–99 | .201 | .395 | 3.742 | .401 |
| 100–126 | .190 | .250 | 4.401 | .300 |
| 127–172 | .170 | .290 | 4.764 | .284 |
| 173–184 | .158 | .330 | 5.645 | .247 |
| 185–219 | .151 | .370 | 5.731 | .251 |

These are necessary conditions. To exclude this type of optimizer
requires a further argument. For \(k\ge173\) they imply (1) of
[the centered exclusion](../uniform-bridge/bridge.md). For
\(127\le k\le172\) they imply the version with 5.80 in place of
6.15. [consequences.py](consequences.py) checks the two implications
and the table using rational arithmetic. The tests compare quadratics
on \(0\le s_0\le2\) and \(0\le w\le10C\), the latter range being
forced by (1).

## Proof

The [support reduction](../support-audit.md) leaves one high in
each column with \(s>2\). Use the same functions \(P,\beta\),
initial shift and count as in the finite high-pair proof. Here
\(\rho=.90\), and only high rows are used as first arguments.
The denominator in the count uses **all** rows. We retain the
strict ordered comparison (1) of that proof for high partners \(t\ge2\).
At an actual all-low partner, use instead
\[
 R_s(t)=2f-s+\alpha(K-t)-d_s J_t
 \ge \eta(s-K)-C-.90(-t)_+,\qquad t=s_0. \tag{2}
\]
The tangent bound gives
\[
 K\ge\bar s+\left(\sum_{i\ne0}p_i\alpha_i\right)(\bar s-K)
          +p_0\left(-s_0+\sum_{i\ne0}p_iR_{s_i}(s_0)\right),
\]
since the antisymmetric function cancels on high pairs.
Now \(\bar s\ge K,\ \sum_{i\ne0}p_i(s_i-K)\ge p_0(K-s_0)\).
Substitute (2) to get (1).

The [checker](floors.cpp) uses the finite high-pair comparison
with the following changes. It tests high first arguments starting
at two. On the nonnegative partner grid each point below two gets
the new target and each point above two gets the old target.
The point two is tested twice, once with each prescription.
At a new partner knot, in terms of \(a=\alpha-\beta(s)\), the
required expression is
\[
 2f-s+C+\eta(K-s)+(\beta(s)+a)(K-t)-d_sJ_t>0.
\]
It is affine in exactly the terms needed for the original interpolation
in multiplier, partner and price. All other enclosures and the
coefficient intersection test are unchanged. In the tiny-price case
one uses the new test from the first mesh point near 1.97 through two.
For \(s_0\le0\), the saturated origin makes every high at least \(e\)
and forces \(\lambda\ge e-2\), by switching an origin entry to \(e\)
at equal cost. Hence zero is retained in the partner grid. The check
\(d_s\le\alpha+.90\) covers all negative arguments from that intercept.

For \(s\ge M\) the proof on the infinite ray in the finite high-pair
argument gives \(2f-s-d_sJ_0>v_*s\) with \(v_*>\eta\) checked.
For \(s\le M,\lambda\ge262144\), the large-price proof gives
\(2f-s-d_sJ_0>f-s\ge(\theta+b_*)M+5>\eta s\).
In both cases \(\alpha\ge0,\ K>2,\ d_s\le.90\), so the new target
also holds on the unbounded ends.

## Replay

The input tables and all interpolation and rounding assumptions are
those of [the finite proof](../uniform-high/finite.md). From this
directory run

~~~sh
sh replay.sh > replay.log
python3 -B consequences.py
sh replay.sh --mpfr > mpfr.log
~~~

The optional last command replaces elementary interval arithmetic by
directed MPFR arithmetic. The [default log](replay.log) covers each
integer independently. This is a written numerical proof outside Lean.
