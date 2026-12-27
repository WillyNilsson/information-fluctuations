# Explicit extension to $10\le L\le15$

Use [shell.md](shell.md) with $h_0=3$, replacing $\epsilon$ by $.0001$. In this note the auxiliary shift $h$ of that file is **not** used. We show the same claim in this range. Besides the references below we assume the stated inputs from that file, in particular the support reduction, the profile theorem and the shifted comparison.

## Existence and signs

For a contender reaching $B$ we have $2+E(G-2F)\ge B-\epsilon$, so every column has gain $a_j E[(r_j-1)^2-2\phi(r_j)]>.6/L-\epsilon>.5/L$ by [deletion](../../uniform/shifted.tex). As $a_j\to\infty$ the positive part of this gain vanishes uniformly since $a_j\phi(r_j)\le1$ and $(r-1)^2/\phi(r)\to2$ at one. Thus compactness, support, the multipliers and the identities of the first section of shell.md apply verbatim.

Every column has a high of positive multiplier by the sign calculation of [the profile theorem](../../uniform/classification.tex) using balance and scale stationarity. At a nonpositive high $H$ one must have $H\ge e$ by the switch, and all its other entries are zero. Since $s\le0<3$, its cost equals $1-\epsilon$ and $\sum a_j\le1-\epsilon$. It follows that all other highs in this case satisfy $H\ge e$ as well. This gives the same hypotheses as in the saturation proof, including the switch testing possible repeats. Assume henceforth that some row has positive slack, and abbreviate $\delta_i=1-F_i$.

## All-low row

Suppose an all-low row is present with multiplier $s_0$. As in shell.md, necessarily $s_0\le3$ and all columns have single highs. Each $F_i\ge F_0$, because either $s_0<3$ and $F_0=1-\epsilon$, or $s_0=3$ and the strict high-branch derivative test in shell.md gives $s_i>3$ on each high. Write $\lambda$ for the column price, $H$ for its high at multiplier $s>0$ and $a$ for its scale.

The following version of [the support argument](../../support-audit.md) controls the effect of the shell. Write $c_0=\max(s_0,0)$ and
$$ Q(t)=t-3-V+\sum a_j W(\lambda_j,t),\qquad Q'(t)=1-\sum a_j\phi(U(\lambda_j,t)). $$
At $c_0$ these are $(c_0-3)\delta_0,\delta_0$ by low contact and affinity on the negative ray. At $s$ put
$$Z=\log H,\quad u=U(\lambda,s),\quad v=-\log u,\quad X=H-u,\quad A=H+u-s,\quad D=Z-1+2u/s.$$
Then $Q(s)=aXA+(s-3)\delta_i$ and $Q'(s)=aXD+\delta_i$, since $\phi(H)-\phi(u)=XD>0$ by the equal-cost switch as in the support argument. If $s\le c_0$ then $s\le3$ and necessarily $s<3$ by the preceding case split, so $\delta_i=\delta_0$ contradicts convexity. Consequently
$$
 aXA=\int_{c_0}^s(s-t)Q''(t)\,dt+(s-3)(\delta_0-\delta_i),\qquad
 aXD=\int_{c_0}^s Q''(t)\,dt+(\delta_0-\delta_i).
$$
Hence $sD-A>0$, implying $Hu>1$ and $s>(H-1/H)/Z>2$.

At the high of least price, the ratio of the two integrals is at most $(s-u)/(1+v)$ as proved in the support argument. The extra atom therefore gives
$$
 A(1+v)-D(s-u)=H(\lambda+2-s)/s
 \le (s-3)_+\epsilon(1+v)/(aX).
$$
For $H\ge12$, the column gain gives $a p_i(H-1)^2>.5/L$, so $aH>.5/L$ by $p_iH\le1$. Since $s<H$, $X>.9H$ and $sv=\lambda+2-2u$, it follows that
$$ \lambda+2-s\le (2.23L\epsilon)(s+\lambda+2),\qquad
   \lambda+2\le 1.007s. $$

We can now exclude $s_0\ge2$. The support comparison after subtracting $s_0$ times cost holds unchanged since $(3-s_0)(F_i-F_0)\ge0$. Every multiplier is then at least two, so $A\le\lambda$ and the small-high exclusion through $H=12$ in the support argument applies. At the least price we then have $H>12$ and
$$ s\ge(H+u+2)/2.007,\qquad s(Z-1)\le H-u-2. $$
This contradicts $\log H>3.007-8.028/(H+2)$, true at 12 and increasing in margin thereafter.

With $s_0<2$ the same comparison at $\max(0,s_0)$ gives $\lambda\le H-2$ at every $H\ge e$, as in Section 3 of [the endpoint proof](../../low/endpoint.tex). We now apply [the middle comparison](../../uniform-low/middle.md). Its proof uses the least-price bound only at $m=0$. The other change is that, for $E=p_0(2-s_0)$,
$$ \bar s\ge B-\epsilon E_{\rm law}(3-s)_+\ge B-\epsilon(1+E). $$
In that file's notation this implies $v\ge b+.4985/L+.9999E-\sum_Wp_ix_i$ and still $P-(W_2-b\bar D)\le E$ by retaining the coefficient of $\bar D$ in the displayed difference there. Explicitly that difference is
$$
 E D_{s_0}-(\bar s-2-b+E)\bar D+\sum_{j\in W}p_jx_j(\bar D-D_{s_j})\le E,
$$
as $\bar s-2-b+E>0$. Thus (3) becomes
$$ (m-1)c+.4985/L+.0299E+\mathcal D\le\sum_W p_i x_i.$$
For $m=0$, $H_a>68,\ Z>4.2$, and the least-price bound gives
$$ A_a-\lambda_a\ge 2+H_a(Z-3.007)/(Z+1.007)>16.$$
Using $P'_a>.5(Z-1)/L$ we have $.0299 E>.0299(16)(.5)(3.2)/L>.5015/L$, a contradiction. For $m\ge1$ small $Q$ would give $.4985+2.5(LQ)^2\le.886LQ+.14$, impossible, and large $Q$ would give $.42(1.10)^2<.5015$, also impossible. This excludes every all-low row.


## Ordered count when all rows have highs

Use [the comparison for $10\le L\le15$](../../uniform-high/ten.md), with two minor modifications giving quantitative slack. Its notation applies in this section.

* On negative first rows leave the formulas unchanged. The discriminant at $t>B$ still works with $.44$ in place of $.45$ in the term $.45(1-h)$, since $(.44+.09L)^2<4(.44)(.45)B/L$ at $L=10$ and the right side grows faster thereafter. Thus the loss bounds in that file leave at least $.015+.009w$ for $s=-w<0$ throughout.
* On $0\le s<B/L^2$, use $.328w$ instead of $w/3$ as the available intercept throughout the proof of (3), keeping $w=s+.14$, $f=2w/3$. This leaves $(1/3-.328)w$. For $x\ge40000$, $8(970)(15.001)/(9\cdot40000)<.328$ suffices. For the other cases [check-low.cpp](check-low.cpp) verifies (3) and the alternate direct test with the reduced intercept, using the original interval code and retaining $1/3$ in the price domain. The loss is at most $.328w$ if $\alpha=0$ by the direct test; otherwise use $\alpha=(D_0-.328w)/(B-\tau)$.
* All $\alpha$ lie in $[0,1]$. At small nonnegative rows this follows from $(\alpha B)^2<1.8 B(.328w)/L$ in the discriminant argument when $\alpha>0$. At larger rows outside the center with $j=0$ use (8), with $Sm\le1$ and $m/L\le.561$ in the first case. With $j=30,\ S\le1$ the bound $\delta<34/B$ suffices since $Y\ge cb(b-1)>.04$ from $b>.154L$. With the increased shift $Y=1/.99$, (4) at $h=0$ gives $\delta<1$. In the center use the bounds $Q\le.005$ and $Y\ge.86L$. The remaining cases are immediate.

As in shell.md the ordered estimate now gives
$$ B\ge\bar s + E\alpha\,(\bar s-B)+.00021 E(3-s)_+ . $$
Indeed $(1/3-.328)(.14)>.00063$. At $s=3$ there is still strict slack. Thus the estimate forces $s>3$ throughout and therefore saturation, concluding the argument.

## Transfer

The proof of [transfer.md](transfer.md) works with the following constants for $10\le L\le15$:
$$ a=11L^2,\quad z=1/3+\sqrt{1/9+2a},\qquad C\le C_2=\frac{.00019}{z^2+.00019a}. $$
For completeness, after deleting two outputs use shift **two** to find $n$ columns of gain $v_j>.3/L$. On such a column put $x=\max r_j-1$. Then by the Taylor bound in transfer.md
$$ v_j\le (2x/3)c_j,\qquad x>.45/L,\qquad
 \frac{a_j}{c_j}\le \frac{2+2x/3}{x^2}\frac{2xL}{.9}\le11 L^2 . $$
Thus $\sum_{\rm selected} a_j\le a$ as needed, and on the remaining output $|r_0-1|\le .00019/z<.001$. Its cost is at most $.00019/1.99<\epsilon$, and its moment excess is bounded by three times this cost. The shell theorem and the equality argument finish the proof. This explicit interval is very short, and estimates above $C_2$ in these dimensions remain open.

## Replay of the modified inequality

From this directory with MPFR and GMP installed,
~~~sh
c++ -O2 -std=c++17 -ffp-contract=off -fno-fast-math check-low.cpp \
  $(pkg-config --cflags --libs mpfr gmp) -o /tmp/square9-check-low
/tmp/square9-check-low
~~~
The directed run returned 5,133 boxes through $H=11$ and 8,441 in total. The original component checks are separate dependencies.
