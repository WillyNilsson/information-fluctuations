# An explicit shell at the 425-symbol endpoint

Set $k=423$, $n=k+1=424$, $B=(k-1/k)/\log k$ and $b=B-2$. For a finite probability law on nonnegative rows $r$ with $\mathbb E r_j=1$, and nonnegative scales $a_j$, put
$$
 \phi(t)=t\log t-t+1,\quad F=\sum_j a_j\phi(r_j),\quad G=\sum_j a_j(r_j-1)^2 .
$$
Here and below $0\log0=0$. In the notation of [the profile theorem](../../uniform/classification.tex) the following two bounds hold.

**Sublevel.** With at most 423 columns and $F\le1$ row by row,
$$ h+\mathbb E(G-h F)< B-.000019,\qquad 2\le h\le2.00002 .\tag{1}$$
Indeed $2+\mathbb E(G-2F)\le E_{423}\le69.947307100<B-.000039$, and the change is $(h-2)\mathbb E(1-F)\le h-2$. This uses [the exact relaxation theorem](../../extreme/reduction.tex) and the [upper endpoint](../../uniform-small/all.log). One can also use $69.94730712$ here.

**Shell.** With at most 424 columns, take $h_0=12$, $\epsilon=5\cdot10^{-8}$. Then
$$ 1-\epsilon\le F\le1\quad\text{on every row}\quad\Longrightarrow\quad
 h_0+\mathbb E(G-h_0 F)\le B. \tag{2}$$
Equality requires the 424 permutations of $(423,1/423,\ldots,1/423)$ at equal mass and scales $1/(422\log423)$, up to splitting identical rows. Combining (2) with the [two-output transfer](two-output.md) gives the unrestricted exact line for $d=425$ and $0<C\le5\cdot10^{-10}$ nats.

The shell proof below modifies the existing saturated [endpoint proof](../../low/endpoint.tex). In particular $h_0$ need not be allowed by (1). We delete at shift two, paying only $10\epsilon$ for the difference between the two shifts on a shell contender. Choosing the shell shift above the multiplier of the least-price high will ensure that this high and the low row have exactly equal costs.

## 1. Support and the signed estimate

Assume a contender in (2) reaches $B$. Each column must have gain
$$ v_j=a_j\mathbb E[(r_j-1)^2-2\phi(r_j)]>.000039-10\epsilon>.000038 \tag{3}$$
by deleting just that column. In particular there are 424 genuine columns. The compactness and multiplier arguments in [shell.md](shell.md), first section, and [the multiplier audit](../../low4/audit.md) apply. Here the positive gain vanishes as the scale tends to infinity since $a_j\phi(r_j)\le1$ and the squared-deviation to entropy ratio tends uniformly to two in this limit.

Work on a maximizing vertex with at most 425 rows. Use the shell multiplier $s_i$, signs and equations in shell.md, and write $\delta_i=1-F_i$. At $\delta_i>0$ we have $s_i\le12$ and at $s_i<12$ we have $\delta_i=\epsilon$. By stationarity and comparison with $B$,
$$
 B-\bar s\le\epsilon\mathbb E(12-s)_+,\qquad
 \bar s=\mathbb E G+\mathbb E[s\delta]\le424^2/\phi(425)+12\epsilon<83.7 .\tag{4}
$$
For the upper bound apply [the concavity argument](../../unequal/small.md) to the row maximum including one, using $F\le1$.

Every row has at most one high $H>1$. Every column has a high of positive multiplier by [the strict price argument](../../low4/audit.md). On a negative-multiplier high row all its other entries are zero, its high is at least $e$ by the switch and its cost is $1-\epsilon$. Thus $\sum a_j\le1-\epsilon$ and all other highs also have $H\ge e$ by their costs. Each other column price is at least $e-2$ by switching the zero on that row to $e$. Its own column price exceeds $2(H-1)$. These statements provide the hypotheses of [the signed comparison](../../extreme/reduction.tex), including the repeated-column case. With a supported all-low origin the same bounds on highs and prices follow from the origin's cost and its zeros.

Use the signed proof's residual $R_s(t)$ and coefficients $.13\le\alpha\le.27$. For nonnegative high-row multipliers the sum $R_s(t)+R_t(s)$ is nonnegative, and if $\min(s,t)<12$ it is at least $2.8\cdot10^{-6}$. The finite checks for this latter statement are described below. The unbounded tail estimates in that proof have larger margin whenever the other argument is below 12. For a negative high $s=-w$ paired with a nonnegative high, [the negative-axis estimate](../../negative-axis.md) gives a sum above $.005+.009w$. For its self-pair use $R_s(s)\ge .94+w+.13(B+w)-.47^2(2/e)/(B/424)>1+w$. Thus on the full high support,
$$
 R_s(t)+R_t(s)\ \ge\ 2\cdot10^{-7}(12-s)_+ .
$$
In the absence of an all-low row the square-remainder identity of the signed proof therefore gives
$$
 B\ge\bar s+\bar\alpha(\bar s-B)+10^{-7}\mathbb E(12-s)_+.
$$
Since $1.27\epsilon<10^{-7}$, (4) forces $s\ge12$ everywhere. Then $\bar s\ge B$ and equality in the original signed comparison forces every row to be central. At $s=B>12$ the cost is one. Balance and costs give the stated classification after merging duplicates.

## 2. First restrictions if an all-low row occurs

There is then one high per column. Denote the low multiplier by $s_0$ and its mass by $p_0$. As in shell.md, $s_0>12$ implies saturation everywhere, already excluded by the original endpoint theorem. If $s_0=12$ the same comparison of priced values at multiplier 12 forces $s_i>12$ on every high. Thus in either case that remains, $\delta_i\le\delta_0$ on all highs.

For a high at price $\lambda>0$ put
$$
 Z=\log H,\quad s=s_i,\quad u=U(\lambda,s),\quad v=-\log u,\quad
 X=H-u,\quad A=H+u-s,\quad D=Z-1+2u/s ,
$$
using the low root $U$ of [the support argument](../../support-audit.md). Write $W(\lambda,t)$ for the priced low maximum there and set
$$
 Q(t)=t-12-\mathbb E(G-12F)+\sum_j a_jW(\lambda_j,t),\qquad c_0=\max(s_0,0).
$$
Low contact gives $Q(c_0)=(c_0-12)\delta_0$, $Q'(c_0)=\delta_0$, including an origin by affinity on the negative axis. At a high of scale $a$ we have
$$
 Q(s)=aXA+(s-12)\delta_i,\qquad Q'(s)=aXD+\delta_i .
$$
Here $XD=\phi(H)-\phi(u)>0$ by the original cost-mate test. If $s\le c_0$ then $s<12$ and $\delta_i=\delta_0$, contrary to convexity. Hence
$$
\begin{aligned}
 aXA&=\int_{c_0}^s(s-t)Q''(t)\,dt+(s-12)(\delta_0-\delta_i),\\
 aXD&=\int_{c_0}^s Q''(t)\,dt+(\delta_0-\delta_i).
\end{aligned}\tag{5}
$$
In particular $sD-A>0$ and $s>(H-1/H)/Z>2$. At the least-price column, called $a$ as an index, apply the minimum-price lemma of the support argument to the integrals in (5). Their ratio is at most $(s-u)/(1+v)$. Using the identity $A(1+v)-D(s-u)=H(\lambda+2-s)/s$ gives
$$
 \lambda+2-s\le\frac{\epsilon(s-12)_+(s+\lambda+2)}{H a X}. \tag{6}
$$
In the denominator $a$ still denotes the scale. By (3), $a p_i(H-1)^2>.000038$ and $p_iH\le1$, hence $a X>.000038$. For $s>12$ we have $H>s$ by the entry equation. Consequently $\lambda+2\le1.003s$, with the exact $\lambda+2\le s$ whenever $s\le12$.

If $s_0\ge2$ then $A=P/P'\le\lambda$ and the small-high exclusion through $H=12$ in the support argument applies. The comparison at $s_0$ still has the required sign because $(12-s_0)(F_i-F_0)\ge0$. At the least price we then have $H>12$ and
$$ s\ge(H+u+2)/2.003,\qquad s(Z-1)\le H-u-2 .$$
These contradict $\log H>3.003-8.012/(H+2)$, true at 12 and increasing in margin thereafter. We have proved $s_0<2$.

## 3. Restoring the exact mass and price bounds

Write $q=1-p_0$ temporarily, and $w=(-s_0)_+$. The proof of [the low-mass bounds](../../low-support-review.md) uses the signed count on high rows, retaining the low row in every denominator. Define
$$
 D_0=.65+.13B>9.74,\qquad
 Z_0=
 \begin{cases}
 .10w-.65+p_0(D_0+1.03w),&s_0\le0,\\
 -.65-1.27s_0+p_0(D_0+.14s_0),&s_0>0 .
 \end{cases}
$$
The positive-high intercept floor actually gains $.52$ when $s_i<12$, by the floor test in [signed.cpp](../../extreme/signed.cpp). Write $m=\sum_{i\ne0,\ s_i<12}p_i$. Keeping both that gain and the high-pair margins yields
$$
 0\ge(1+\alpha_H+.13p_0)(\bar s-B)
        +p_0(Z_0+.52m)+1.4\cdot10^{-6}q m , \tag{7}
$$
where $\alpha_H=\sum_{i\ne0}p_i\alpha_i$. The extra $.13p_0$ comes from retaining the exact sum $\sum_{i\ne0}p_i(B-s_i)=-p_0(B-s_0)-(\bar s-B)$.

First $p_0<1/2$ by (4) and (7), since otherwise $Z_0>1.67+.1w$ and $B-\bar s\le\epsilon(12+p_0w)$. Then $q>1/2$ and the last term of (7) pays more than $1.27\epsilon(10m)$ when $m>0$. By (4) this leaves
$$ Z_0+.52m\le1.27\epsilon(12-s_0). \tag{8}$$
In particular
$$
 p_0\le
 \begin{cases}
 (.650001-.099999w)/(9.74+1.03w),&s_0\le0,\\
 (.650001+1.27s_0)/(9.74+.14s_0),&s_0>0.
 \end{cases}
$$
These give $w<6.501$, $p_0<.32$, $p_0(2-s_0)<.21$, and $p_0<.067$ for the origin. For the origin the four quadratic tests of [range.md](../../low/range.md) and the low-mass note remain strict with these slightly weaker numerators. The Jensen denominator there is still valid by (4), $p_0w<.21$ and $q^2>.86$ in this case. For $s_0\ge0$ use $A-\lambda\le1$ directly.

At the least price these bounds force $H_a<18$. Indeed (6) gives $u>e^{-1.003}>.366$ and $s\ge2H/(Z+1.003)$. For $H\ge18$ this yields
$$ A-\lambda\ge H(Z-3.003)/(Z+1.003)+2+.366>1.8.$$
This excludes $\lambda\ge4$. For $\lambda<4$ the stronger bound $H-(2H-6)/Z-4+.366>3.9$ excludes the rest. Both bounds increase from $18$.

Consequently $s_a<34/\log18<12$. Equation (6) now gives **the exact minimum-price ceiling** $\lambda_a\le s_a-2$, and the two costs $F_a,F_0$ both equal $1-\epsilon$. From (3) and $(H-1)^2/\phi(H)\le2+2(H-1)/3$,
$$ m\ge p_a>.000038/(2+34/3). $$
Thus $.52m>1.27\epsilon(12+6.501)$ and (8) yields $Z_0\le0$. This recovers the original mass bounds with $9.74$ in the denominator, including $w<6.5$. The original least-price charge calculation now applies. Its equal-cost comparison uses precisely rows $a,0$, and the remaining switch and low-root comparisons use (5), the minimum-price ceiling and the fact that $F_i\ge F_0$.

## 4. Paying for the perturbed mean

Use the notation of Sections 2–5 of [the endpoint proof](../../low/endpoint.tex), including $M,J,N,\delta,v,\pi,G,I,D,D_*$ there. Only in this part $G$ denotes the averaged correction, not the row reward. Let
$$
 \eta=11\epsilon,\quad e_*=\bar s-B+\eta\ge0,
 \qquad v=b+e_*-\delta-\eta ,
$$
using (4), $s_i>2$ and $p_0(2-s_0)<.21$. This still gives $57<v<83$. The charge bound in Section 2 is unchanged.

* In the chord calculation of Section 3, the sum of all high $\gamma_i$ is at least $b-\eta$. Thus $d_0\ge\mathbb E_\pi\min((b-\eta)/88,(b-\eta)/y)$. The ten lines used by extra.cpp remain valid even with $b-\eta$ replaced by $67.94734$, checked by exact quadratic maxima in [endpoint-425.py](endpoint-425.py). Therefore the same original upper bounds for $P,P'$ and the same cap $c-.0056$ apply.
* The exact error expansion of Section 4 adds $\eta\bar D$ on the right. Through $s<50$ the new cost $.21+\eta$ is still below the allowance $.24$. On $s\ge50$ the new upper bound is $1.21(.0000045)+(-\delta)_++\eta$. The change $v=b+e_*-\delta-\eta$ costs a further $(1+G)\eta$ on the right of the main inequality. All these terms fit the existing rounding since
$$
 83(.0094)(1.21(.0000045)+\eta)+1.16\eta<.000006,\qquad 83(.0094)<.79 .
$$
* Therefore the same inequality holds,
$$
 S_2+D+D_*+e_*+Nc+G(bq-\delta+e_*)\le
 \delta+.000006+.79(-\delta)_+ ,
$$
where $q$ is now $1-\sum_Mp_i$. Its correction coefficient is still at least $\sum_J p_i(b-x_i)$, and the original budget follows. The normalization changes the upper bound on $p_0$ to
$$ p_0\le .145+\sqrt{D/(.028v)}-(1-10/v)(q-p_0)+\eta/v .$$
For $v\ge67.15$ use $\eta/v<.001$. Otherwise $q-p_0>(b-67.15-\eta)/10>.079$, so the same estimate $p_0\le.146+\sqrt{D/1.88}$ holds. The bounds $v<68$ used there only improve, since $-\eta$ lowers $v$. Thus the original scalar budget gives $N=0$, $D'=S_2+D+D_*+e_*<.006343$, and $I<.018033$.

## 5. Final deletion

Now $67.93<v<68$ since $\delta<.009$ and $b-.009-\eta>67.93$. The bounds in the last section of the endpoint proof apply, with $v-b\le e_*+(-\delta)_+$ as before. In particular $q>.09$, all multipliers on $M$ exceed 20, and their scales sum to
$$ S\le .37+(1.1-.37)(.063)<.42 .$$
The least-price column contributes cost at least $1-\epsilon-S>.55$ on the low row. Comparing its low and high costs gives exactly the same identity as before since $F_a=F_0$. Hence the bound $\phi(H_a)-\phi(1-z)<.003(H_a-1)^3$ and the estimates $H_a<2.73$, $I/p_0<.54$ follow without an additive error. The [deletion test](../../low/deletion.md) therefore makes $v_a<0$, contradicting (3).

This rules out an all-low row. Averaging the maximizing vertices gives the equality statement of (2) for arbitrary finite laws.

## Reproduction and limits

From this directory use

~~~sh
python3 -B endpoint-425.py --inputs
~~~

The [script](endpoint-425.py) checks the changed constants by rational bounds, then rebuilds the ordinary, clipping, small-price and signed tests in the extreme directory, the small-high and support checks and the charge, extra-column and local tests in low. It also reruns the scalar deletion proof. In the compact pair checks, the ordinary test orders the two initial multiplier slabs so that a first slab starting at or below 12 covers every pair with minimum below 12. The small-price and adjusted tests need both slab orders, so take their full minimum. The reported lower endpoints were $.002686434,.0002279936,.00000307952$, respectively, each above the bound used here. The analytic central box is disjoint from these small multipliers. The [recorded run](endpoint-425.log) is supplementary evidence. This proof assumes the earlier exact 423-column relaxation, scalar proof inputs and classification where cited. It has not been formalized in Lean.
