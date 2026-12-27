# Explicit interval at 426 through 429 symbols

Let $424\le k=d-2\le427$, $n=k+1$, $B=(k-1/k)/\log k$ and $b=B-2$. Use $F,G$ and the row hypotheses from [endpoint-425.md](endpoint-425.md). Then
$$
\begin{aligned}
 F\le1,\quad \#\text{columns}\le k,\quad 2\le h\le2.00005
 &\implies h+\mathbb E(G-hF)<B-.00005,\\
 1-5\cdot10^{-8}\le F\le1,\quad\#\text{columns}\le n
 &\implies 12+\mathbb E(G-12F)\le B .
\end{aligned}
$$
In the second line equality requires the $n$ permutations of $(k,1/k,\ldots,1/k)$ with equal masses and scales $1/[(k-1)\log k]$, up to splitting identical rows. As a result **the unrestricted exact line $1+BC$ holds for $0<C\le5\cdot10^{-10}$** in all four dimensions with the usual equality classification.

## The reduced target

Here we use the comparison at nodes 424 and 427 of [the continuation proof](../../extreme/reduction.tex), with [its interval verification](../../extreme/continuation.py). Write $b(m)=(m-1/m)/\log m-2$ and $u(m)=b(m)-.00012(m-423)$. For $y=(k-424)/3$, the directed checks in [endpoint-neighbors.py](endpoint-neighbors.py) give
$$
 b(k)-.0001>(1-y)u(424)+yu(427),\qquad
 \frac{k}{b(k)-.0001}<(1-y)\frac{424}{u(424)}+y\frac{427}{u(427)} .
$$
Thus the strict pair bound at target $2+b(k)-.0001$ follows by interpolation. The coefficient $g$ on the right is fixed and nonnegative. The directed kernels on the left are increasing in the ratio bounded in the second test, the other term being linear in $k$. The deletion increment and price restrictions there are independent of this target. Consequently a reduced relaxed maximizer with slack cannot reach the target.

A reduced maximizer with no slack embeds in the previous profile dimension using at most $k+1$ rows. Its value is at most $B_k=b(k-1)+2$ by [the profile theorem](../../uniform/classification.tex). This too is below the target, since $b(k)-b(k-1)>.13786$. Thus $2+R(k)<B-.0001$, giving the first assertion by $1-F\le1$.

## Changes to the shell proof

Use [the 425-symbol proof](endpoint-425.md) together with the original [neighboring-dimension estimates](../../low/neighbors.md). The following are the dimension-dependent details.

* Deletion gives column gain exceeding $.0001-10\epsilon>.000038$ with $\epsilon=5\cdot10^{-8}$. The mean upper bound becomes $n^2/\phi(n+1)+12\epsilon<84.33$. For the preliminary origin test, $84.33+.067(6.501)<85$. The estimate $v<83$ follows from $84.33-2+.21<83$.
* Use the neighboring signed comparisons, including the revised negative-axis intercept $.134$. This still gives a surplus of $.004$ above $.13$ for $t<12$, enough for the negative-pair margin in Section 1. The derivative estimate is unchanged. For positive pairs with a multiplier below 12 the ordinary, small-price and adjusted checks again give a margin greater than $2.8\cdot10^{-6}$. The adjusted intercept gains $.52$ as before. The same equations (3)–(8) and the minimum-price argument apply.
* The chord check uses $b-\eta\ge67.94734$, $\eta=11\epsilon$. The stricter price cap with $c=.1604$ was checked independently of $k$ in the original extension, and the remaining local estimates were checked for each integer. The perturbed mean and the $P$ error still fit the $.000006$ and $.79$ allowances. Use the original neighboring constants $v<68.6$ after $e_*<.027$, $1.3 I\le D'+.01715$, $D'<.00636$, $I<.0181$. In the normalization of $p_0$ the term $\eta/v$ is absorbed exactly as at $k=423$. The final estimate $q>.09$ uses $v-b\le e_*+(-\delta)_+$, which only improves under the perturbation.
* The neighboring proof gives retained mass below 50 at most $.063$ and the original two scale bounds. Thus $S\le.37+.73(.063)<.42$. Again $1-\epsilon-S>.55$, and the equality of costs on rows $a,0$ gives precisely the old deletion estimate. This proves the shell assertion and its equality statement.

## Transfer

The [two-output argument](two-output.md) works with $\gamma=.13786$ in place of $.1379$. Indeed for every deletion depth $1\le i\le k$ use the relaxed upper bound $2+R(k-i)\le K_1(k-i+2)$. When $k-i\ge423$ telescope $b(j)-b(j-1)>.13786$ for $j=424,\ldots,k$. Otherwise use this telescoping down through $B_{424}$, then the table bound (3) of the two-output argument. Since
$$ \frac{8}{9(.13786)^2}+\frac4{9(.13786)}<50 ,$$
all displacement and denominator estimates are unchanged. The permutation witness is feasible since $C\le(k-1)\log k/(k+1)$.

## Checks and dependencies

Run both commands from this directory. They build temporary binaries serially.

~~~sh
python3 -B endpoint-425.py --inputs
python3 -B endpoint-neighbors.py --inputs
~~~

The second command includes the continuation replay and the mass and budget checks of [margins.py](../../low/margins.py). It invokes [neighbors.py](../../low/neighbors.py) unchanged and collects the full binary output to check the margins on the lower multiplier slabs. This is supplementary to the previous profile and scalar proofs. No formal verification is claimed.
