# Distinct maximizing channels coexist in every square dimension from three onward

27 December 2026. Computer-assisted proof candidate by Codex building on the parallel [constrained Hessian argument](README.md). Conditional on that local calculation and the [high-capacity theorem](../uniform-highcap/highcap.tex). This note extends the ternary and asymptotic statements to all dimensions.

**Claim.** For each $d\ge3$ with at most $d$ inputs and outputs there is an interior capacity at which the symmetric channel and a channel separated from all its permutations both maximize $M_2$ globally over all Shannon-optimal priors and admissible channels. Moreover there is an interval just above the local stability threshold where symmetry can be locally optimal yet globally beaten, in the sense that at least one open subinterval above the threshold has this property. The claim does not specify the number or location of the global switches.

It suffices to find one point strictly above the unique local threshold where a competitor strictly wins. The strict comparison persists under small changes of capacity in both of the constructions below. For the block example this follows from continuity of the interior roots with the parameters $y,z$ fixed. The erasure example varies continuously by changing the erasure probability.

## Finite verification

Set $n=d-1$. For $2\le n\le1023$, run

~~~sh
python3 -B square-stability/all.py
~~~

The [proposal code](search.py) uses floating-point arithmetic only to generate candidate rational parameters. The [verifier](all.py) checks strict negativity of the constrained Hessian by an upper bound on the scalar bracket in the local proof. It also checks a moment advantage exceeding $10^{-7}$ in every dimension. For the 215 block examples it brackets the two roots strictly by rational binary divergence comparisons and bounds both prior weights from below. For 807 independent-erasure examples it checks feasibility and compares the values at the same capacity directly.

For $1\le x\le2$, write $z=(x-1)/(x+1)$, so $0\le z\le1/3$. The code evaluates the first 32 terms of $2\operatorname{atanh}(z)$ with downward fixed-point Horner arithmetic in units of $10^{-30}$. Each step loses less than two units with contraction factor at most $1/9$. Multiplication by $z$ and the final truncation lose at most a further unit of rounding. The omitted series is at most $2(1/3)^{65}/(65(1-1/9))<10^{-30}$. Four units suffice for the entire error. Range reduction uses exact powers of two and the same enclosure for $\log 2$. The [recorded output](all.log) gives the worst lower bounds.

## Analytic range

For $n\ge1024$ take $D_0=\log n$, $m=n^{2/3}$, $h=nm$, $s=(5/6)D_0$ and $\eta=1/(1+m)$. The symmetric error probability is $\eta$. At $n=1024$ we have $5<s<6$, $m>100$, $h>10^5$ and $D_0>6$. The initial bounds on $s$ follow for example from $0.69<\log 2<0.70$.

**Local test.** In the notation of the local proof, $L=1-1/s+2/(h-1)$ and $G=(h-2+1/h-4s^2)/(4s^2)$. For all these $n$ we have $h-1>200s$, $h-1>2s(2s+1)$ and $.01h>2+4s^2$ by the initial bounds and exponential growth in $s$. Thus $L\le1-.99/s$, $X=h(1-L)/(1+L)\ge h/(2s)$ and $G\ge.99h/(4s^2)$. Since $2L^2\le1+L$, we get
$$
 r=\frac{L^2}{(1-L^2)G}\le \frac{s}{1.98G}<2.2s^3/h.
$$
Now $2s/m+4.4s^4/m^2<1$ since both terms decrease for $s>5$ with $m=\exp(4s/5)$, and initially the sum is at most $12/100+4.4\cdot6^4/10000<1$. This proves $X>n+(n^2-1)r$, hence strict local maximality.

**Global comparison.** The capacity deficit is $\Delta=H_2(\eta)+\eta\log n$. It exceeds $\log(1+1/n)$ because $\eta D_0>1/n$. Thus the capacity $C=\log d-\Delta$ is below $\log n$. The erasure channel with $n$ input letters and one extra erasure output attains $M_e=1+(n-1)C/D_0$. The symmetric channel gives $M_s=d[(1-\eta)^2+\eta^2/n]$. We have
$$
 \Delta/\eta\le D_0+\log(1+m)+1 \le (5/3)D_0+1.01.
$$
Consequently
$$
 M_e-M_s > -1+n\eta\left[2-(1+1/n)\eta-5/3-1.01/D_0\right]>0.
$$
Indeed $(1+1/n)\eta<.011$, the bracket exceeds $.15$ and $n\eta=n^{1/3}/(1+n^{-2/3})>9$. This proves the strict comparison in every remaining dimension.

## From strict comparison to a tie

Let $C_*$ be the supremum of capacities where symmetry is strictly beaten. It exceeds the local threshold by the witnesses above. The existing high-capacity theorem gives $C_*<\log d$. The right-persistence and compactness arguments of the [ternary proof](README.md) apply verbatim with dimension $d$ and row entropy bound $\log d$. In particular, if symmetry lost at $C_*$, one could raise the capacity slightly and still defeat it. Along a sequence of strict defeats converging to $C_*$, no column that disappears in the limit carries a positive limiting moment contribution. The limiting channel therefore ties the global symmetric optimum. It cannot be a relabeling of symmetry since the Hessian is strictly negative in the common smooth chart around each permutation, uniformly for capacities near $C_*$. This proves coexistence. It does not imply a discontinuity in the optimal value.
