# Proposed full square curve for all sufficiently large alphabets

Use natural logarithms. A channel $W$ has at most $d$ inputs and at most $d$ outputs. At any prior $p$ achieving its Shannon capacity $C$, write $q=pW$ and $M=\sum p_iW_{ij}^2/q_j$, omitting unused outputs. Write
$$ B_n=\frac{n-1-1/(n-1)}{\log(n-1)},\qquad C=\log d-H_2(\eta)-\eta\log(d-1),\quad 0\le\eta\le1-1/d.$$
Here $H_2$ is binary entropy in nats. The following is a research proof conditional on the component arguments linked below.

**Claim.** There exists $d_0$ such that for every integer $d\ge d_0$ and every $0\le C\le\log d$, the maximum is
$$\max\left(1+B_{d-1} C,\quad d[(1-\eta)^2+\eta^2/(d-1)]\right).$$
There is exactly one positive crossing $C_\times$. Below it at positive capacity the optimizer has $n=d-1$ equiprobable active inputs. Transmit through a symmetric $n$-input channel with total error $1/n$ and independently erase with probability $1-C/[(1-2/n)\log(n-1)]$. Above the crossing the optimizer uses all $d$ inputs uniformly with symmetric error $\eta$. At the crossing both are optimal. These classifications identify relabelings, identical row splits, unused symbols and equivalent posterior splits within the budgets. At zero capacity all rows coincide and every prior is optimal. The crossing satisfies
$$\log d-C_\times\sim 2(\log d)^2/(d\log\log d).$$

## Combination proof

The [exact comparison](../square-next/exact.md), its [scaling estimates](../square-next/README.md) and the [upper arc](../uniform-transition/full.tex) prove one positive crossing in the near-full window with the stated scale. This is a crossing of values, not just of derivatives. The reduced construction is feasible where it wins in that window. In the portion with $A=d\eta\le1$ the reduced line is below symmetry: the gap between the concave upper arc and the reduced line is positive at both ends, by the tangent value and the direct expansion $1+B_{d-1}\log d=d-1+O(1/\log d)$. The [strip](../square-next/strip.md), [bounded](../square3/bounded.md) and [growing deficit](growing.md) arguments cover all sequences with $C/\log d\to1$. Beyond the crossing toward lower capacity within this regime the reduced line stays strictly above symmetry, by the derivative comparison for vanishing deficits and the direct asymptotic comparison for deficits bounded away from zero.

If the claimed full classification fails at arbitrarily large dimensions, choose failures with $d\to\infty$ and pass to a subsequence where $C/\log d\to r\in[0,1]$. Omit zero capacity. The case $r=1$ has just been settled. Otherwise the reduced construction is feasible eventually because its nonerased capacity divided by $\log d$ tends to one. For $r=0$ use [the small fraction bound](../low3/fraction.md) and [shell saturation](../low4/README.md). For $0<r<1$ use [the middle comparison](middle.md) and the same shell theorem. In both cases the independent erasure construction is forced for equality by the saturated profile classification. The full symmetric channel has distinct rows at positive capacity and therefore cannot be another equality case there. This rules out any further positive crossing and all remaining failures. The proof directly bounds every contender and exhibits attainment, avoiding a continuity assumption at vanishing prior masses.

## Audit priorities

* The shell proof uses the [shifted deletion argument](../low3/README.md), [multiplier audit](../low4/audit.md), [shifted comparison](../uniform/shifted.tex) and [saturated classification](../uniform/classification.tex). For its concentration step select typical sets by a diagonal sequence so convergence of $H_j/k$ and $t_j$ to one is uniform there. Counts control exceptional expected multiplier mass, while prior mass controls exceptional scale sums. These two limits should be checked separately.
* In the growing case the estimates must be uniform even with tiny priors. The capped rescaled Jensen estimate and recovery of the deleted costs are essential. The final split argument uses the entropy identity on each of the two original rows.
* The estimates require sufficiently large $d$. No numerical value of $d_0$ follows. The earlier threshold 425 concerns the initial slope and local line. Its validity for the entire curve would require additional work.
