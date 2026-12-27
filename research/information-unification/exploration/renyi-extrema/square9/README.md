# Locating the last transition for every square budget from 425 onward

**[Later proof drafts and open cases](CHECKPOINT.md)** extend the upper argument to one nat of deficit and join it to the lower argument for very large dimensions.

Research draft, 27 December 2026. Willy Nilsson directed the research. Codex and parallel AI reviewers developed the proofs, performed the calculations and wrote the notes. These are written arguments with rational interval checks. There is no end-to-end Lean proof or independent human review of this result. This draft makes no priority claim. It does not change any published edition.

The proposed transition splits the problem in two. At high capacity the best channel treats all symbols equally. A little below the transition it is better to use one fewer input and sometimes erase the answer. The argument below proves where the symmetric channel first becomes globally optimal as capacity increases. Whether erasure remains best *everywhere* below the switch is a separate question.

## Statement

Let $d\ge425$ be an integer. A finite classical channel has at most $d$ outputs. Write $C$ for its Shannon capacity in nats, $p$ for any prior attaining it, $q=pW$ and $M_2=\sum_{i,j}p_iW_{ij}^2/q_j$, omitting zero masses. In particular this covers channels with both alphabets of size at most $d$.

Set $n=d-1$, $k=d-2$, $B=(k-1/k)/\log k$ and $T=(k-1)\log k$. At a given capacity let $\eta\in[0,1-1/d]$ be the unique solution of
$$ C=\log d-H_2(\eta)-\eta\log n,\qquad A=d\eta,\qquad S(C)=d[(1-\eta)^2+\eta^2/n], $$
where $H_2$ is binary entropy in nats. Denote the capacity at parameter $A$ by $C(A)$. The positive crossing of $S(C)$ and $1+BC$ is $C_\times$.

**Theorem, subject to the component estimates below.** For every $C(.955\log d)\le C\le\log d$, the maximum is
$$ \max\{S(C),1+BC\}. $$
Above $C_\times$ the only optimizer is the symmetric channel on $d$ inputs with error $\eta$. At $C_\times$ exactly two types of optimizer occur, that channel and the following erasure channel. Between $C(.955\log d)$ and $C_\times$, including the lower endpoint, only the erasure channel is optimal.

The erasure channel starts with $n$ equiprobable inputs, uses the symmetric channel on these symbols with total error $1/n$, and independently erases with probability $1-nC/T$. The equivalences throughout are relabeling, splitting or merging identical active rows, and ignoring inactive rows. Inactive rows must still be compatible with the specified capacity.

**Consequence.** The supremum of capacities at which symmetry is strictly beaten is exactly $C_\times$. Indeed the erasure construction strictly beats symmetry at every $0<C<C_\times$, whether or not an even better channel exists there. This closes the [previous transition window](../square8/window.md).

At $d=425$, the crossing is at $A\simeq5.7037650123$, $C_\times\simeq5.89971200485$. The proof uses bounds uniform in $d$, independent of the numerical root.

## Proof by cases

The [calculus comparison](../square8/uniform.md) gives uniqueness of the positive crossing, and the [attainment argument](../square8/window.md) shows that the erasure construction fits wherever it wins. More precisely,
$$ 4<A_\times<.955\log d. $$
For the upper bound see [the crossing bracket](high/owner.md). For the lower bound write $L=\log d$. At $A=4$ we have $\log d-C(4)\ge(4/d)(2L-.4)$ by $-\log(1-4/d)\ge4/d$ and $\log(1-1/d)\ge-1/(d-1)$. Now $d-2.01<BL<d-2+2/\log k$ gives
$$ 1+B C(4)-S(C(4))<-1+2/\log k+8-4(1-2.01/d)(2-.4/L)<0. $$

At fixed $q$ the polytope of weights on the active rows preserving their mean has vertices on at most the row rank many inputs. Every active row has divergence $C$ from $q$. Thus each vertex still achieves capacity by the identity subtracting the output divergence from the average row divergence. The moment is affine in these weights. The [input-budget theorem](../uniform/unrestricted.tex) bounds every vertex with at most $n$ inputs by the line with the stated equality conditions. A remaining vertex has exactly $d$ independent rows and $d$ used outputs. Such a vertex cannot have the erasure form.

For $A\le1$ the [earlier upper arc](../uniform-transition/full.tex) applies. For $1\le A\le4$ apply the [extended upper arc](high/four.md) and its [prior test](high/four.py). For $4\le A\le .955\log d$ suppose a full-rank vertex attains at least both candidates. Assign each input to one output where its posterior coordinate is maximal over all outputs of positive mass. Break ties in any way. This also maximizes its likelihood ratio. The following cases exhaust all assignments.

1. If all outputs are assigned, the [distinct assignment comparison](high/owner.md) and its [interval tests](high/owner.py) give the symmetric bound with uniqueness.
2. With two or more unassigned outputs, [deleting a triple or two pairs](high/multiple.md) gives a contradiction. In that proof the only use of the ordering of the two proposed values is to infer $M_2\ge 1+BC$. This is already a hypothesis here even on the short interval below the crossing. The bound $d-M_2\le2A$ follows separately from $M_2\ge S(C)$.
3. With one unassigned output of mass at most $1.6/d$, the [single-pair argument](high/single.md) gives a contradiction.
4. Otherwise the unique unassigned output has mass at least $1.6/d$. Each assigned output has mass at most $\exp(-C)$ because its maximizing likelihood is at least $\exp C$. The entropy bound $\log d-C\le(.955\log d/d)(2\log d+1-\log(.955\log d))$ decreases with $d$ and is below $.155$ at 425 and $.139$ at 500. The [large output lemma](root/window.md), based on the [unequal mass comparison](root/prices.md) and its [certificate](root/certificate.py), therefore gives the line. Equality would have only $n$ distinct rows.

For equality, each positive-weight vertex of a convex decomposition must attain the maximum. At the crossing, the two types have different output distributions since $C_\times<T/d$ (already $C(4)<T/d$ by the entropy estimate above). At fixed $q$ each type fixes its full set of possible active rows, including the erasure location when present. Thus mixing vertices only splits identical rows. This proves the theorem.

The [unequal mass comparison](root/prices.md) also supplies a separate sufficient condition below the window for the line to hold, allowing unequal output probabilities and arbitrary optimal priors.

## Audit and reproduction

Two other AI checks cover the [assignment and deletion arguments](counter/review.md) and the [price arguments](high/check-prices.md). The following details are part of the proof.

* Use the unrounded bound $\delta<.110286$ in the first step of four.md. At the tangency, use the proof of the [smaller-coordinate lemma](../uniform-partner/body.tex) with the uniform upper cap $.139$ for the prior deviation. It only needs this cap, including when the actual and comparison errors differ.
* For $1\le A\le.955L$, in the notation of owner.md, the bound $Q\le n\log n/(n-1)<1.003L$ follows by differentiating in $\log A$ as detailed in the assignment review. It applies also at the comparison parameter $A=1$.
* In the high scalar estimate in prices.md at $.58<x\le1$, the coefficients $1.09$ and $.25$ refer to the case $y>0$. When $y\le0$ the lower bounds $1.07$ and $.13$ suffice because the mixed term is nonnegative.

To reproduce the new numerical steps from this directory run the following with ordinary Python 3 and assertions enabled.

~~~sh
python3 -B high/four.py
python3 -B high/owner.py
python3 -B root/certificate.py
python3 -B counter/audit.py
python3 -B crossing.py
python3 -B high/price-stress.py
shasum -a 256 -c SHA256SUMS
~~~

See [the replay log](replay.log). The first five use rational arithmetic for their acceptance decisions, including an independent enclosure of the crossing at 425. The last Python program is a floating-point stress test. It is not a proof. These replays do not check the analytic arguments or re-prove the [earlier input theorem](../uniform/unrestricted.tex) or [earlier upper arc](../uniform-transition/full.tex). The threshold 425 in this draft is a sufficient condition for the upper-window result. The need for that threshold in the proposed *entire* curve comes from the earlier [zero-capacity slope classification](../uniform/classification.tex).
