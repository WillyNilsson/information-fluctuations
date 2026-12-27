# Likelihood moments at Shannon capacity

**Research drafts and reproducible checks · 27 December 2026**

How different can two communication channels be if they have the same Shannon capacity? We compare them by how sharply an observation changes the odds of an input. Raising that likelihood ratio to a higher power gives more weight to exceptional observations.

The main findings concern three different questions. For a fixed number of inputs and outputs we determine the order-two optimum near zero capacity. With enough outputs we also determine the whole order-two curve from 74 inputs onward. With just two inputs we can vary the order itself and describe multiple changes in the best channel.

This is a research branch based on [Rényi moments at capacity, v4](https://certxiv.org/abs/certxiv:2612.00086v4), commit [dbc96e5](https://github.com/WillyNilsson/information-fluctuations/commit/dbc96e5a105ae6645a0373bb39b50a9ad5cf8a9e). The drafts combine written proofs, directed interval calculations and selected Lean lemmas. They have internal AI reviews. They have no independent human referee report or end-to-end formal verification. The existing published edition is unchanged.

**[What the checks cover](VERIFICATION.md) · [Prior work and attribution](PRIOR-WORK.md) · [File hashes](SHA256SUMS)**

## Precise question

Take a finite classical channel $W$ and a prior $p$ that achieves its Shannon capacity $C$ in nats. Write $q=pW$ and omit unused symbols. We study

$$
M_\alpha=\sum_{i,j}p_i q_j (W_{ij}/q_j)^\alpha,\qquad \alpha>0.
$$

In particular $M_2-1$ is the chi-square divergence of the joint law from the product of its marginals. At order one the moment is identically one. Converting a moment bound to Rényi divergence reverses the inequality below order one. Both the choice of a capacity-achieving prior and the use of the actual output marginal matter.

## Reading guide

| Question | Result and proof |
|---|---|
| What changes at 425? | [Small capacity with equal budgets](uniform/classification.pdf) · [source](uniform/classification.tex). Both alphabet sizes are at most $d$. For $3\le d\le424$ the optimal limiting profile has two common outputs and $d-2$ rare ones. From 425 on it has one uninformative output and $d-1$ rare ones. The comparison covers every integer dimension. |
| What if one alphabet can be larger? | [Sharp linear bound](uniform/unrestricted.pdf) · [source](uniform/unrestricted.tex). The best constant in $M_2-1\le U(d)C$ changes formula at 74. The paper gives the small-capacity slope for **every** pair of input and output budgets. |
| Does the limit predict the actual optimizer? | [Analytic square optimizer](uniform-finite/analytic.pdf), [curvature](uniform-finite/curvature.pdf) and [extra outputs](uniform-local/local.pdf). These give exact solutions for sufficiently small positive capacity, with a neighborhood depending on the budgets. Through 73 inputs, extra outputs do not improve the local optimum. From 74 on one extra output does help. |
| How far does the straight line extend? | [Full curve from 74 inputs](uniform-transition/full.pdf) · [source](uniform-transition/full.tex). With $d\ge74$ inputs permitted and room for $d+1$ outputs the exact optimum is linear up to $(1-2/d)\log(d-1)$ and follows a symmetric channel thereafter. Strictly inside the linear branch the extra output is necessary. The high-capacity branch also fits the square budget. |
| How small can a binary moment be? | [All positive orders](uniform-moments/sharp.pdf) · [source](uniform-moments/sharp.tex). The minimum is the lower convex envelope of the symmetric channel curve. Erasure gives the whole minimum through order about 4.717895. The same paper proves the sharp upper cutoff $8/3$ for symmetry at every capacity. |
| How many outputs do binary inputs need? | [Support and slopes](uniform-order/order.pdf) · [source](uniform-order/order.tex). At fixed feasible optimal prior and capacity one two-output channel maximizes all positive orders through four. Above four, three outputs suffice and some fixed-prior data require three. The best linear upper bound is determined at every positive order. |
| Which binary channel wins at a prescribed capacity? | [Full upper classification through order four](uniform-continuum/continuum.pdf) · [source](uniform-continuum/continuum.tex). All finite output alphabets and all Shannon-optimal priors are allowed. Through $8/3$ a symmetric channel maximizes. Above that and through four, two thresholds select the symmetric channel, a channel with one zero entry, or a strictly asymmetric channel with all entries positive. |
| Can a channel type disappear and return? | [The zero-entry boundary](uniform-edge/edge.pdf) and [symmetry threshold](uniform-third/phase.pdf). At order 3.48 the optimum is asymmetric and positive, then has a zero entry from approximately 0.05304 to 0.18434 nats, then becomes positive and asymmetric again before symmetry wins. |
| How smooth are those changes? | Separate [third-order](uniform-cubic/cubic.pdf) and [fourth-order](uniform-fourth/fourth.pdf) arguments. At the first fourth-order transition the improvement over the zero-entry channel is positive yet smaller than every power of the distance from the transition. The optimum is smooth there but fails to be analytic. |

### Why 74 and 425 differ

Let $B_2=2$ and $B_n=(n-1-1/(n-1))/\log(n-1)$ for $n\ge3$. The competing coefficient $E_k$ is specified by two equations in Section 3 of the [dimension proof](uniform/classification.tex). With at most $d$ inputs **and** outputs, the sharp slope of the optimum at zero is

$$
K_1(d)=
\begin{cases}
2 & d=2,\\
E_{d-2} & 3\le d\le424,\\
B_{d-1} & d\ge425 .
\end{cases}
$$

With room to erase independently, the symmetric construction can use all $d$ informative outputs plus an erasure. The competing number is now $B_d$. It first overtakes $E_{d-2}$ at 74. For $74\le d\le424$ this one extra output therefore changes the type of the small-capacity solution.

For $m$ inputs and $n$ outputs the slope is $K_1(n)$ if $n\le m$, and $\max\{K_1(m),B_m\}$ otherwise. A one-symbol alphabet allows zero capacity only.

### Scope and remaining questions

* The complete capacity curve for a general equal budget $d\ge3$ remains open in the middle range. The full input-budget curve for 3 through 73 inputs also remains open there. The small-capacity proofs do not give a single explicit neighborhood valid for all dimensions.
* The global upper envelope with binary inputs above order four is incomplete. The all-order slope, lower envelope and local tests are separate results. The [local change at 11](uniform-prior/prior-slope.md) concerns fixed priors. It does not replace either global dimension threshold.
* The working papers share lemmas. Reading them as separate, unrelated discoveries would double count results. The [earlier endpoint report](endpoint-review.md), intermediate reviews and historical logs record what was known at earlier stages. For the present conclusions use the manuscripts above. See also the [posterior stability note](uniform-prior/posterior.md).

### Credit

Willy Nilsson directed and supported the research. ChatGPT and Codex contributed to the underlying v4 work. Codex and its parallel AI reviewers carried out the subsequent mathematical investigation, drafting, computations, formalization and internal checks. The v4 review motivated the improvement question. See [prior work](PRIOR-WORK.md) for established results and the limits of the originality assessment.
