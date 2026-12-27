# Extension checkpoint, 27 December 2026

Willy Nilsson directed the research. Codex and parallel AI reviewers developed these draft proofs and checks. The [transition theorem](README.md) is the baseline. This supplement records further written arguments, with exact arithmetic checks for selected steps. It awaits independent review of the new posterior and lower-branch arguments. There is no end-to-end Lean proof. No priority claim or change to a published article is intended.

## What the arguments currently reach

Keep $n=d-1$, $k=d-2$, $B=(k-1/k)/\log k$ and $\delta=\log d-C$. The proposed maximum of the second likelihood moment is the larger of the symmetric value and $1+BC$. The full conjecture for every $d\ge425$ remains open.

* The upper extension reaches $\delta=1$ for every $d\ge425$. At 425 this means $C\ge\log(425)-1$, about $5.05209$ nats. The last transition stays at approximately $5.89971200485$ nats.
* The [lower-branch argument](low/fifty.md) reaches $C=L(1-2e^{-.19L})$ for $L=\log k\ge50$. At that endpoint $\delta=\log(d/k)+2Le^{-.19L}<.00750$ by monotonicity from $L=50$. Hence these two arguments together cover the entire curve if $d-2\ge e^{50}$, conditional on their cited inputs. At zero capacity all active rows coincide and the moment equals one.
* At $425\le d\le429$, [the two-output estimate](low/two-output.md), [425 shell](low/endpoint-425.md) and [neighboring shells](low/endpoint-neighbors.md) give an explicit interval $0<C\le5\cdot10^{-10}$. See [the lower guide](low/README.md) for additional ranges. The earlier theorem that the line is exact on some interval near zero does not quantify that interval.

## How the upper arguments fit

The original proof applies from zero deficit through $\delta_0=\log d-C(.955\log d)$. Below that capacity the erasure line is attainable and beats the symmetric family. Apply the fixed-output vertex reduction in the original proof. Vertices of fewer than $d$ active inputs are covered by the [input theorem](../uniform/unrestricted.tex). A remaining vertex with moment at least the line must have full rank, since otherwise the barycenter conditions admit a nontrivial perturbation in both directions. Thus all $d$ outputs have positive mass. In each band the first argument forces a single unassigned output $q_0$, with all other masses at most $\exp(-C)$. The second argument bounds this case, and its equality structure would have only $d-1$ distinct rows.

| Deficit range | Assignment estimate | Forced $dq_0$ | Price estimate | Required $dq_0$ |
|---|---|---:|---|---:|
| $\delta_0$ to $.25$ | [Extension](high/extension.md) | $>2.1$ | [Wider](root/wider.md) | $\ge1.6$ |
| $.25$ to $.60$ | [Capped](high/capped.md) | $>4.8$ | [Movable origin](root/arc.md) | $\ge4.8$ |
| $.60$ to $.80$ | [Eight tenths](high/eight.md) | $>8$ | [Weighted estimate](root/band.md) | $\ge7$ |
| $.80$ to $1$ | [One nat](high/one.md) | $>8$ | [Weighted estimate](root/band.md) | $\ge7$ |

The erasure equality case then follows by the same vertex argument as in the original proof. Note that $L$ in the assignment files denotes $\log d$, while in the price files it denotes $\log k$.

## Audits and reproduction

An [independent check](counter/arc-review.md) identified a false intermediate bound in the movable-origin argument. The saved version replaces $.013$ by $.0126$ there, retaining its conclusion. See also the [price review](high/check-prices.md) and [quarter-nat review](low/review-upper.md). The [extension log](extension-replay.log) records the Python commands and results. The final stress test uses floating point. Its 13,763 examples are diagnostics only.

For the other checks, from this directory run

~~~sh
(cd low && python3 -B replay.py --inputs)
(cd low && python3 -B endpoint-425.py --inputs)
(cd low && python3 -B endpoint-neighbors.py --inputs)
shasum -a 256 -c SHA256SUMS
~~~

These checks require the upstream proof tree, C++17, pkg-config, MPFR and GMP. See the [lower replay](low/replay-inputs.log), [425 results](low/endpoint-425.log) and [neighbor results](low/endpoint-neighbors.log). Passing the scalar checks does not establish the analytic reductions.

## Where to resume

First review the weighted posterior estimates and the lower-branch dependencies. The unresolved mathematical issue is the intermediate range below the one-nat band in the smaller dimensions. In particular there is no proof here that arbitrary informative output weights there satisfy the hypotheses of the price comparisons. At 425 the two leading low-capacity slopes differ by less than $.00004$, so estimates must keep the distinction between the competing constructions.
