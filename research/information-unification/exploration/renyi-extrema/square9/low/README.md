# Square-channel lower branch, reading guide and audit

Use natural logarithms, $k=d-2,\ n=k+1,\ L=\log k,\ B=(k-1/k)/L$. Here $M=1+\chi^2(P_{XY}\Vert P_X\otimes P_Y)$ and $C>0$ is Shannon capacity in nats. The input law attains capacity. The results below allow unequal marginals and at most $d$ outputs. All are written mathematical arguments using the earlier comparison results. Several scalar steps have directed numerical certificates. There is no Lean proof of this packet.

## What to read first

The main result is [fifty.md](fifty.md). For $L\ge50$ the exact optimum is $M=1+BC$ through $C=L(1-2e^{-.19L})$. This leaves a gap to $L$ of at most $100e^{-9.5}<.00749$ nats. This statement concerns the lower branch only. The log dimension used for the upper proof is $\log d$, so the corresponding deficit there is $\log(d/k)+2Le^{-.19L}$.

| Range | Inclusive upper endpoint for $C$ | Source |
|---|---|---|
| $10\le L\le15$ | $.00019/(z^2+.00019a)$ with $a=11L^2$ | [ten.md](ten.md) |
| $L\ge15$ | $.065/(z_1^2+.065a)$ with $a=120/L$ | [wide.md](wide.md) |
| $L\ge26$ | $.96/A_*$, at least $3L/19$ | [sixth.md](sixth.md) |
| $L\ge50$ | $L(1-2e^{-.19L})$ | [fifty.md](fifty.md) |
| $L\ge100$ | $L(1-2e^{-.30L})$ | [hundred.md](hundred.md) |
| $L\ge1000$ | $L(1-2e^{-.47L})$ | [thousand.md](thousand.md) |

Here $z=1/3+\sqrt{1/9+2a}$ and $z_1=\min(z,2.5/\log(1+1/a))$. The expression for $A_*$ is in the first display of sixth.md. At $L=26$ its cutoff is about $4.18133448$ nats. At overlapping ranges one may use the largest verified endpoint. This does not settle the conjecture starting at $d=425$. For example, $L\ge50$ requires $d-2\ge e^{50}$.

The maximizing channel has $n$ active input types with equal mass, $n$ outputs of probability $C/[(k-1)L]$ each and a remaining output independent of the input. The first $n$ outputs have diagonal likelihood $k$ and off-diagonal likelihood $1/k$. As usual we identify permutations and coincident rows, and ignore inactive inputs in the classification. The construction fits since $C<(k-1)L/n$ in these ranges.

## Dependence of the main proof

1. [shell.md](shell.md), first section, and [transfer.md](transfer.md) set up the optimization under an interval of row costs and the one-column transfer. The compactness and multiplier argument uses [low4/audit.md](../../low4/audit.md). For $L\ge26$ the later total scale estimate directly excludes every all-low row. One can omit the retained count of shell.md in this regime.
2. [root-shift.md](root-shift.md) and [root-shift.cpp](root-shift.cpp) extend the scalar comparison to a deletion shift $h_*(L)=e^{L/2}/(2L^{3/2})$ for $L\ge25$. They depend on the analytic reduction in [uniform/shifted.tex](../../uniform/shifted.tex), in particular the tail and central estimates. The optimization deduction uses the minimum-price argument of [uniform-small/relaxation.md](../../uniform-small/relaxation.md), not its finite-alphabet numerical tables.
3. [sixth.md](sixth.md) uses deletion with one or two columns, then 399 or 400, to control the total scale. This is common to the square contender and the shell optimizer. [many.md](many.md) gives the derivative comparison, [adjusted.md](adjusted.md) gives the elementary $U$ estimate and [fraction.md](fraction.md) the small-row ordered bounds. The earlier intervals in these three notes are superseded. The analytic ordered-pair theorem comes from [uniform-high/dual.md](../../uniform-high/dual.md) and [uniform-high/fifteen.md](../../uniform-high/fifteen.md).
4. [near-full.md](near-full.md) provides the common normalization and row logarithm argument in Sections 1–2 and the high-shift shell proof in Section 5. Its original threshold $10^6$ and intermediate estimates in Sections 3–4 are superseded. [hundred.md](hundred.md) develops the improved estimates, especially the debit $K_j$ and column-dependent exponential tilt. [fifty.md](fifty.md) uses the central slack with an adaptive weighting to lower the threshold to 50. The central exponential bounds and large-column tests are in [hundred.cpp](hundred.cpp) and [fifty.cpp](fifty.cpp), respectively for the two proofs.
5. The remaining column is large enough that its squared deviation is paid by its entropy at the smaller shell shift. The shift is still below the deletion shift. Equality forces likelihood one on the remaining output, and exact saturation on the others. The classification is also immediate directly from the ordered proof, as detailed below.

**Direct equality argument for $L\ge26$.** After the large-shift or constant-shift comparison in this packet, every supported row has $s>h_0$, its full cost is one, and the weighted ordered residual must vanish on all supported pairs. The small-row estimates in the ordered proof are strict. In the modified large-row branch $Y<1/.30$ the intercept is strictly larger than the loss. All other large rows are governed by the unmodified strictness test in Sections 3–6 of dual.md with the fifteen.md constants. Thus every high row is at $s=B,H=k$ with all lows $1/k$. At fixed scales the maximizing law decomposes into maximizing weight vertices, each with this property. Merging coincident rows, the mean in column $j$ forces mass $1/n$ on the row with its high in that column. Subtracting two row costs forces equal scales because $\phi(k)>\phi(1/k)$. The common cost gives scale $1/[(k-1)L]$. This route avoids reliance on finite-alphabet classification computations unrelated to the present dimensions.

## Files to keep

For a review archive **keep all the following source files in this directory**. The first two groups contain every local mathematical input for the $L\ge50$ proof. The rest preserve the improvements on other ranges and their checks.

* Core notes — shell.md, transfer.md, root-shift.md, fraction.md, many.md, adjusted.md, sixth.md, near-full.md, hundred.md, fifty.md.
* Core checks — root-shift.cpp, fifty.cpp, hundred.cpp.
* Additional ranges — ten.md, check-low.cpp, wide.md, thousand.md.
* Replay, guide and diagnostics — README.md, replay.py, endpoints.py. The log files are optional and replaceable. Keep replay-inputs.log as a record of this run if desired.
* Independent review of the upper comparison — [review-upper.md](review-upper.md) and [check-upper.py](check-upper.py). These are separate from the lower proof.

**Preserve the relative directory structure** for sources outside this folder. The following paths are relative to the review root two directories above.

* Main texts and programs — low4/audit.md, uniform/shifted.tex, uniform/wide.cpp, uniform-small/relaxation.md, uniform-high/dual.md, uniform-high/fifteen.md, uniform-high/guard.py, uniform-high/fifteen.py, all-d/crossover.py and unequal/pair.cpp. Every new C++ check except check-low.cpp includes unequal/pair.cpp.
* Support and classification background — uniform/classification.tex, support-audit.md, support-check.cpp, negative-axis.md, low/endpoint.tex, all-d/exact-large.tex, all-d/interiority.tex, all-d/price-extension.md, all-d/rigidity.tex, extreme/reduction.tex, unequal/small.md, unequal/counting.tex, generalization/orders.tex. The auxiliary shell notes low3/README.md and low4/README.md use the original asymptotic normalization. The new posterior estimates replace the limiting argument in square4/middle.md.
* Additional inputs for $10\le L<26$ — uniform-low/signed-low.md, uniform-low/signed-low.py, uniform-low/middle.md, uniform-low/middle.cpp, uniform-high/ten.md, uniform-high/ten-small.cpp and uniform-high/ten-guard.cpp. The code check-low.cpp includes support-check.cpp. These notes also cite the older support and profile arguments. Retain the original proof archive alongside this supplement if distributing the older results.
* For the separate upper audit retain square9/high/{owner.md,owner.py,extension.md,extension.py,four.md,single.md,multiple.md} and its cited upper branch sources.

## Running the checks

Use a C++17 compiler, pkg-config, MPFR, GMP and Python 3. From this directory use

~~~sh
python3 -B replay.py
python3 -B replay.py --inputs
python3 -B check-upper.py
(cd ../high && python3 -B owner.py && python3 -B extension.py)
~~~

The second command includes the first and adds the upstream scalar checks for these dimension ranges. Temporary binaries are built serially and removed on exit. The four local C++ checks reported, respectively, 2,379 compact boxes and 36 analytic-center boxes for root-shift, 1,253 boxes and five bands at 50, 204 boxes and four bands at 100, and 8,441 boxes in check-low. The endpoint diagnostics are 60-digit decimal consistency checks. Only the directed interval and rational programs supply rigorous enclosures. The analytic monotonicity and optimization arguments require separate mathematical review.

The [complete replay](replay-inputs.log) exited successfully. It rebuilt all nine C++ checks and passed the additional rational checks in guard.py, fifteen.py and signed-low.py. The independent upper audit and both upper scripts also passed, with details in [review-upper.md](review-upper.md).

## Audit changes

* The shell argument now treats mixed zero-one test and supported rows explicitly. A mixed row has no positive nonunit entry, so the cost-derivative argument alone did not cover it. Fixed-scale support excludes it, and nearby feasible tests suffice by continuity.
* For a nonnegative column shift the clipping claims in wide.md use $d_s\le\rho$ and $d_s\le1/Y$. A strictly positive shift may give strict inequality. The shell's negative-row discriminant uses the full squared linear coefficient.
* The upgraded $h_*$ controls likelihood maxima in the deletion and high-shift shell steps separately. A repeated high need not be the maximum of its column. The row cost argument in Section 5 of near-full.md is needed to control that second high.
* The full comparison uses $L=\log(d-2)$ here. When matching against an upper bound written with $\log d-C$, include $\log(d/(d-2))$ in the deficit.
