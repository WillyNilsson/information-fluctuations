# Rényi moments at capacity — intermediate alphabets

**Research record, 26 December 2026. Unpublished.** This packet extends the [last review](all-d-review.md). Results concern classical channels with at most \(d\) inputs and outputs, a Shannon-optimal prior and capacity in nats. The quantity \(K_1(d)\) is the limiting increase in the order-two likelihood moment above one, divided by capacity as capacity decreases to zero.

## What we know

| Alphabet budget | Finding |
|---|---|
| 2 through 5 | The previous results stand. |
| 6 | \(3.20079741653<K_1(6)<3.20079741654\) |
| 7 | \(3.47277911473<K_1(7)<3.47277911474\) |
| 8 | \(3.73732834095<K_1(8)<3.73732834096\) |
| 9 through 421 | The equal-scale comparison is established. The unrestricted values remain open here. |
| 422 through 424 | The earlier design wins among equal scales. Any global optimizer with unequal scales requires largest-to-smallest ratio greater than 1.30. |
| 425 and above | The design using one more rare output wins among equal scales. The same 1.30 requirement holds for unequal global optimizers. |
| \(\log(d-2)\ge1024\) | The new design is optimal without restrictions and the limiting profile is unique up to relabeling and merging identical rows. |

The large-alphabet formula is \(B_{d-1}=(d-1)(d-3)/((d-2)\log(d-2))\). We know it cannot be the answer for \(3\le d\le424\), because explicit feasible designs score strictly higher. Thus any first dimension from which the formula holds forever lies in the interval \([425,\lceil e^{1024}\rceil+2]\). The upper endpoint is roughly \(5.22\cdot10^{444}\). It shows that only finitely many cases remain and is far too large to check one by one. The evidence favors 425, but the unrestricted transition remains a conjecture. The argument does not establish a single switch.

## New proofs

1. **Small dimensions.** The [seven-page proof](cutoff-roots/roots.pdf) characterizes the answers by isolated roots. It permits unequal scales. A derivative test rules out two different column types within a region that contains every possible optimum. A two-variable interval Newton calculation then isolates the parameters of the symmetric solution. The [competing-design certificate](cutoff-bands/README.md) is a necessary part of the proof. It uses direct bounds on 1,536, 10,618 and 115,498 regions, respectively, and the transfer argument on 206, 1,862 and 17,366 others. Every region was resolved. See [root checker](cutoff-roots/roots.cpp) and [saturation checker](cutoff-bands/bands.cpp).
2. **The discrepancy needed at 425.** The [scale comparison](cutoff/pressure.pdf) uses necessary conditions at an unrestricted optimum, then compares the two most extreme row multipliers. It applies for all \(d\ge422\). The [rational checker](cutoff/pressure.py) covers 13,900 boxes across two branches. The largest upper bounds for the contraction factors were 0.7056582 and 0.8321193. A missing factor in the bound on a derivative and a rounding error in the infinite range were repaired during review. Both corrected estimates pass. The 1.30 ratio condition is on **global optimizers**. It does not prohibit a trial profile within this ratio from beating the known value if a still better maximizer lies outside the ratio.
3. **A finite upper endpoint.** The [explicit estimate](cutoff/effective.pdf) derives a uniform lower bound on the loss from deleting any column at a very large optimum. A column with a small maximum ratio would contradict that bound. The remaining columns fall in the region of the previous contraction. This proof replaces the unknown starting point in the [earlier large-alphabet proof](all-d/exact-large.pdf) by an explicit sufficient condition. It relies on written intermediate results from the earlier notes, including [compatible prices](all-d/price-extension.md).

4. **One exceptional column.** The [transfer estimate](cutoff/outlier.pdf) excludes a separate extreme regime. At 425, suppose all 423 other scales are at most 0.000365 and sum to \(u\). If the last scale \(S\) is at least \(1-u\), the saturated profile scores at least \(0.001/S\) below the best use of the other scales with one quadratic coordinate. This is a direct comparison for every such law. The [rational check](cutoff/outlier.py) covers up to 424 retained columns. The proof uses the chord inequality from Section 3 of [the four- and five-symbol proof](higher/higher.pdf).

## Falsification and next step

The old equal-scale design already loses at \(d=425\), with a rigorous upper bound of 69.94731 versus \(69.94734628<B_{424}<69.94734629\). The proof and exact arithmetic are in [crossover.pdf](all-d/crossover.pdf) and [crossover.py](all-d/crossover.py).

The [two-group search](cutoff/blocks.py) uses two independently scaled groups, separate within-group and cross-group ratios and nonuniform prior masses. Means fix both high entries and a two-by-two system fixes the scales. At \(d=425\), 62,625 of 119,438 feasible evaluations exceeded the 1.30 ratio. The best of those fell roughly 0.000556 below the symmetric value. Similar runs for 423 through 427 found no counterexample. These are deterministic floating-point diagnostics with repeated evaluations. They do not exhaust that family. The search omits arbitrary low rows and configurations with three or more independent groups.

The strongest remaining target is a bound on particularly unequal scales, including the range between comparable scales and the single-outlier estimate. Seek either a comparison removing such a column or a mechanism forcing the ratio below 1.30 at an unrestricted maximum. The proof of the ratio condition uses stationarity, so adding a ratio constraint during optimization would change the problem. A proof at 425 alone would still leave possible later exceptions.

## Literature and verification

The [new prior-art review](novelty-cutoff.md) documents the search, primary sources, limits and possible wording for the paper. The scalar constant and equality cases follow from [critical Potts free energy](https://arxiv.org/pdf/0811.2735#page=3). Closely related constructions occur in [information bottleneck theory](https://arxiv.org/pdf/2305.07000#page=5) and [private categorical estimation](https://arxiv.org/pdf/2603.21197). The strongest apparent contributions are the unrestricted upper theorem and uniqueness, the small-alphabet optima, and the exact transition under equal scales. No matching unrestricted theorem or transition was located. This does not establish priority.

AI sub-agents checked the small-dimensional proof components separately, cross-checked the finite and infinite estimates, and contributed proof steps. The new [column identities](columns-lean/README.md) and [finite rigidity argument](rigidity-lean/README.md) add five Lean modules and 21 selected dependency checks. The cumulative total is 28 modules and 96 selected checks. The first package handles signed multipliers and zeros. The second derives symmetry from contact equations and four analytic bounds. They are conditional lemmas. The analytic input estimates, interval programs, small-capacity reduction and full theorems are outside the current Lean chain. No human peer review or venue replay is claimed. No submission or public repository update was made.

## Reproduce

From the extracted renyi-cutoff directory use Python 3.11 or newer, C++17 with ordinary floating-point semantics, pkg-config, MPFR, GMP and Lean 4.36.0. If needed, export LEAN_BIN as the absolute path of that compiler. No Python packages or network access are required. The cumulative replay works sequentially.

~~~sh
shasum -a 256 -c SHA256SUMS
sh replay-cutoff.sh
~~~

For just the new work, the following commands assume the prior results in the companion notes.

~~~sh
sh cutoff-bands/replay.sh
sh cutoff-roots/replay.sh
python3 -B cutoff/pressure.py
python3 -B cutoff/outlier.py
python3 -B cutoff/blocks.py
sh columns-lean/verify.sh
sh rigidity-lean/verify.sh
(cd cutoff-roots && tectonic --only-cached roots.tex)
(cd cutoff && tectonic --only-cached pressure.tex && tectonic --only-cached effective.tex && tectonic --only-cached outlier.tex)
~~~

The last two commands require a populated Tectonic cache. The older [review map](all-d-review.md) gives prior dependencies and individual proof scopes.
