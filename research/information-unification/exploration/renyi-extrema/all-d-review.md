# When the optimal rare-output design changes

**Research record, 26 December 2026.** Unpublished. The scope is the classical order-two likelihood moment, a Shannon-capacity-achieving input law, at most \(d\) symbols on each side and capacity tending to zero in nats. The definition and result appear on the first page of the [large-alphabet proof](all-d/exact-large.pdf). Here \(K_1(d)\) measures how quickly the best moment grows above one as capacity increases from zero.

## What survived

The four- and five-symbol optima held up in the independent checks. Their proposed extension to every alphabet is false. When the alphabet is large enough, the best design spends its final available dimension on another rare signal. At four and five symbols that dimension is better spent making two small opposite adjustments to ordinary outputs.

The new general result in this packet is the following written theorem, conditional on the companion proofs. For every sufficiently large integer \(d\),

\[
K_1(d)=B_{d-1}=\frac{(d-1)(d-3)}{(d-2)\log(d-2)}.
\]

The maximizing limiting profile is unique up to relabeling and merging identical rows. It has \(d-1\) equally scaled rare outputs. An actual channel realizing the slope mostly reports an erasure. Otherwise it reports the input with probability \((d-2)/(d-1)\) and spreads the remaining probability uniformly over the wrong answers. The last page of the proof gives the precise probabilities and capacity calculation. This realizes a lower bound at positive capacity. The matching upper theorem concerns the limit at zero.

**What remains open.** The proof does not give a numerical starting dimension for the unrestricted formula. Exact unrestricted optima in each intermediate dimension starting at six remain to be established. In particular there is no proof here that the first unrestricted switch is at 425, or even that there is only one switch. The critical question is whether unequal scales can beat both known constructions at intermediate dimensions. Other orders in higher dimensions and exact optimality at fixed positive capacity are separate questions.

## What 425 means

Write \(E_k\) for the best limiting coefficient with \(k\) equally scaled rare outputs and one extra dimension to absorb unused cost. All row laws are allowed. The equal-scale model, which also allows the final dimension to become a rare output, has value \(E_{d-2}\) through 424 and \(B_{d-1}\) from 425 onward. At 425 the rational checks give

\[
 E_{423}<69.94731<69.94734628<B_{424}<69.94734629.
\]

Thus even perfect optimization of the former symmetric design loses. This counterexample applies to the proposed universal formula regardless of whether a third design does better. The restricted transition is exact. The unrestricted large-alphabet theorem uses a different, asymptotic argument.

## Proof map

1. [Finite profile theorem](optimum/optimum.pdf), [dimension and support arguments](generalization/orders.pdf), and [leading asymptotic](generalization/large-d.pdf). These are the earlier written inputs. The [four- and five-symbol report](renyi-higher-review.md) records the exact small roots and dependencies.
2. [Equal-scale comparison](all-d/crossover.pdf) and [rational certificate](all-d/crossover.py). This paper proves the transition and \(E_k-B_k\sim 2\log^2 k/k\). The scalar inequality is a consequence of the critical Curie–Weiss–Potts free energy in [Gandolfo, Ruiz and Wouts, Eq. (2.3) and Theorem 2.3(v)](https://arxiv.org/pdf/0811.2735#page=3). Section 2 gives a direct proof. The older [literature record](novelty-renyi.md) predates the new large-alphabet argument. No priority claim is made for the scalar bound or the new theorem.
3. [Rigidity with slack](all-d/rigidity.pdf) proves that a maximizing relaxed law with a row of cost below one eventually has equal scales. Its conclusion about the number of rare outputs holds even before the next two steps.
4. [Compatible prices](all-d/price-extension.md) and [excluding fully binding relaxed maximizers](all-d/noslack.pdf) show that for large \(k\), allowing unequal scales in that relaxation gives exactly \(E_k\) including the baseline two. This yields a strict deletion penalty for each column of the true saturated optimizer. The [review](all-d/noslack-review.md) discusses this step.
5. [Exact large-alphabet proof](all-d/exact-large.pdf), including [the boundary and multiplier argument](all-d/interiority.tex), treats the equality constraint on each row. Here the multipliers can have either sign. A strict column inequality, estimates for the contribution of exceptional rows, exclusion of repeated high entries and a final comparison of pairs of columns force equal scales. This resolves the large-dimension uncertainty left by the preceding notes. The finite threshold checks for 425 are unnecessary for this last result.

## Reviews and Lean coverage

* [Stationary-equation review](all-d/stationary-review.md) checks the variational reduction, independent high-precision roots and a rerun without ordering shortcuts. The decimal enclosures remain \(2.62816982421<K_1(4)<2.62816982422\) and \(2.91991795664<K_1(5)<2.91991795666\).
* [Saturated-case review](all-d/saturation-review.md) checks 22,335 scale tuples and reconstructs 413,556 table entries. One direct endpoint hits its threshold. The separate lower witness supplies the strict separation. No uniform positive separation over all finite scales is claimed.
* Three AI reviewers checked the final large-alphabet argument using the cited inputs. Two also contributed to intermediate steps. They checked the signed multiplier identities, boundary cases at zero, repeated columns and contraction. Their reviews found no substantive error. This is not human peer review or a kernel verification of the full theorem.
* [Six saturation modules](saturation-lean/README.md) formalize the algebra that turns the scalar bounds and finite tests into the averaged profile bound. [Potts.lean](potts-lean/README.md) proves the competitor formula for arbitrary finite sizes and the averaged saturated comparison with scalar assumptions explicit. The new packages contribute 17 selected axiom reports. Including the earlier material there are 23 Lean modules and 75 selected reports. These reports check the dependencies of declarations. They do not prove that the formal hypotheses hold for the real logarithm, interval tables or the analytic limiting problem.
* The asymptotic proofs, including supporting planes, multiplier calculus and the uniform estimates, are written mathematics. The interval programs operate outside Lean. No part of this packet has been submitted to certXiv. V5 remains on hold.

## Clean replay

Use Python 3.11 or newer, C++17 with ordinary floating-point semantics, pkg-config, MPFR, GMP and Lean 4.36.0. No Python dependencies are required. Set LEAN_BIN to an absolute path if needed. From the extracted renyi-all-d directory run

~~~sh
shasum -a 256 -c SHA256SUMS
sh replay-all-d.sh
~~~

This runs the previous checks, the rational comparisons, twelve positive-capacity channel examples and all six Lean packages sequentially. For a shorter replay or a PDF rebuild use

~~~sh
python3 -B all-d/crossover.py
python3 -B all-d/channel.py
sh saturation-lean/verify.sh
sh potts-lean/verify.sh
(cd all-d && for f in crossover rigidity noslack exact-large; do tectonic --only-cached "$f.tex" || exit 1; done)
~~~

Tectonic needs a populated local cache for offline PDF builds. The [earlier report](renyi-higher-review.md) documents previous paper builds and the optional sanitizer run. The numerical examples check implementation of the witness. Optimality relies on the proofs above.
