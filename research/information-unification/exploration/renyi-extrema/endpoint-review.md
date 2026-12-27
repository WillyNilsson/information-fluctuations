# The first unrestricted equality occurs at 425

Unpublished research record for Willy Nilsson, 26 December 2026. Start with the [six-page proof](low/endpoint.pdf), the [four further dimensions](low/neighbors.md) and the [uniform restriction on large counterexamples](low/single.md). Earlier reports in this packet record the state when each was written. Their open-case lists are superseded by this one.

## What is established in the working proof

The order-two, small-capacity optimization in [v4, equation (33)](https://certxiv.org/abs/certxiv:2612.00086v4) allows arbitrary scales. For \(425\le d\le429\) its value is
\[
  K_1(d)=B_{d-1}=\frac{d-2-1/(d-2)}{\log(d-2)}.
\]
At 425 this is between 69.9473462869 and 69.9473462870. The best 423-column relaxation is below 69.94730712, so the gap exceeds 0.00003916. At every \(3\le d\le424\) the earlier explicit witnesses strictly beat the corresponding \(B_{d-1}\), with \(B_2=2\). Thus **425 is the first equality**. A later departure and return has not been ruled out.

In simple terms the candidate at 425 uses 424 equally weighted patterns. Each has one large entry, in a different position. The last concern was that an additional pattern with only small entries might let the other patterns do better. The new proof shows this would make one whole column harmful. Dropping that column, preserving all other averages and filling the unused cost would improve the purported optimum.

| Range | Result |
|---|---|
| 3 through 424 | The competing design wins against the proposed formula, by explicit [witnesses](all-d/crossover.pdf). |
| 425 through 429 | Exact unrestricted equality, including classification after support reduction. |
| 430 through 552 | The number of rare columns is forced. The optimal value with arbitrary scales is still open. |
| Every \(d\ge425\) | Equality in the equal-scale family. An unrestricted improvement would require [scale ratio above 1.30](cutoff/pressure.pdf). |
| \(\log(d-1)\ge20\) | A saturated maximizer with an all-low row would require at least two highs below \((d-1)/2\). |
| \(\log(d-2)\ge1024\) | Earlier [unrestricted eventual equality proof](cutoff/effective.pdf). |

## What changed in the proof

1. [Earlier reduction](extreme/reduction.pdf) and [review](low-support-review.md) supply the support identities and constraints. The smallest-price column is singled out. The [charge lemma](low/charge.md) bounds its effect on every other high row, including those whose multipliers approach two.
2. [The additional-high check](low/extra.cpp) gives each further high with shifted multiplier below nine a loss of at least .0056 after the shared correction. [The remaining pair comparison](low/local.cpp) keeps the opposite correction exactly. Equations (4)–(6) of [the source](low/endpoint.tex) combine the estimates without discarding the probability of the low row.
3. [Scalar.lean](stability-lean/Scalar.lean) proves that the resulting inequalities at 425 leave zero further exceptions. The cost and mass bounds then allow the [deletion inequality](low/deletion.md), proved by exact rational comparisons. It gives a negative column gain bounded above by \(-.002p_0(H_a-1)^4\) before multiplication by its positive scale.
4. The proof at 426–429 reruns the signed and centered comparisons with the actual dimension. The adjacent-dimension tests are separate from the proof at 425. [The large-alphabet argument](low/single.md) uses contact equations to force enough probability on the two exceptional rows when all other highs are large. It needs no assumption of a bounded scale ratio.

The [integrated review](low/integrated-review.md) and [second review](low-slack-review.md) record the scope of the AI checks. The latter also gives a separate estimate for dropping multiple columns. Two reviewers found a lower endpoint used where an upper endpoint was required in one earlier exclusion calculation. [The corrected test](extreme/constants.py) passed again. The original standalone archive was preserved. The correction does not change the result.

## Verification and reproduction

Python 3.11 or newer, C++17, pkg-config, MPFR, GMP and Lean 4.36.0 are used. The tests can run offline. From the extracted packet root, with LEAN_BIN set to the absolute path of Lean 4.36.0 if it is not the default, run

~~~sh
shasum -a 256 -c SHA256SUMS
sh replay-endpoint.sh
~~~

The three stages may also be run separately.

~~~sh
sh replay-extreme.sh
sh low/replay.sh
python3 -B low/neighbors.py
~~~

The [cumulative replay](renyi-endpoint-base.txt) passed. The [new checks](renyi-endpoint-checks.txt) passed with 6,446 charge boxes, 5,884 additional-high boxes, 3,146 pair rectangles, 2,079 tail boxes and 100 rational deletion intervals. The [adjacent runs](low/neighbors.txt) and [stricter price check](low/price-log.txt) passed. The proof PDF builds with Tectonic from low/endpoint.tex. These checks use directed bounds or exact rational arithmetic for the proof inequalities. Floating-point search proposals are checked separately.

The [new Lean package](stability-lean/README.md) compiles eight modules and checks 41 axiom reports, of which 18 are new. All 41 use only propext, Classical.choice and Quot.sound. Four modules are unchanged local copies. The proof of the scalar implication and the earlier localization algebra are formal. The optimization reduction, analytic bounds and interval programs remain outside Lean. Separate AI reviews do not establish independent human verification. No submission or public release was made.

## Feedback for further research

The next target is a dimension-uniform control of *several* exceptional columns. The coefficient \(G\) in the endpoint proof is paid for by a corresponding term from the pair inequality. Losing that term before charging the exceptional columns spoils the bound. A useful next test would derive dimension-dependent coefficients from the exact central Hessian and impose contact restrictions before maximizing over pairs. The [3,000-column example](counting-audit.md) already falsifies a direct continuation of the earlier fixed comparison. It is a counterexample to a proof method only.

For a revision the defensible lead is the unrestricted endpoint, the next four exact values and the separate eventual theorem. The permanent cutoff remains a conjecture. The [earlier literature review](novelty-cutoff.md) identifies the classical Potts coefficient and precedents for the construction. This increment investigates the unrestricted upper bound. It makes no new priority claim.
