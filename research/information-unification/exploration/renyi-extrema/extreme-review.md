# The 425-symbol question after the signed comparison

Unpublished research record for Willy Nilsson, 26 December 2026. Start with the [new eight-page proof](extreme/reduction.pdf) and the [earlier counting proof](unequal/counting.pdf). The [TeX source](extreme/reduction.tex) gives the analytic interfaces to the programs. The [support argument](support-audit.md) and [negative-multiplier reduction](negative-axis.md) are part of the proof. The final parameter choices in the eight-page proof supersede the exploratory paragraph at the end of the latter note. Earlier status reports are historical.

## What is settled

| Question | Finding | Evidence |
|---|---|---|
| Can unequal scales help in the 423-column relaxation? | Every maximizer has equal scales. The slope lies strictly between 69.947307099 and 69.94730712. | Sections 2–6, [rational constants](extreme/constants.py), [localized slack test](extreme/stability.py) |
| Could fewer rare outputs win at 425 through 552? | No. An optimum needs all \(d-1\) available rare outputs. | Sections 6–7, [interpolation and endpoint checks](extreme/continuation.py) |
| What if each row has a ratio above one at 425? | The symmetric construction attains the exact optimum under this condition on an unrestricted optimizer. The proof allows one column to have two highs, even when a shifted multiplier is negative. | Sections 2–5, [signed audit](signed-audit.md) |
| What would a better optimizer require? | At 425, after weight reduction, one row lies below one everywhere, each of the other 424 rows has its own high, and the ratio of extreme scales exceeds \(2350/99\). | Section 8, [independent support review](support-audit.md) |
| Is the permanent unrestricted cutoff 425? | Open. The formula already fails for \(3\le d\le424\). The equal-scale transition is 425. The earlier unrestricted eventual bound is \(\log(d-2)\ge1024\). | [Crossover](all-d/crossover.pdf) and [eventual theorem](cutoff/effective.pdf) |

In the relaxed problem the exact statement is \(2+R(423)=E_{423}\). The decimal interval encloses that value. The witness with a zero slack row is slightly suboptimal. In the actual maximizing reduced law the slack row has positive, extremely small entries. The unrestricted 425-symbol problem also allows the larger saturated family. The figure \(B_{424}\approx69.9473462869\) remains a lower bound for that problem.

## Feedback for the next research conversation

The missing case has 424 high rows and an all-low row. Its unshifted cost multiplier is negative. The shifted multiplier may still be positive. The origin is a separate boundary possibility. Do not apply a nonnegative-multiplier relaxation directly to that row.

The [minimum-price argument](support-audit.md) shows that the high at the least price satisfies \(\lambda_a\le s_a-2\). It also gives an upper bound on the signed contribution of the two exceptional rows to the mean. Removing those rows changes every column balance. The error bound contains inverse multipliers on the remaining rows and can exceed the separation of just over \(0.00003916\). A productive next test would be to use the exact square remainder from Section 6 to pay for this error while also restoring the balance equations. The localization gap in [stability.py](extreme/stability.py) applies to a stationary optimizer with slack. It has not been shown for a law obtained by deleting rows from another problem.

For the uniform problem, the [counting audit](counting-audit.md) gives a rational disproof of the old pointwise comparison at 3,000 columns. The example fails a proof inequality and does not specify a better channel. Extending the dimension interval in Section 7 also requires a comparison for the larger saturated family. No monotonicity of the winner in the dimension has been established.

## Verification and scope

The initial, clipped and signed comparisons used 9,144 ordinary rectangles, a separate local Hessian and clipping check, 2,936 mixed-price rectangles and 11,883 signed checks including intercepts. The [additional support check](support-check.cpp) used 16,347 boxes. The [recorded replay](renyi-extreme-replay.txt) also contains the tightened slack and nine dimension endpoints. Interval margins certify intermediate inequalities. They should not be read as differences between channel values.

Two new Lean packages cover the [slack comparison](slack-lean/README.md) and [row-specific correction](clip-lean/README.md). Together they add four distinct source modules and 26 new axiom queries. Both packages also include unchanged local copies of the previous Count and Pair modules. Lean checked the finite algebraic implications. The analytic input inequalities, the full profile reduction and directed computations remain outside Lean. Separate AI reviewers checked the arguments. There is no independent human review or claim of publication priority. The [previous literature assessment](novelty-cutoff.md) distinguishes the known scalar Potts inequality from the channel optimization. No new literature search was used for this proof increment.

## Reproduction

Use Python 3.11 or newer, a C++17 compiler, pkg-config, MPFR, GMP and Lean 4.36.0. If needed, set LEAN_BIN to the absolute path of that compiler. From the extracted renyi-extreme directory the first two commands verify the bundle and run all checks. The remaining block runs the new increment alone.

~~~sh
shasum -a 256 -c SHA256SUMS
sh replay-extreme.sh
~~~

~~~sh
sh slack-lean/verify.sh
sh clip-lean/verify.sh
sh extreme/replay.sh
python3 extreme/constants.py
python3 extreme/stability.py
python3 extreme/continuation.py
~~~

To rebuild the research note with Tectonic, run the following in the packet root.

~~~sh
cd extreme
tectonic reduction.tex
~~~
