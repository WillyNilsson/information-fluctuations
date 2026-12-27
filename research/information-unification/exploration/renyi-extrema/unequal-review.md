# What changed at 425 symbols

Research record for Willy Nilsson, 26 December 2026. Unpublished. The [eight-page proof](unequal/counting.pdf), its [small-entry lemma](unequal/small.md) and its four interval programs plus one rational checker form a single computer-assisted argument. This record updates the [previous cutoff review](cutoff-review.md).

## Result

At 425 symbols the limiting optimization can use either 423 or 424 rare outputs. **Every unrestricted maximizer uses 424.** This rules out the former family as a global maximizer even when all its scales can change independently. It leaves the optimal scales in the 424-output family unresolved.

For 424 rare outputs the symmetric design attains \(B_{424}=(423-1/423)/\log 423=69.9473462869\ldots\). Its scale is \(1/(422\log423)\). If that score is beaten, every global maximizer must satisfy all three conditions below.

* Its largest scale exceeds 0.0015, more than 3.82 times the symmetric scale.
* Its smallest scale is below 0.000396. The largest divided by the smallest therefore exceeds \(125/33=3.7878\ldots\). The previous bound was 1.30.
* After reducing the support, there is a row with no entry above one or a row with an entry above one and a shifted cost multiplier \(s=m+2<6\). The proof handles repeated high entries when the multiplier condition holds.

A scale is the limiting ratio of the probability of a rare output to capacity measured in nats. The multipliers are attached to the row budget constraints in an optimal profile. The conditions concern **global optimizers**. A trial design that beats the symmetric score would force the existence of an optimizer with these properties. It need not itself have them.

The [minimum-scale proof](unequal/counting.tex) also establishes a uniform bound below 69.946 on all laws with 424 scales at least 0.000396, including arbitrary slack. The maximum-scale result uses stationarity at the unrestricted optimum.

## What remains open

The [earlier comparison](all-d/crossover.pdf) gives witnesses above \(B_{d-1}\) through 424, and the [effective theorem](cutoff/effective.pdf) gives unrestricted equality for \(\log(d-2)\ge1024\). Neither bound on the possible eventual cutoff has changed. We have no counterexample at 425 and no proof of unrestricted equality there or at every subsequent dimension. The new 423-column exclusion at the full optimum uses strict growth. It does not assert an independent upper bound \(2+R(423)<B_{424}\) for a hypothetical entirely binding relaxed optimizer.

## Proof map and verification

1. **Count rather than match rows.** Each column contributes one to a weighted sum of the high-row price gaps divided by an average low price. A column can have multiple high entries. The exact count then becomes a comparison of pairs of independent rows by completing a square. See Sections 2–3 of [counting.tex](unequal/counting.tex) and [the Lean reduction](count-lean/README.md).
2. **Smaller family.** Strict growth forces slack if this family maximizes the 425-symbol problem. The [separate reduction](unequal/small.md) bounds all high rows, using 548 verified intervals. Weighting each high row by its share of total multiplier above two absorbs the slack row. The [slack comparison](unequal/slack.cpp) proves a strict inequality on 2,424 rectangles with 4,238 cached corner tests. A second run at 69.94731 gives a gap above 0.00003628 to the symmetric 424-output design whenever the relaxed optimum has slack. It uses 2,672 rectangles and 4,520 cached corners with the same tail check.
3. **Larger family.** The [saturated comparison](unequal/pair.cpp) checks 5,673 rectangles and 11,322 cached corner tests. An interval Hessian proves the exact central equality. [Tail bounds](unequal/tail.cpp) cover the unbounded region in both comparisons with 3,217 boxes. The [rational scale checks](unequal/scale.py) include 2,698 intervals for the common-price estimate on the minimum scale. [Recorded results](unequal/checks.txt) include lower bounds on certificate margins. These numbers measure arithmetic inequalities inside the proof, not separation of the two optimal scores.
4. **Formal work.** [Pressure](pressure-lean/README.md) formalizes the extremal signs, finite contraction and equality steps. [Counting](count-lean/README.md) proves the finite column count, pairwise shortfall identity, conditional upper bound and equality criterion. Together they add five Lean 4.36.0 modules and 28 selected axiom checks. All 33 modules across the packet contain 124 such checks. The analytic input bounds, the interval code and the full profile theorem are still outside this formalization.
5. **Independent checks.** Separate AI reviewers checked the [earlier scale and large-dimension arguments](pressure-audit.md) and [six through eight symbols](d678-audit.md). The latter includes fresh feasible witnesses. A reviewer also checked the new pair kernels, signed multipliers, repeat exclusion and minimum-scale proof. A suggested positivity guard for the auxiliary quadratic bound was added and all proposed points passed. These checks do not constitute independent human peer review. The [prior-art review](novelty-cutoff.md) concerns the previous results. No priority claim is made for this increment.

## Focus for the research conversation

At 425 the useful target is a 424-column, cost-one profile with a very large scale and an exceptional row. Preserve possible repeated highs and signed multipliers. With an all-low row the equality \(Q=Q'=0\) there gives a constraint absent from the count. If every row has a high, a useful additional exact identity is \(P'(\lambda)=\sum p_i(H_i-u_i)\) over the highs in that column. Combining it with the gap count permits replacing \(P,\Delta_i\) by \(P+\theta P',\Delta_i+\theta(H_i-u_i)\) with one common coefficient per column and positive denominators. A proof would need to control those choices at small multipliers. For a permanent cutoff, separate estimates uniform in alphabet size are still required.

## Reproduce

Use Python 3.11 or newer, C++17 with ordinary floating-point semantics, pkg-config, MPFR, GMP and Lean 4.36.0. If needed, set LEAN_BIN to the absolute path of that compiler. From the extracted renyi-unequal folder run the following.

~~~sh
shasum -a 256 -c SHA256SUMS
sh replay-unequal.sh
~~~

For just the new increment run the following.

~~~sh
sh unequal/replay.sh
sh pressure-lean/verify.sh
sh count-lean/verify.sh
~~~

The C++ programs are compiled one at a time with contraction disabled. The Lean scripts use one thread and temporary build directories. To typeset the note with a populated local Tectonic cache, run the following.

~~~sh
(cd unequal && tectonic --only-cached counting.tex)
~~~

The [cumulative local replay](renyi-unequal-replay.txt) is supplied for comparison. No public repository, submission, author declaration or publication was changed.
