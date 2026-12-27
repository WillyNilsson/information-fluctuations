# Four and five symbols at order two

Start with the [new proof](higher/higher.pdf), [literature review](novelty-renyi.md) and [stationary equations](higher/README-stationary.md). This is an unpublished research packet for Willy Nilsson. It extends [v4, equation (33)](https://certxiv.org/abs/certxiv:2612.00086v4). The earlier notes in this packet give prerequisites and explain which claims were open at that stage.

## What changed

We are optimizing the first rate of growth of a likelihood moment as the capacity of a classical channel approaches zero. Capacity is in nats. The input probabilities must be optimal for Shannon information. The two budgets below each bound both the number of inputs and the number of outputs.

| Budget | Previous order-two bounds | New characterization | Strict interval for the slope |
|---|---|---|---|
| 4 | 2.62816 to 2.862 | 2 plus the V coordinate of the unique 13-variable root in the stated box | 2.62816982421 to 2.62816982422 |
| 5 | 2.91991 to 3.249 | 2 plus the V coordinate of the unique 19-variable root in the stated box | 2.91991795664 to 2.91991795666 |

The unique root defines each value exactly. The decimal interval indicates where it lies. In both cases the best limiting design uses equally scaled rare signals, one high row for each of those signals and a pair of rows with opposite small adjustments. We derived the equations allowing unequal signals. Uniqueness forces the equality. The profile is unique up to relabeling, which does not imply uniqueness of channels realizing its limit.

An alternative design can use up the entire cost on rare signals. Every such finite profile scores strictly lower, yet it can approach the optimum arbitrarily closely. The distinction between a maximum and a supremum matters in the exclusion argument.

These results apply at order two. The [ternary result](generalization/orders.pdf) handles all orders above one through two. The exact answers at other orders in dimensions four and five are still open here. The arguments concern limiting slopes, not a sharp envelope at a prescribed positive capacity.

## Evidence map

1. [Profile theorem](optimum/optimum.pdf), Theorem 1. This converts the channel limit to a finite model and constructs channels at prescribed small capacities. [The earlier bounds](renyi-note.pdf) answer the tightness question separately.
2. [General orders](generalization/orders.pdf), Theorems 1 and 4 and Section 7. These supply the single-column bound, structure and attainment of the relaxation, and explicit feasible lower examples. The earlier intervals in Section 7 are superseded by the new paper.
3. [New note](higher/higher.pdf), Section 2. The optimum must be stationary as each scale varies. The probability adjustment is justified by strict diagonal dominance. The [directed root calculation](higher/stationary.cpp) retains all permutations of the surviving boxes before testing uniqueness. The 13 by 13 and 19 by 19 interval systems both passed. The proofs use the actual supporting prices. Symmetry was not imposed to perform the search.
4. Sections 3 and 4. [Transfer](higher/transfer.py) proves the numerical inequalities on 403 closed intervals. [Scale enumeration](higher/bands.cpp) covers 22,335 sorted boxes, including zero and infinite endpoints. Of these, 18,647 passed directly and 3,688 were delegated to the transfer proof on its stated domain. The test for transfer requires a largest scale of at least one as well as a sum of the others at most one quarter. This restriction is important. The sum condition alone was not used to justify the last-scale hypothesis.
5. [Finite-channel experiment](higher/channels45.py). Twelve high-precision examples check positive row entries, stochasticity, the output law and equal row divergences. At capacity 10⁻⁴⁸, the slopes are about 2.6281698242110 and 2.9199179566393. These examples illustrate approach to the limits. They are separate from the proof of optimality.
6. [Growing alphabet](generalization/large-d.pdf). This separate result gives the second-order gap uniformly over positive capacities for fixed order. The new small-dimensional calculations do not rely on the growing-alphabet theorem.

## Lean coverage

All four standalone packages use Lean 4.36.0 and its standard library. The 16 modules together have 58 selected axiom reports, 45 of them new. They can be built sequentially on one thread. The packages expose the analytic and arithmetic conditions they take as inputs.

| Folder | Modules | Checks | Scope |
|---|---:|---:|---|
| [optimum-lean](optimum-lean/README.md) | 5 | 13 | Earlier fixed-scale construction, pricing, reweighting and tail arguments |
| [orders-lean](orders-lean/README.md) | 5 | 21 | General-order ternary pricing and averaging, with explicit scalar and interval assumptions |
| [dimension-lean](dimension-lean/README.md) | 5 | 22 | Strict increase by adding a dimension, given elementary field and function laws and bounds on the old and new optimization |
| [higher-lean](higher-lean/README.md) | 1 | 2 | From stationarity to the multiplier expectation and column correction identity for arbitrary finite laws |

The limiting argument, existence and supporting-plane analysis, differentiation, analytic inequalities, coverage of the numerical enclosures and interval root isolation are outside the full Lean proof chain. The new result is a computer-assisted mathematical proof with partial formalization. No end-to-end kernel verification or independent human review has taken place. The earlier article's certification does not extend to this packet. A future revision needs a compatible toolchain and a precise map of theorem coverage.

## How to reproduce

Install Python 3.11 or newer, a C++17 compiler with ordinary floating-point semantics, pkg-config, MPFR, GMP and Lean 4.36.0. No Python packages, network access or hosted computation are required for verification after installation. Run these commands from the extracted directory.

~~~sh
shasum -a 256 -c SHA256SUMS
sh replay-renyi.sh
sh higher/replay.sh --sanitize
~~~

For a standalone Lean installation set LEAN_BIN to the absolute path of the compiler. To replay only the new higher-dimensional checks use the next commands. This shorter replay assumes the two companion notes.

~~~sh
sh higher/replay.sh
python3 -B higher/channels45.py
sh higher-lean/verify.sh
~~~

To rebuild the PDFs use Tectonic. When its cache is populated the additional option --only-cached works offline.

~~~sh
tectonic renyi-note.tex
(cd optimum && tectonic optimum.tex)
(cd generalization && tectonic orders.tex && tectonic large-d.tex)
(cd higher && tectonic higher.tex)
~~~

The numerical search, theorem derivations and independent audits used Codex and AI sub-agents. Credit the referee observations documented in the earlier notes. The [prior-art review](novelty-renyi.md) distinguishes the most promising claims from restricted versions with older proofs. No publication priority is asserted.
