# Finite support reductions at a capacity-achieving prior

This directory supplements [the main proof](../uniform/classification.tex).
The files cover four topics.

* The Lean development proves finite support reductions, the transfer to either rectangular budget and equality consequences. It also proves a separate fixed-capacity comparison for arbitrary separable utilities.
* [The witness check](witness.md) proves existence of each of the 423 symmetric candidates in a different coordinate system with integer interval arithmetic. It checks the three sets of numerical values used in the relaxed and finite-capacity branches.
* [The conic reduction](dual.md) and six additional Lean modules address the separate problem with an input budget and unrestricted output count. They give a compactification in writing, formal duality for a full basis and the elimination of quadratic columns in a full basis whose cost multipliers are all at least two.
* [The review](review.md) records the further mathematical checks and their limits.

## Offline replay

From the package root, with Lean 4.36.0 on the path, run

~~~sh
sh uniform-check-lean/verify.sh
sh uniform-check-lean/crosscheck.sh
~~~

The first script also accepts `LEAN_BIN` as an absolute path. It builds the existing [Profiles.lean](../dimension-lean/Profiles.lean) and then all 23 modules below in a fresh temporary directory. They import Std and the local modules only. It sets `LEAN_NUM_THREADS=1`, passes `-j1`, checks for warnings and requires 93 reports on the new modules. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The earlier Profiles module has three further reports. See [the transcript](verify.log).

The second command requires C++17, pkg-config, MPFR, GMP and Python 3. Direct `python3 -B uniform-check-lean/witness.py` runs the independent arithmetic without the optional comparison of root boxes. See [the second transcript](crosscheck.log).

## The mathematical statements

Work over a linearly ordered field. All active index sets are finite lists without duplicate labels. A channel has positive weights \(p_i,q_j\), likelihood ratios \(R_{ij}=W_{ij}/q_j\), row sums one, output law \(pW=q\) and a positive common row cost
\[
  \sum_j q_j\varphi(R_{ij})=C.
\]
Assume that \(\varphi(1)=0\) and \(\varphi(t)>0\) for \(t\ge0,\ t\ne1\). For Shannon capacity one takes \(\varphi(t)=t\log t-t+1\), continuously extended to zero. Stationarity at an optimal prior and the information-radius identity supply the row condition and its converse in the written argument. The Lean input `Channel` contains the row condition explicitly.

For \(M=\sum_{ij}p_iq_jR_{ij}^2\), the theorem `SparseLaw.rectangular` proves
\[
   M-1\le BC
\]
whenever the number of inputs or the number of outputs is at most \(b\), **assuming** the exact profile bound \(K_1(b+1)\le B\). The profile bound is `Endpoint` in [Exact.lean](Exact.lean), using the earlier definition `Dimension.Profile.ExactAt`. For the output-limited case, vary row weights preserving the paired means. Normalization follows from the stochastic rows. For the input-limited case, discard uninformative columns and vary \(q_j/C\) preserving exact costs. Here the resulting sparse profile need not represent a normalized channel at the original \(C\). In both reductions at most \(b\) active entries suffice in the reduced list. Zero padding gives an exact profile in dimension \(b+1\).

For equality, `MaxShape` assumes the classified permutation shape for maximizing profiles with at most \(b\) active input rows. In the main theorem's range \(b\ge424\) the constants are
\[
 H=b-1,\qquad L=1/(b-1),\qquad T=(b-2)\log(b-1).
\]
The transfer uses \(L<H,\ H\ne1,\ \varphi(L)<\varphi(H)\),
\(H-L=b(1-L)\) and \(T=\varphi(H)+(b-1)\varphi(L)\), where needed. At most \(b\) inputs then forces precisely \(b\) equiprobable inputs, one high per informative column and total output mass \(C/T\) for each group with the same high. With at most \(b\) outputs there are precisely \(b\) outputs of mass \(C/T\) each. Every active row has one high. Grouping by high position gives prior mass \(1/b\) and \(bC=T\). The Lean proof returns a sparse maximizing witness for **each** retained index, handling repetitions in the original broad alphabet.

## A related support theorem for all capacities

For any finite-valued function \(f\), put \(J_f=\sum_{ij}p_iq_j f(R_{ij})\). The four modules from Utility through Ratio prove three conclusions directly from the channel data. These require no assumption on a limiting optimization.

1. With \(a\) outputs one can reduce to at most \(a\) inputs of the same original channel without changing \(C\) or \(q\), and with \(J_f\) weakly larger.
2. With \(b\) active inputs one can reduce to at most \(2b\) outputs, preserving the prior and cost and keeping \(J_f\) at least as large. The retained likelihood columns do not change. At fixed ratios the weights \(y_j\) on these columns solve
   \[
     \sum_j y_j R_{ij}=1,\qquad \sum_j y_j\varphi(R_{ij})=C
   \]
   for each input \(i\). Summing the first equations against \(p\) gives \(\sum y_j=1\). Thus there are only \(2b\) equations, and \(J_f\) is linear in \(y\). This differs from the \(b\)-column transfer above because this reduction keeps a genuine normalized channel at the original capacity.
3. For each \(0<c<C\), the same prior can achieve cost \(c\) with at most \(2b\) outputs and
   \[
     (J_f(C)-f(1))c\le (J_f(c)-f(1))C.
   \]
   First keep the original output with probability \(c/C\) and erase it otherwise. This gives equality before the preceding compression. The statement is pointwise for individual channels. Taking suprema shows that the best excess utility per capacity is nonincreasing when the output budget is at least \(2b\). No attainment hypothesis is needed. It applies for example to \(f(t)=t^\alpha\) with positive \(\alpha\), including order two.

These are elementary finite support arguments. No claim of priority or optimality of the cardinality \(2b\) is made.

## Formal proof map

| Modules | What the kernel checks |
| --- | --- |
| [Pairing](Pairing.lean), [Kernel](Kernel.lean) | Finite sums, exchange of order, arbitrary wide matrices have an active null direction by elimination |
| [Wall](Wall.lean), [Move](Move.lean), [Compress](Compress.lean) | A nonnegative system whose columns are seen in some test admits the ratio step, orientation preserving a chosen index on ties, shrinking support by induction, transfer of bounds and equality witnesses |
| [Exact](Exact.lean), [Input](Input.lean), [Output](Output.lean) | Embedding into the original exact profile with zero quadratic directions, pruning silent columns, row reduction with automatic normalization |
| [Channel](Channel.lean), [Rectangular](Rectangular.lean) | Normalization from actual \(W,p,q,C\), score identity, rectangular upper bound and equality witnesses |
| [Pattern](Pattern.lean), [Group](Group.lean), [Lift](Lift.lean) | Conditional equality pattern transfer, grouping repeated columns or rows and fixing the cost in the output-limited case |
| [Utility](Utility.lean), [Twice](Twice.lean), [Erased](Erased.lean), [Ratio](Ratio.lean) | Fixed-capacity reductions for both alphabets, exact erasure and monotonicity on reducing capacity |
| [Basis](Basis.lean), [Dual](Dual.lean) | Reduction to independence, inversion of square bases, separation of rows, dual inequality simultaneously for every admissible generator |
| [Cubic](Cubic.lean), [NoQuad](NoQuad.lean) | Polarization of a vanishing cubic, missing owner and exclusion of all unsigned full bases containing a quadratic column |
| [Signed](Signed.lean), [Owners](Owners.lean) | Unique signed exception from the Hessian, positivity in the presence of the cubic constraint, the one-price test and owner counting |

All statements use namespace `SparseLaw`. The proof of `compress` uses a finite matrix pivot to produce a nonzero null vector. A positive entry exists in either orientation, because every column is detected by some nonnegative constraint. Choose the sign to improve the objective or keep a prescribed active index on a tie. The first ratio step removes at least one entry and keeps all constraints exactly. Iterating proves the transfer without importing a polytope decomposition theorem.

The optimization assumptions `Endpoint` and `MaxShape`, the analytic meaning of the entropy function and the numerical verifiers are outside this Lean development. Running Lean on these modules alone does not establish a value of the cutoff.

## Scope of the duality modules

[The written note](dual.md) supplies the analytic steps and the use of dimension bounds. These are the precise interfaces to Lean.

* The theorem `endBasis` strengthens `compress` by removing dependencies even in a square or narrow system. It can keep a designated active column on ties. `basisDual` assumes the column family on the chosen support is square and independent and its coefficients are positive. `OptimalAdd` is the hypothesis that reweighting those columns and adding any one permissible new generator cannot improve the value. The theorem constructs a supporting vector whose entries in the application are \(p_i s_i\).
* `Unsigned.noQuadratic` takes the cost and first-variation equations and the scalar facts summarized in `Unsigned`. An ordinary column is indexed by its high owner. A quadratic column is marked by \(\mathrm{none}\). The hypotheses say that the low maximizes the priced gain, the high on a multiplier-two row is strictly below that low maximum, and lows at the same multiplier agree in cost. The condition `Cubic` is the vanishing third variation on centered directions supported on the multiplier-two rows. Polarization in a two-point direction proves equal squares on those rows without a separate count of them. The proof eliminates even multiple quadratic columns at once.
* `Hessian.exceptional`, `reciprocal` and `Hessian.signedPositive` give the algebraic sign reduction from the supplied second and third variations in the signed case. `onePrice` checks the monotone rescaling argument with the price already squared and the contact value shifted by \(1/4\). `allOwners` takes the scalar low maximum and the uniqueness of a qualifying high owner at a given row as hypotheses, then forces every row to own a contact by first variation and counting. The scalar derivative tests leading to these hypotheses are written arguments in [the conic note](dual.md).
* The normalized analytic functions, compactness, admissibility of infinitesimal variations, signed contact exclusions and the ordinary interval comparisons are outside the Lean development.
