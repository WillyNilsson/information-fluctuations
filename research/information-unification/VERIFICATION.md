# Rényi fourth edition

The historical counts and logs below describe earlier snapshots. For this revision run `bash research/information-unification/tools/check-lean.sh` from the repository root. Consult the CI artifact for this exact commit.

The main inequality is `InformationUnification.Renyi.unit_envelope` in [RenyiUnit](lean/InformationUnification/RenyiUnit.lean). It allows every optimizer, including unused outputs. Its proof uses unit_row, unit_cost and strict_at_one. [RenyiBinary](lean/InformationUnification/RenyiBinary.lean) proves binary_lower, the matching small-capacity lower bound for every strictly smaller coefficient. The upper and lower theorems are the two inequalities defining the limiting coefficient. The paper explains their combination. Arbitrary unrelated declarations from Extensions do not certify these claims.

## Historical baseline

# Verification and limits of the certificate

## The formal result

The independent `InformationUnification` library is checked with the locked
**Lean 4.33.1** toolchain and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. The baseline contains
**807 public theorem declarations in 54 modules**, with **89 hashed proof
inputs**. Both the complete local verification and independent hosted
verification passed. The exact module counts and source hashes are in the
[local receipt](evidence/lean-local-receipt.json).
The [compiled statement catalogue](evidence/theorems.json) records every
public theorem's actual type and recursively collected axioms. Supporting
lemmas contribute to the count; it is not a count of scientific discoveries.

The strict build uses `autoImplicit=false` and `warningAsError=true`.
The recursive audit accepts only the standard foundations `propext`,
`Classical.choice` and `Quot.sound`; it examines private helpers and
definitions as well as public theorems. A separate fresh-kernel replay checks
the imported proof objects. The final input hash check detects source changes
during verification. Claim-reference validation checks that every formal
claim names a compiled declaration; semantic agreement also requires reading
that declaration's exact statement.

The [hosted receipt](evidence/hosted-ci-receipt.json) identifies the successful
GitHub Actions run and checked commit
`c12e44d469301191c494d3b801f0a79e4e64e7d0` in
`WillyNilsson/information-fluctuations`. Its compiled statements match the
local catalogue exactly. All three numerical outputs match the tracked
results byte for byte. The archived proof and numerical
artifacts preserve its raw evidence independently of GitHub's retention period.
The [hosted input manifest](evidence/hosted-inputs.sha256) binds verification
to file contents. A later documentation or evidence-packaging commit can
share these exact proof inputs; the named checked commit is never replaced
by an implied check of different source bytes.

The module families are:

| Modules | Coverage |
|---|---|
| `Core`, `SharpScalar` | Exact finite laws, Gibbs normalization, scalar and measure variance inequalities, all nonnegative exponential moments |
| `Quantum`, `Channel`, `Oscillation` | Actual complex spectral laws, logarithms, powers, state and ensemble resource bounds |
| `Qubit`, `QubitNoGo`, `PhysicalSharpness` | Actual fixed-contrast qubits, unbounded variance/information ratio, local lower necessity and exact large-background leading growth |
| `Canonical`, `TraceExponential`, `LocalCanonical`, `LocalEndpoint` | Actual canonical variance and spectral comparison; noncommutative exponential difference and derivative identities; exact local coefficient for every B>=0 with a dimension-independent upper bound |
| `TensorTesting`, `FiniteSample` | Binary quantum effects, actual tensor powers, finite-copy comparison and observation-scale limit |
| `InformationBudget` | Relative-entropy cost reweighting, zero-cell boundary, exact transfers, tail and fractional moment bounds |
| `Capacity`, `CapacityOptimality`, `CapacitySupport` | Strict order-two envelope, actual global optimality, inactive-input/unused-output restriction, exact binary witness |
| `CapacityOrders`, `CapacityIntegral`, `CapacityFractional`, `CapacityStrict` | Ordered-triple inequality, exact Stieltjes integrals and the strict finite classical envelope for every 0<t<=1 at positive capacity |
| `ClassicalErasure`, `ClassicalAsymptotics` | Actual erasure-channel capacity and profile; matching leading upper and lower constants, including a common bound on both alphabets |
| `ClassicalSymmetric`, `ClassicalSupercritical` | Fixed-size actual channels at exactly fixed capacity with unbounded moments for every t>1 |
| `QuantumClassical` | Exact diagonal embedding of actual information, Petz moments and global optimizers, including competing boundary priors; fixed-dimension quantum supercritical witnesses |
| `CapacityJensen` | Complete cost-distribution refinement at every actual classical optimizer, including the removable scalar center and unused outputs |
| `QuantumBudget`, `QuantumBudgetPSD`, `QuantumDimension`, `QuantumSupport` | Actual spectral likelihood laws, Donald decomposition, global capacity certificates and dimension bounds including singular averages |
| `QuantumFourier`, `QuantumSeparation`, `QuantumAsymptotics`, `QuantumLower` | Actual Fourier constructions at prescribed capacity, exact order-two maximum, binary separation and matching leading quantum upper and lower constants |
| `SmallCapacity`, `QuantumSmallCapacity`, `QuantumSmallLower` | Sharp fixed-dimension vanishing-capacity excess, with a uniform actual-ensemble upper bound and exact-capacity Fourier lower construction |
| `QuantumDepolarized`, `QuantumDepolarizedLimit` | Faithful Fourier family, exact capacity and profiles, physical bounds, convergence to purity, diverging interval width and separation at positive noise |
| `Frontier`, `FrontierDimension` | Noncommutative stationary algebra and an actual irreducible Hermitian-matrix dimension bound, including multiplicities and the commutant bridge |
| `FrontierBlocks` | Strict matrix-remainder positivity, trace normalization, actual block-log/exp identities, and a normalized block with at least the full quotient and inherited resource widths |
| `FrontierDilution`, `FrontierDilutionLimit`, `FrontierDilutionBoundary`, `FrontierEquivalence`, `FrontierZeroBackground` | Actual normalized-state dilution, boundary approximation and exact state/block threshold equivalence; the sharp zero-background state frontier |
| `LocalChannel`, `LocalChannelQubit`, `ChannelLimits` | Actual ensemble local bounds, globally capacity-achieving binary witnesses, exact local coefficients and matching large-background growth |
| `BoundaryMinimum`, `FrontierSaturation` | Actual Frechet-Hessian boundary minimum principle and scalar/probability-measure saturation comparison; the full matrix optimization chain remains written |

- [Lean entry point](lean/InformationUnification.lean)
- [Claim-by-claim scope registry](claims.json)
- [Claim-reference check](evidence/claims-validation.json)
- [Fresh kernel replay log](evidence/kernel.log)

## What the central statements actually say

### Sharp scalar and measure bounds

For a real likelihood law with $U\le M$ and $\mathbb E e^{-U}=1$,
the library proves

$$
\mathbb E U^2\le\kappa(M)\mathbb E U,\qquad
\operatorname{Var}(U)\le\kappa(M)\mathbb E U-(\mathbb E U)^2.
$$

Here $\kappa(M)=M^2/(e^{-M}-1+M)$ away from zero and $\kappa(0)=2$.
The defining integral kernel avoids a division-by-zero convention. Finite
laws and general probability measures are included; the latter state their
integrability hypotheses explicitly. The exact pointwise coefficient
optimality theorem is distinct from a finite-law supremum theorem.
For every $t\ge0$, the same kernel proves

$$
\mathbb E e^{tU}\le1+A_t(M)\mathbb E U,
\qquad A_t(M)=t+\frac{e^{tM}-1-tM}{e^{-M}-1+M},
$$

with continuous value $A_t(0)=t+t^2$.

### Quantum states and actual matrices

For arbitrary finite-dimensional positive-definite complex matrices
$\rho,\sigma$ with trace one, a scalar Loewner interval of width $B$
containing $\log\rho$ and a width-$\Delta$ interval containing
$\log\rho-\log\sigma$ imply

$$
V(\rho\Vert\sigma)\le\kappa(B+\Delta)D(\rho\Vert\sigma)
-D(\rho\Vert\sigma)^2.
$$

The declarations are
`InformationUnification.Oscillation.faithful_state_variance_bound`
and `faithful_state_petz_moment_bound`. The latter proves

$$
\operatorname{Tr}\rho^{1+t}\sigma^{-t}
\le1+A_t(B+\Delta)D(\rho\Vert\sigma),\qquad t\ge0.
$$

The logarithms and real powers are the actual continuous-functional-calculus
matrix operations. Positivity, trace normalization, spectral weights, both
likelihood normalizations and the first and second trace moments are proved.
There is no assumed bridge identifying an abstract scalar law with the
quantum matrices. Normalization is proved to force any contrast interval
to contain zero. The `Quantum` module also gives the one-sided formulation
with $\log\rho-\log\sigma\le M I$ and coefficient $\kappa(B+M)$.

The auxiliary law's mean and variance are $D$ and $V$; its raw second moment
is $V+D^2$. Higher raw moments are modular/Petz information moments,
generally different from $\operatorname{Tr}\rho L^k$ for
$L=\log\rho-\log\sigma$. The proofs preserve this distinction.

### Actual quantum ensembles

For any normalized nonnegative prior, faithful output states, common
background width $B$ and pairwise log-contrast width at most $\Delta$,
the library proves

$$
V_{\rm cq}\le\kappa(B+\Delta)I-I^2,\qquad
\sum_xp_x\operatorname{Tr}\rho_x^{1+t}\bar\rho^{-t}
\le1+A_t(B+\Delta)I.
$$

The actual average matrix is $\bar\rho=\sum_xp_x\rho_x$, and $I$ is
formally identified with the Holevo entropy difference. The variance includes
between-row mean fluctuations. Zero prior weights are allowed. The
operator-logarithm Jensen and pairwise-to-mixture steps are proved.

### The fixed-contrast obstruction

`InformationUnification.QubitNoGo.complex_state_variance_ratio_unbounded`
proves that, for every $a>0$ and every real threshold $R$, there exist
actual faithful complex $2\times2$ states with trace one,

$$
\operatorname{spec}(\log\rho-\log\sigma)=\{-a,a\},\qquad
D(\rho\Vert\sigma)>0,\qquad V/D>R.
$$

The qubit formulas and the real-to-complex logarithm, positivity, spectrum,
entropy and variance transfers are proved. This is a quantified statement
about actual quantum states, not only a scalar analogy.

### Classical order-two capacity envelope

`InformationUnification.Capacity.finite_classical_capacity_envelope`
proves the strict inequality

$$
M_1<1+C\frac{(d-1)^2}{d\log d-d+1},\qquad C>0,
\quad d=\min(|X|,|Y|),
$$

under the explicit balanced-channel certificate. The scalar majorant is
proved by an integral of a nonnegative square. Lean derives $d>1$, proves
both alphabet bounds, allows zero prior weights in the balanced certificate,
and proves the zero-capacity equality case.

Balance is formally sufficient for global Shannon optimality against every
competing prior, including those with zeros. The companion
`CapacityOptimality.capacity_envelope_of_interior_optimizer` derives the
same bound from actual global optimality of a strictly positive prior and
positive induced output law, without supplied row-balance equations.
Its proof uses a locally feasible two-sided simplex path and Fermat's theorem.
`CapacitySupport` then proves the complete generic support restriction:
inactive inputs and unused outputs are removed, arbitrary competing priors
are extended by zero, and actual global optimality and moments are transported.
Its final theorem applies directly to any globally optimal prior, with zeros
allowed, and returns the bound for the original alphabet sizes.

The exact binary witness has capacity $\log(5/4)$, optimal prior
$(3/5,2/5)$, a likelihood ratio $5/2>2$ and $M_1=11/8$. All these claims
are formalized. Its uniqueness observation is a written supplement.

### The complete classical fractional envelope

`CapacityFractional.capacity_envelope_of_optimizer` proves, for every actual
finite stochastic channel at a globally maximizing prior and every
$0<t\le1$,

$$
M_t\le1+C\frac{d^{1+t}-(1+t)d+t}{d\log d-d+1},
\qquad d=\min(|X|,|Y|).
$$

The displayed quotient is used for $d\ge2$. Zero capacity, including the
case $d=1$, is handled separately by the proof and gives moment one.
Zero likelihood cells and unused symbols are retained correctly. The
fractional branch proves both remainder representations by real Stieltjes
integrals, establishes their integrability, and derives the affine majorant
from the proved weighted-triple inequality. The final theorem does not
assume concavity or the target analytic inequality. This full-family result
is strengthened by `CapacityStrict.capacity_envelope_of_optimizer_strict`
to a strict inequality at every positive capacity and every $0<t\le1$.
The supporting affine slope is proved strictly positive; it multiplies
the unused information-cost budget to give a quantitative gap. The final
strict theorem includes arbitrary globally maximizing priors and unused
outputs.

`ClassicalErasure` constructs actual erasure channels with exact global
capacity $C$, and `ClassicalAsymptotics` proves the matching leading upper
and lower constants as alphabet size tends to infinity. The lower channel
has $N$ inputs and $N+1$ outputs. Its normalization using $N+1$ is also
proved, so a bound on both alphabets gives the same constant one.

`ClassicalSupercritical.fixed_alphabet_unbounded` proves that for
$0<C<\log N$ and $t>1$, square channels on `Option (Fin N)` attain exactly
capacity $C$ and exceed every prescribed moment threshold. Their globally
maximizing priors and induced output laws are strictly positive. Both the
alphabet size $N+1$ and the capacity stay fixed.

### Quantum capacity, dimension and the spectral boundary

`QuantumSupport.ensemble_likelihood_representation` covers arbitrary PSD
normalized states and any probability prior. It derives the support property
from the actual average matrix, including singular averages and zero input
weights. Its finite likelihood law preserves actual Holevo information and
every Petz moment with $t\ge0$.

`QuantumDimension.ensemble_orderTwo_le_dimension` proves $M_1\le d$.
`QuantumFourier` constructs actual rank-one matrices with global capacity
$H(q)$ and exact profile $M_t=\sum q_j^{1-t}$. The existence of a positive
spectrum at every $0<C\le\log d$ is proved by continuity and the
intermediate value theorem. Together they give the exact quantum order-two
maximum $d$; at zero information all nonnegative-order moments equal one.

The rational binary construction in `QuantumSeparation` has actual global
capacity $\log17-(16/17)\log16$ and moment two. It strictly exceeds the
classical moment for every channel with the same capacity and smaller
alphabet size two. The comparison includes arbitrary global maximizers.

`QuantumAsymptotics.eventual_quantum_upper_bound` proves that, for fixed
$C>0$, $0<t\le1$ and every $\varepsilon>0$, every sufficiently large
output dimension and every actual ensemble with information $C$ satisfy

$$
M_t\le(1+\varepsilon)
\frac{C^{1-t}d^t}{(\log d)^{1-t}}.
$$

This is the full uniform upper statement, not only the limit of a candidate
scalar formula. `QuantumLower` constructs actual globally capacity-achieving
Fourier channels at exactly the prescribed capacity and proves the matching
normalized lower limit with constant one. The entropy-solving spike
spectrum and its asymptotic are part of the proof.
`QuantumDepolarized` connects the constructions to physical resources using
actual faithful states $bI+cP_x$, with exact global capacity, moment profile,
logarithmic width and the corresponding variance/Petz resource bounds.
`QuantumDepolarizedLimit` proves convergence of its capacity and profiles to
the pure formulas, divergence of the displayed logarithmic interval-width
parameter from the positive side, and an unconditional faithful binary
separation at the same actual noisy capacity. The interval-width theorem
alone does not assert minimal spectral oscillation in every dimension.

For every fixed $d\ge2$ and $0<t\le1$, `QuantumSmallCapacity` and
`QuantumSmallLower` prove both sides of the sharp vanishing-capacity scale

$$
Q_t(d,C)-1\sim(d-1)^t
\left(\frac{C}{\log(1/C)}\right)^{1-t},\qquad C\downarrow0.
$$

The upper theorem is uniform over actual normalized PSD ensembles with
information $C$; it requires no capacity-optimality assumption. The lower
theorem constructs actual globally capacity-achieving Fourier channels
with exactly that capacity. The proof derives the entropy-solving mass
and its inverse-entropy asymptotic, including dimension two. The formal
parameterization $C=e^{-L}$ ranges over all sufficiently small positive
capacities, not a subsequence. At $t=1$ the excess is exactly $d-1$,
consistent with the previously proved order-two maximum.

### Physical sharpness, canonical variance and observation counts

`PhysicalSharpness.asymptotically_sharp_resource_growth` proves the exact
large-background coefficient one. It gives both the universal upper bound
over all finite dimensions and matching actual faithful qubits. The local
necessity theorem proves that no uniform coefficient in any positive
contrast neighborhood can be below $B/\tanh(B/2)$.

`Canonical.form_eq_spectral` identifies the actual matrix integral with
its logarithmic-mean spectral expression. `relativeVariance_bounds` proves
$c(B)V\le W\le V$. The further BMV estimate relating $W$ to relative
entropy remains a separate written ingredient for the sharp finite-contrast
branch. It is no longer needed for the exact local coefficient.

`TraceExponential` proves actual noncommutative exponential difference and
Duhamel derivative identities, the trace gradient and canonical second
derivative, and the centering identity $\mathcal K_\rho(L)=W+D^2$.
`LocalCanonical` proves monotonicity of the canonical form in its positive
matrix argument, the Euclidean operator-norm perturbation estimate and
the actual normalized-state inequality

$$
(1-\delta e^{B+\delta})(W+D^2)\le2D,
\qquad \delta e^{B+\delta}<1.
$$

Its coefficient has no dependence on dimension. The resulting explicit
variance coefficient tends to $B/\tanh(B/2)$. The theorem
`LocalCanonical.exact_local_coefficient` proves, for $B>0$, both that every
strictly larger coefficient works on some positive contrast neighborhood
in every finite dimension and that every valid coefficient on any such
neighborhood is at least this value. `LocalEndpoint` closes the two-sided
$B=0$ endpoint with actual maximally mixed qubit witnesses. Its final
`exact_local_coefficient_nonnegative` covers every $B\ge0$, and
`local_coefficient_closed_form` identifies the coefficient as two at zero
and $B/\tanh(B/2)$ elsewhere.

`TensorTesting` defines optimal binary error as an infimum over actual
effects, constructs the optimal pure-state effect, and proves tensor-power
and mixed-state comparisons. `FiniteSample.physical_finite_copy_bound`
proves the exact finite-copy chain, including the $ne^{-B}$ error bound.
`physical_observation_scale_limit` proves the stated limiting error for
$N/B^2\to\tau$ along $B\to\infty$.

### Sharp channel coefficients and the state/block bridge

The [channel completion note](CHANNEL_FORMAL_COMPLETION.md) records the
actual local ensemble inequality, matching faithful binary witnesses and
the proved global capacity optimality of the uniform input. Both the
arbitrary-prior and capacity-achieving local coefficients are exactly
$B/\tanh(B/2)$ for $B>0$, in the sense of necessity and sufficiency of
every strictly larger coefficient on some positive neighborhood. At
exactly $B=0$, all rows coincide and the formal conclusion is $I=V=0$.
For every fixed allowed contrast $\Delta>0$, `ChannelLimits` proves the
uniform upper and capacity-achieving lower large-background coefficients
with leading constant one. The lower witnesses may use less than the
allowed contrast.

The [frontier completion note](FRONTIER_FORMAL_COMPLETION.md) records the
actual matrix dilution construction and its centered-variance limit.
For every $\Delta>0$ and real threshold $R$,
`FrontierDilution.state_block_threshold_equivalence` proves that an
admissible finite normalized state pair has $V/D>R$ exactly when an
admissible exceptional block has quotient above $R$. Dimension may grow
in the construction; no background bound on the second state is imposed.
`zero_background_threshold` then proves that the thresholds achieved at
$B=0$ are exactly $R<\kappa(\Delta)$. Each finite positive-information
pair remains strictly below that coefficient. This proves equality of
suprema without claiming finite-pair attainment.

## What remains a written proof

The following assertions have complete written arguments, with the cited
standard external theorems where applicable, and are not certified by the
adjacent Lean declarations:

- The BMV/Stahl positive trace-exponential representation, the resulting
  sharp finite-contrast entropy-to-canonical-variance bound, and the
  skew-information identity. Actual noncommutative matrix derivatives and
  the exact local coefficient are now formalized independently of BMV.
- Additional Poisson, cumulant and asymptotic Chernoff interpretations in the
  finite-copy note beyond the exact formal testing comparison and local limit.
- The background spectrum reduction, full dimension-three reduction,
  dimension-two closure and final exact
  two-parameter frontier maximum. Several actual analytic and matrix steps
  are formalized, as specified below, without claiming the complete chain.

The two-dimensional exceptional-block conjecture has been settled by the
included written proof. Its chain uses Lieb concavity, matrix differentiation,
compactness, a dimension count, contour/divided-difference representations,
the established log-concave varentropy bound, and a boundary minimum principle.
`FrontierBlocks` proves strict positivity of the actual remainder and
selects a normalized faithful trace-one block with quotient at least that
of an actual block-diagonal pair. It proves all block logarithm and
exponential identities and preserves the resource widths. It does not
construct the simultaneous irreducible decomposition. The actual
varying-dimension dilution limit and complete state/block equivalence
are now separately formalized in the five modules listed above.
The actual matrix dimension inequality and its irreducibility/commutant
bridge are now proved in `FrontierDimension`. The abstract boundary
minimum principle is proved from the actual Frechet Hessian in
`BoundaryMinimum`, using a negative quadratic perturbation. The optimizer,
Lieb, cubic-Hessian and varentropy interfaces still have to be connected
in Lean to certify the full frontier theorem. The separate internal reviews and the root review are documented as AI
review, not independent human validation. The final [review record](reviews/FRONTIER_INTERNAL_REVIEW.md)
records the analytic rederivation, boundary checks and normalization checks.

The internal-contrast saturation claim now has a complete written proof in
`FRONTIER_SATURATION.md`, reducing the scalar problem to a maximum over two
bounded variables. `FrontierSaturation` proves its scalar and actual
probability-measure inequalities, with explicit support and integrability
hypotheses. The matrix BMV measure and the full optimization chain remain
written. Attainment is for the exceptional block; normalized states approach
its value through dilution. The maximizing parameters have not been
determined in a closed elementary formula. Formal correctness also does not establish novelty,
physical modeling validity or scientific significance.

## Numerical and document checks

The three deterministic numerical scripts run without network access and
do not modify source files. Stored outputs are floating-point diagnostics,
not interval certificates.

| Diagnostic | Cases or checks |
|---|---:|
| Independent random quantum matrix pairs | 560 |
| Independent random classical-to-quantum ensembles | 80 |
| Scalar concavity samples for the moment envelope | 350 |
| Balanced classical-channel moment checks | 300 |
| Direct quantum moment checks | 12 |
| Independent qubit moment identities for the finite-copy note | 128 |
| Direct tensor-product Helstrom error checks | 80 |

Additional deterministic cases check the fixed-size unbounded family and
both asymptotic regimes. Large-background examples use explicit scalar
formulas where double precision cannot faithfully reconstruct the small
eigenvalues. Positivity and limits follow from the mathematical arguments.
Optional frontier searches are exploratory and are not release gates.

The publication script rebuilds all three PDFs from the included Markdown/TeX.
Rendered pages were inspected for layout and mathematical legibility. The
final typesetting logs contain no missing-glyph or overfull-box warnings.
Typography is separate from Lean verification.

## Provenance and review

The research branch starts from the user-supplied pinned repository and adds
a separate directory, Lean target and workflow. `Extensions` retains its
scope; both `Extensions` and `InformationUnification` are now default build
targets so external replays compile the research. The pinned project
dependencies were not upgraded.
Some short spectral-helper proof patterns were adapted from QICLean;
the [third-party notice](third_party/NOTICE.md) records the source revision,
modifications and Apache-2.0 license. QICLean is not a build dependency.

Willy Nilsson directed the research. ChatGPT performed the mathematical
development, formalization, implementation, writing and internal adversarial
review. That review found no substantive error in the included written
arguments; it is not independent human review. The source papers and close
overlaps are identified in the manuscripts. Priority and expert acceptance
remain unestablished. Public availability on GitHub is not peer-reviewed
publication or acceptance by a scientific venue.
