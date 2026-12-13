# Review of the certXiv preparation extensions

13 December 2026. **Internal AI mathematical and source-scope review.**

This record covers the new formal additions prepared after published release
`4cb0616db9d500020841ab89451e22ef26654725`. The reviewers were separate
ChatGPT research agents working in the same project. Their reviews are not
external human peer review, a literature-priority certificate, confirmation
of scientific acceptance, or evidence that certXiv has accepted a submission.

The extension closes four substantive interfaces: the actual-channel local
and large-background physical coefficients; the complete classical KL-cost
mean refinement; the actual diagonal quantum embedding of the fixed-capacity
supercritical construction; and the actual normalized-state/exceptional-block
frontier equivalence, including its zero-background finite-contrast endpoint.
The full physical frontier reduction to dimension two and the sharp
finite-contrast BMV entropy comparison retain their written-proof status.

## Review method and attribution

The physical-information agent read the definitions and proof chains in
`CapacityJensen.lean` and `QuantumClassical.lean`, following the support
restriction, moment, and strict-budget interfaces that they import. The
capacity agent independently read `LocalChannel.lean` and
`LocalChannelQubit.lean`, and separately reviewed all five new dilution and
frontier-equivalence modules, including `FrontierZeroBackground.lean`.
The physical-information agent also inspected the final threshold statements,
boundary-scaling construction, and zero-background argument while preparing
this record.

These cross-agent reviews checked mathematical models and source-level
scope. A reviewer did not claim to have independently rebuilt a collaborator's
modules merely because the proof author reported a successful build.
Targeted compilation and axiom-query evidence are recorded separately below.
No concrete unresolved mathematical or scope mismatch was found in the
reviewed new endpoints.

## Actual local channel coefficient

The channel hypotheses concern actual finite complex density matrices:
every output row is faithful and has trace one, every row's log spectrum
has width at most \(B\), and every pair of rows has log-contrast oscillation
at most \(\Delta\). The prior is nonnegative and sums to one; zero prior
weights are allowed. Faithfulness is required for every row, including a
row with zero prior weight. The reference state is the actual weighted
average, whose faithfulness and normalization are proved.

The new transfer is a two-sided estimate for each row against that average.
After shifting the reference row's log spectrum into \([0,B]\), the existing
actual Duhamel operator-norm estimate gives

\[
\rho_y\le (1+e_0)\rho_x,
\qquad e_0=\Delta e^{B+\Delta}.
\]

The proof uses the Euclidean operator norm, with no dimension factor.
Averaging and applying operator monotonicity of the logarithm gives the
lower row-to-average contrast bound \(-\log(1+e_0)I\), safely weakened to
\(-e_0I\). Operator-log Jensen gives the upper bound \(\Delta I\).
Consequently the derived row-to-average width is

\[
\eta=\Delta+e_0=\Delta(1+e^{B+\Delta}).
\]

This argument does not assert operator monotonicity of the exponential.
It also does not replace canonical curvature by ordinary variance.
The actual uncentered canonical comparison bounds each
\(V_x+D_x^2\) before the rows are summed. Under the explicit smallness
condition \(q=\eta e^{B+\eta}<1\),

\[
V_{\mathrm{ch}}
\le \frac{2}{c(B)(1-q)}\,I-I^2,
\qquad
c(B)=\begin{cases}2\tanh(B/2)/B,&B>0,\\1,&B=0.\end{cases}
\]

Here \(V_{\mathrm{ch}}\) is the existing actual joint information variance;
its definition retains both within-row variance and fluctuations of the row
means. The final \(-I^2\) is the square of the global information.

`LocalChannel.local_coefficient_sufficient` is uniform over all finite input
alphabets and output Hilbert-space dimensions. For fixed \(B\ge0\), every
coefficient strictly above \(2/c(B)\) works on some positive pairwise-contrast
neighborhood. The explicit estimate is a local sufficient bound, not a sharp
finite-contrast formula.

## Actual capacity-achieving lower examples

`LocalChannelQubit.lean` computes the actual average, CFC logarithm,
information, and variance of two faithful symmetric qubit outputs with equal
input probabilities. The row-relative entropies to the actual average are
equal. The existing actual quantum reference-divergence certificate then
proves that this prior maximizes Holevo information over **all** binary
probability priors, including boundary priors.

The reviewed formulas use \(b=B/2\), \(r=\tanh(B/2)\),
\(c^2+s^2=1\), the average-state logarithmic half-gap \(d\), and the
difference \(t\) between the output and average scalar log centers. The row
mean is \(t+r(b-cd)\), and the row variance is

\[
b^2+d^2-2bcd-r^2(b-cd)^2.
\]

Because the two row means agree, this variance is also the actual joint
channel information variance. Along \(c=1-h\),
\(s=\sqrt{1-c^2}\), the formal derivatives at \(h=0\) are

\[
I'(0)=\frac{rB}{2},\qquad V_{\mathrm{ch}}'(0)=\frac{B^2}{2}.
\]

For \(B>0\), the information is positive for sufficiently small positive
\(h\), the pairwise contrast width \(2Bs\) tends to zero, and
\(V_{\mathrm{ch}}/I\to B/r\). Positivity, normalization, background width,
pairwise contrast, capacity attainment, and the moment identities are proved
for the actual complex matrices; they are not supplied as abstract moment
assumptions.

`exact_local_channel_coefficient` and `exact_local_capacity_coefficient`
therefore establish the same optimal local value
\(B/\tanh(B/2)\) for \(B>0\), respectively over arbitrary admissible priors
and over priors attaining the Holevo maximum. These are limiting-optimum
statements: every strictly larger coefficient works in some positive
neighborhood, and every coefficient valid on any positive neighborhood is
at least the displayed value. They do not assert that the limiting coefficient
itself works throughout a positive finite-contrast neighborhood. No coding
theorem is part of the capacity-attainment statement.

At \(B=0\), the channel problem is degenerate: all output rows in the same
dimension coincide, so information and information variance both vanish.
`LocalChannel.zero_background_information` proves this directly. This does
not contradict the state-pair local endpoint \(K(0)=2\), where only the first
state has zero background width.

## Large-background channel scope

`ChannelLimits.resource_coefficient_uniform` transfers the existing actual
channel inequality with coefficient \(\kappa(B+\Delta)\) to the uniform
coefficient interface. The scalar estimate on \(\kappa\), together with the
new actual capacity-achieving lower examples, gives
`asymptotically_sharp_resource_growth`: for every fixed allowed contrast
\(\Delta>0\) and every \(\varepsilon>0\), sufficiently large \(B\) admit
a uniform upper coefficient \((1+\varepsilon)B\) and an actual faithful
binary qubit channel with positive capacity and
\(V_{\mathrm{ch}}>(1-\varepsilon)BI\).

The class is defined by contrast **at most** the fixed allowance
\(\Delta\). The lower construction may use much smaller actual contrast;
no equality with the allowance is asserted. Its capacity is positive but is
not held fixed as \(B\) varies. `fixed_contrast_capacity_ratio_unbounded`
has the same allowed-contrast interpretation. It proves that this resource
alone cannot uniformly bound variance divided by capacity, even for the
specified faithful binary channels at a capacity-achieving prior.

## Classical cost-mean refinement

The cost mean in `CapacityJensen.lean` has the intended weighting. For
\(R_{ij}=W_{ij}/q_j\), \(\phi(r)=r\log r-r+1\), and the actual output
law \(q\), its definition is

\[
T=\sum_{i,j}p_iW_{ij}\phi(R_{ij})
 =\sum_{i,j}p_iq_j\phi(R_{ij})R_{ij}.
\]

There is exactly one likelihood factor in the second expression. When an
original output probability is zero, the proof derives zero joint mass
before identifying the two expressions. Unused outputs therefore do not
introduce an unproved division convention into the bound.

The continuous coefficient is

\[
g_t(r)=\frac{r^{1+t}-(1+t)r+t}{r\log r-r+1},\quad r\ne1,
\qquad g_t(1)=t(1+t).
\]

The removable value is derived from the actual scalar functions by two
applications of the verified l'Hopital interface. It is not merely assigned
without a continuity proof. The supporting-line argument applies to positive
centers on either side of one; continuity also covers cost mean zero and the
removable center one. The order-two endpoint is reached by a proved continuous
passage from \(0<t<1\).

`cost_mean_refinement_of_optimizer` quantifies over actual stochastic
matrices and every globally maximizing prior with positive capacity, including
inactive input symbols and unused output symbols. For \(0<t\le1\), it proves

\[
M_t\le1+Cg_t(T/C)
 <1+Cg_t\!\left(\min\{|X|,|Y|\}\right).
\]

The first inequality need not be strict. The outer alphabet comparison is
strict: the actual support-restricted cost budget is strictly smaller than
the alphabet budget, and the global supporting line has a proved positive
slope. The support restriction and all quantities are transported back to
the original channel. This is an end-to-end optimizer theorem, not a claim
that arbitrary input probabilities are automatically optimal.

## Actual diagonal quantum embedding

`QuantumClassical.lean` embeds each stochastic row as an actual complex
diagonal density matrix. It proves the average-state identity, CFC logarithm,
real powers, Holevo information, Petz moments, and commutation of the rows.
The information identity and optimizer transfer cover all competing
probability priors, including boundary priors whose average has unused
coordinates. The moment identity handles zero transition entries and every
nonnegative likelihood-moment order. The final unboundedness construction
has a faithful average, so its negative average powers have the usual
strictly positive reference-state interpretation.

`fixed_dimension_unbounded` keeps both labels and output basis equal to
`Option (Fin N)`, so the dimension is \(d=N+1\). Its exact capacity range is
\(0<C<\log N=\log(d-1)\), and its supercritical parameter is \(t>1\),
corresponding to Petz order \(1+t>2\). The prior is strictly positive and
globally capacity-achieving, the rows are commuting **positive semidefinite**
trace-one matrices, and the average is faithful and has trace one. At exactly
that fixed capacity and dimension, the actual Petz moment exceeds every real
threshold. The theorem does not assert faithful individual rows or the full
range \(C<\log d\).

## Actual state/block equivalence and zero-background frontier

The five new frontier modules construct the dilution as actual matrices,
prove normalization and eventual faithfulness, identify their CFC logarithms,
and compute ordinary relative entropy and variance. The variance formula
includes the bulk square and full mean centering. With exceptional block
dimension \(d\) and bulk dimension \(k\), the weight \(w=d/(d+k)\) makes
the first state's bulk eigenvalue the mean eigenvalue of its exceptional
block. This preserves the same first-state background-width allowance.

For faithful normalized \(\omega\) and nonzero Hermitian \(L\), let

\[
Q(\omega,L)=\frac{\operatorname{Tr}\omega L^2}
 {\operatorname{Tr}\omega L+
  \operatorname{Tr}e^{\log\omega-L}-1}.
\]

The denominator's strict positivity is proved. The exceptional contrast
constraint is an interval of width \(\Delta\) containing both the spectrum
of \(L\) and zero; a bound on \(\operatorname{osc}L\) alone is not silently
substituted. A small scaling \(sL\), with \(0<s<1\), creates strict room
around zero within the original allowance, including when zero was an
endpoint. Continuity of the actual quotient removes the scaling loss.
This closes the normalization correction at the closed resource boundary.

All final declarations in these five files use namespace
`InformationUnification.FrontierDilution`. The main theorem is
`state_block_threshold_equivalence`:

\[
\mathrm{StateExceeds}(B,\Delta,R)
\quad\Longleftrightarrow\quad
\mathrm{BlockExceeds}(B,\Delta,R),\qquad \Delta>0.
\]

The state side quantifies over actual faithful normalized complex matrices
of every finite positive dimension, with positive relative entropy and
\(V/D>R\). The block side uses the actual quotient above and the same
background and contrast allowances. Matrix reindexing transports the growing
dilution spaces to ordinary `Fin (d+1)` indices. The forward identity is
\(Q=V/D+D\), not \(Q=V/D\); the reverse direction approximates every strict
threshold below an exceptional quotient. No optimizer, fixed-dimension
attainment, or irreducible decomposition is assumed by this equivalence.

`FrontierDilution.zero_background_threshold`, in `FrontierZeroBackground.lean`,
is the new finite-contrast
state endpoint:

\[
\mathrm{StateExceeds}(0,\Delta,R)
\quad\Longleftrightarrow\quad R<\kappa(\Delta),\qquad \Delta>0.
\]

The scalar exceptional block \(\omega=1\), \(L=\Delta\) has quotient
\(\Delta^2/(e^{-\Delta}-1+\Delta)=\kappa(\Delta)\). The verified boundary
scaling and dilution provide the actual-state lower direction. Every finite
admissible pair with \(D>0\) has the strict upper bound
\(V/D<\kappa(\Delta)\). Thus the theorem identifies all strict thresholds;
it does not assert that a finite state pair attains the endpoint. Here zero
background constrains the first state only. The previously verified local
state endpoint \(K(0)=2\) is retained, and neither statement conflicts with
the zero-information channel endpoint when every row has zero background.

## Targeted verification evidence

The new modules were compiled directly with the pinned Lake environment and
strict Lean warning settings. Their proof authors reported successful
`.olean` export. Public theorem counts exclude private helper theorems and
definitions; an inline attribute such as `@[simp]` does not exclude a theorem
from the count.

| Source modules | Public theorems | Targeted evidence |
|---|---:|---|
| `LocalChannel`, `LocalChannelQubit`, `ChannelLimits` | 12 + 28 + 3 = 43 | Strict compilation/export exited zero; combined imported-declaration axiom audit reported all 43 public theorems with only the standard axioms below. |
| `CapacityJensen`, `QuantumClassical` | 16 + 16 = 32 | Strict compilation/export exited zero; the proof author additionally reported successful targeted import/axiom audits of five and four substantive endpoints, respectively. |
| `FrontierDilution`, `FrontierDilutionLimit`, `FrontierDilutionBoundary`, `FrontierEquivalence`, `FrontierZeroBackground` | 29 + 16 + 3 + 14 + 4 = 66 | All five strict compilation/export runs exited zero. The subsequent combined all-declaration axiom-query process terminated with exit 137 before producing any result rows; no completed axiom audit is claimed for that targeted batch. |

The frontier batch's exit 137 was reported as process/resource termination,
not a Lean theorem rejection or an unexpected-axiom finding. It was not
restarted while the protected full release gate was running. The 66 public
theorems were independently counted from source, including the inline
`@[simp] theorem bulkContrast_zero`. The final recursive audit and fresh
replay for these declarations belong to the separate release gate.

The permitted standard axioms in the completed targeted queries were
`propext`, `Classical.choice`, and `Quot.sound`. The physical branch's
43-declaration audit reported no `sorryAx` or custom axiom. The capacity
branch's endpoint queries likewise reported only those standard axioms;
its source scan found no `sorry`, `admit`, new axiom, or disabled linter.
The physical branch's local audit log is `LOCAL_CHANNEL_AXIOMS.log` in the
task's research working directory. Release evidence is maintained separately
by the full verification pipeline.

This review is not the final release-wide source/hash audit, fresh kernel
replay, hosted CI result, or an external certXiv/leanchecker run. Those checks
must be read from the corresponding release evidence, and must not be inferred
from a successful source-scope review or a collaborator's targeted build.

## Exact remaining formal boundaries

1. **Sharp finite-contrast BMV comparison.** The actual canonical comparison
   \(c(B)V\le W\le V\), the actual trace-exponential derivative/curvature
   identities, and the local state and channel coefficients are formalized.
   The BMV positive-measure construction and the sharp finite-contrast
   entropy-to-canonical-variance inequality
   \(W\le\kappa(\Delta)D-D^2\) remain written. The projection BMV measure
   used by the full frontier saturation proof also remains a written input.
   The scalar/positive-measure theorems in `FrontierSaturation` do not construct
   that matrix measure. The skew-information identity grouped with the written
   canonical refinement is not newly formalized by this extension.

2. **Lieb reduction of the background spectrum.** The normalized-state to
   arbitrary exceptional-block equivalence is now formalized, as is the
   zero-background frontier. The further reduction to a background with at
   most two eigenvalues uses Lieb trace-exponential concavity and a spectral
   polytope extreme-point argument. That complete reduction remains written.
   Eigenvalue multiplicities and matrix dimension are unrestricted; two
   background eigenvalues do not by themselves imply a two-dimensional block.

3. **From an optimizer to the dimension-three spectral setting.**
   `FrontierDimension` already proves the actual irreducible Hermitian
   spectral-triple dimension bound. Its hypotheses include irreducibility,
   a zero-sum relation, and spectrum cardinalities at most \(3,3,2\).
   The theorem does not derive these hypotheses from frontier optimization.
   Optimizer compactness and stationarity, the endpoint normal-cone conditions,
   construction of the relevant invariant decomposition, and the complete
   passage to the required spectral triples remain written. The polynomial
   identities in `Frontier` and selection among a supplied block family in
   `FrontierBlocks` are proved components of that route, not a proof of its
   missing analytic and decomposition interfaces.

4. **Dimension three to dimension two.** The complete reduction uses the
   specialized cubic trace-exponential coefficient Hessian, its confluent
   divided-difference/tilted-simplex representation, and the established
   log-concave varentropy bound. Those specialized analytic connections
   remain written. `BoundaryMinimum` proves the boundary minimum principle
   from the actual Frechet Hessian by a negative quadratic perturbation;
   it does not identify that Hessian for the cubic trace exponential or
   prove the required varentropy estimate. The algebraic determinant identity
   in `Frontier` is likewise only one part of the connection.

5. **The final saturated qubit maximum.** On the written theorem's stated
   \(B>0\), \(\Delta>0\) domain, the complete matrix reduction to
   exceptional qubits, projection-measure realization, and passage to the
   final attained two-variable exceptional-block maximum remain a written
   chain. The scalar shift, reflection, measure comparison, and affine-endpoint
   arguments are formalized separately. Attainment in the written theorem is
   for an exceptional block; normalized states approach its value through
   the now-formalized dilution. No elementary closed formula for the final
   maximizing scalar parameters is claimed.

No new formal endpoint in this extension assumes BMV, Lieb concavity, an
optimizer decomposition, or its own desired conclusion as an undeclared
axiom. The remaining written interfaces must continue to be labeled as such
in the manuscripts, registry, and publication metadata.

## Final hosted compiled-statement gate

The independent GitHub Actions run
[49175295929](https://github.com/WillyNilsson/information-fluctuations/actions/runs/49175295929)
passed the strict build, recursive all-declaration axiom audit, claim-reference
check, fresh-kernel replay and input-hash recheck for commit
`c12e44d469301191c494d3b801f0a79e4e64e7d0`. Its downloaded artifact records
807 public theorem declarations across 54 modules and 89 hashed proof inputs.
All 89 inputs match the local frozen sources byte for byte. The compiled
catalogue confirms the 141 newly added public theorem declarations, including
all 66 frontier declarations whose earlier targeted audit was resource-terminated.

A final independent AI-agent read-only comparison inspected all 24 distinct
compiled declarations cited by the five new or expanded registry groups,
and the underlying definitions needed to read their abbreviated predicates.
It found no concrete mismatch in the capacity range, probability boundaries,
actual optimizer quantifiers, channel endpoint degeneracy, first-state-only
background condition, growing-dimension quantifiers or nonattainment clauses.
Each of those declarations records only `propext`, `Classical.choice` and
`Quot.sound`. The five written-proof groups remain outside the formal claim.

This final statement review supplements the earlier source reviews. It does
not constitute independent human peer review or a novelty determination.

## Final publication metadata review

A separate read-only review found and corrected two presentation inconsistencies: the capacity metadata now includes the manuscript subtitle “Classical–Quantum Asymptotics”, and the physical abstract calls the background-constrained matrix the first state, avoiding the conventional ambiguity of “reference state”. The physical PDF and complete source were regenerated together. These are documentation changes; none of the 89 frozen proof inputs changed. The submission manifest records the final file hashes.

The final local repeat also passed the complete strict build, recursive axiom audit, claim-reference check, fresh-kernel replay and input-hash check. Its 807 public statements in 54 modules match the hosted compiled catalogue exactly. All three hosted numerical outputs match the tracked results byte for byte. The refreshed local and hosted receipts supersede the historical counts and preserve the actual checked source commit.
