# Formal completion of exceptional-block dilution

## The completed result

The equivalence between the normalized-state frontier and the
exceptional-block frontier is now proved in Lean. The proof constructs
actual complex matrices, proves their positivity and normalization, computes
their CFC logarithms and ordinary relative variance, and preserves the
specified resource allowances. It also proves the exact zero-background
endpoint for every positive contrast allowance.

This completion does not include the later restriction to two-eigenvalue
backgrounds, the optimizer-to-small-block reduction, or the final
two-parameter optimization formula. Their remaining interfaces are listed
below.

The five new modules are:

| Module | Role |
|---|---|
| [FrontierDilution](lean/InformationUnification/FrontierDilution.lean) | Actual block matrices, logarithms, traces, positivity, entropy, ordinary variance, and resource bounds |
| [FrontierDilutionLimit](lean/InformationUnification/FrontierDilutionLimit.lean) | The growing-dimension limit and eventual admissibility with strict contrast slack |
| [FrontierDilutionBoundary](lean/InformationUnification/FrontierDilutionBoundary.lean) | Scaling and continuity remove strict-slack restrictions |
| [FrontierEquivalence](lean/InformationUnification/FrontierEquivalence.lean) | Actual matrix reindexing and the two-way strict-threshold theorem |
| [FrontierZeroBackground](lean/InformationUnification/FrontierZeroBackground.lean) | The sharp zero-background state-pair endpoint |

All public declarations discussed here belong to the namespace
`InformationUnification.FrontierDilution`.

## Exact quantified equivalence

For faithful normalized states, write

\[
L=\log\rho-\log\sigma,\qquad
D=\operatorname{Tr}\rho L,\qquad
V=\operatorname{Tr}\rho L^2-D^2.
\]

The first-state background allowance is an interval of width \(B\)
containing \(\log\rho\). The contrast allowance is an interval of width
\(\Delta\) containing \(L\). Both are scalar Loewner intervals. There is
no additional background-width constraint on \(\sigma\).

For a faithful normalized exceptional background \(\omega\) and a
nonzero Hermitian perturbation \(L\), define

\[
\mu=\operatorname{Tr}\omega L,\qquad
\nu=\operatorname{Tr}\omega L^2,\qquad
T=\operatorname{Tr}e^{\log\omega-L},\qquad
Q(\omega,L)=\frac{\nu}{\mu+T-1}.
\]

The denominator is strictly positive by the actual matrix theorem
`FrontierBlocks.denominator_positive`. An admissible exceptional block
has background allowance \(B\), and there exists a contrast interval
\([c,c+\Delta]\) containing both \(L\) and zero. The latter is the interval
form of bounding the oscillation of \(L\oplus0\).

`state_block_threshold_equivalence` proves, for every real \(B,R\) and
every \(\Delta>0\),

\[
\begin{aligned}
&\exists\text{ finite faithful normalized pair with the stated resources, }
D>0,\ V/D>R\\
&\qquad\Longleftrightarrow
\exists\text{ finite admissible exceptional block with }Q(\omega,L)>R.
\end{aligned}
\]

The Lean definitions `StateExceeds` and `BlockExceeds` quantify matrices
on `Fin (d+1)` for arbitrary natural \(d\). The theorem therefore gives
equality of all strict lower cuts of the two all-finite-dimension
frontiers. Its physical application uses \(B\ge0\); the formal statement
does not need that additional assumption.

The forward direction is exact: a normalized pair gives the exceptional
block \((\rho,\log\rho-\log\sigma)\), with

\[
\mu+T-1=D,\qquad Q=V/D+D>V/D.
\]

These are `state_denominator`, `state_block_quotient`, and
`state_to_exceptional`. Normalization also proves that every contrast
interval for the pair contains zero; this is not supplied as an extra
hypothesis.

## Actual dilution and the closed boundary

For an exceptional block of dimension \(d\), choose positive bulk dimension
\(k\) and \(w=d/(d+k)\). The constructed states are

\[
\rho_k=w\omega\oplus\frac{1-w}{k}I_k,
\qquad
\sigma_k=w e^{\log\omega-L}\oplus\frac{1-wT}{k}I_k.
\]

They have trace one and are positive definite once \(wT<1\), which holds
eventually. Their exact log contrast is

\[
L\oplus\ell_k I_k,\qquad
\ell_k=\log(1-w)-\log(1-wT).
\]

The first bulk eigenvalue is \((1-w)/k=w/d\). The proof derives that
\(\log(1/d)\) lies inside every background interval for the normalized
exceptional block. Consequently the diluted first state obeys the same
background allowance \(B\). This is a proved bound on the actual matrix;
the endpoint does not assert an equality between separately defined
minimal oscillations.

The exact entropy and ordinary centered variance are

\[
D_k=w\mu+(1-w)\ell_k,
\qquad
V_k=w\nu+(1-w)\ell_k^2-D_k^2.
\]

The limits \(\ell_k\to0\), \(\ell_k/w\to T-1\), and
\(D_k/w\to\mu+T-1>0\) give

\[
\frac{V_k}{D_k}\longrightarrow Q(\omega,L).
\]

`relativeRatio_tendsto` proves this limit for the actual states, and
`eventual_admissible` includes their positivity, normalization, positive
relative entropy, and both resource bounds when the exceptional contrast
interval contains zero strictly.

For a contrast interval touching zero, the proof first replaces \(L\)
by \(sL\), with \(0<s<1\). Padding by
\((1-s)\Delta/2\) gives a strictly zero-straddling interval still of width
\(\Delta\). Continuity of the actual matrix quotient as \(s\to1\)
removes the loss. `exists_admissible_approximation` therefore proves that
for every \(\varepsilon>0\), an actual admissible normalized pair exists
with \(V/D>Q(\omega,L)-\varepsilon\), under the original closed resource
constraints. Actual matrix reindexing then places that pair on a standard
`Fin (d+1)` index type.

The statements do not claim that every initial bulk dimension is
admissible, that approximation works in one fixed dimension, or that a
finite normalized pair attains the frontier.

## Exact zero-background endpoint

For \(\Delta>0\), the one-dimensional exceptional block
\(\omega=1,L=\Delta\) has

\[
Q(1,\Delta)=\frac{\Delta^2}{e^{-\Delta}-1+\Delta}
=\kappa(\Delta).
\]

`scalar_one_quotient` and `scalar_one_exceptional` prove the actual matrix
facts needed to apply the dilution theorem. Conversely, the previously
verified variance bound, specialized to \(B=0\), gives
\(V\le\kappa(\Delta)D-D^2\). For \(D>0\), this yields the strict
finite-pair bound \(V/D<\kappa(\Delta)\).

The complete endpoint is `zero_background_threshold`:

\[
\operatorname{StateExceeds}(0,\Delta,R)
\quad\Longleftrightarrow\quad R<\kappa(\Delta).
\]

Thus \(F(0,\Delta)=\kappa(\Delta)\) is now formally established as a
supremum statement. The theorem explicitly requires \(\Delta>0\). It is
a state-pair result constraining the first background, and is distinct
from the zero-background channel class in which all output states are
maximally mixed and information and variance vanish.

## Verification and independent review

Each of these five modules was compiled and exported with
`lake env lean -DautoImplicit=false -DwarningAsError=true`. An independent
AI-agent read-only mathematical review checked normalization, the inherited
background bound, contrast boundary scaling, ordinary variance, growing
dimensions, the threshold quantifiers, and the zero-background endpoint;
it found no mathematical or scope issue. This was not an external human
peer review. A separate targeted compiled-declaration audit was
resource-terminated with exit code 137 before emitting catalogue rows;
that attempt is not counted as a pass. The subsequent local and hosted
release-wide compiled-declaration audits and fresh kernel replays both
passed, including all 66 public declarations in these five modules. Those
release-wide checks are the authoritative record for the final
theorem catalogue, axiom checks, and replay status; see
[VERIFICATION.md](VERIFICATION.md).

## Remaining interfaces in the smaller-optimizer formula

The new results close the state/block and dilution interfaces. They do
not replace these separate written steps:

1. **Lieb background reduction.** For fixed \(L\), formalize concavity of
   \(\omega\mapsto\operatorname{Tr}e^{\log\omega-L}\), the normalized
   background condition-number domain and its extreme points, and the
   quotient comparison that restricts the background to its two
   endpoint eigenvalues with unrestricted multiplicities.
2. **Actual optimizer to dimension-three hypotheses.** Connect the
   compactness and endpoint variation of the actual quotient to the
   stationary matrix identities, spectral cardinality restrictions,
   and irreducible decomposition. `FrontierDimension` already proves
   the actual irreducible Hermitian triple dimension inequality once
   its stated spectral hypotheses hold; `FrontierBlocks` already proves
   the block quotient, normalization, positivity, and interval transport
   facts. The optimizer analysis that supplies the decomposition and
   spectral hypotheses remains separate.
3. **Cubic trace-exponential interface.** Identify the actual derivatives
   of the cubic trace-exponential with the tilted-simplex moments and
   establish the log-concave varentropy estimate in Lean. The abstract
   actual-Hessian boundary minimum principle in `BoundaryMinimum` is
   already proved; its application to this specific cubic function is
   still part of the written dimension-two argument.
4. **Full contrast saturation.** Construct the matrix BMV measure and
   connect it to the verified scalar/probability-measure comparison in
   `FrontierSaturation`, then complete the actual qubit-coordinate and
   optimizer chain giving the final two-variable maximum.

The written sources for those remaining steps are
[FRONTIER_EXPLORATION.md](FRONTIER_EXPLORATION.md),
[FRONTIER_DIMENSION_THREE.md](FRONTIER_DIMENSION_THREE.md),
[FRONTIER_DIMENSION_TWO.md](FRONTIER_DIMENSION_TWO.md), and
[FRONTIER_SATURATION.md](FRONTIER_SATURATION.md). The state/block
equivalence and the zero-background endpoint proved here do not assume
any of those remaining steps.
