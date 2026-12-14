# Research continuation: resources, rare sectors and access to information

**14 December 2026. Research direction: Willy Nilsson. Mathematical
development, computation, internal review and writing: ChatGPT.**

This continuation starts from the exact source snapshot
[`82c81a5ae7fff7dee0ab80725f712930a6995d0c`](https://github.com/WillyNilsson/information-fluctuations/tree/82c81a5ae7fff7dee0ab80725f712930a6995d0c).
The original two manuscripts, all proof files and their verification
records are preserved. The work here pursues the mathematical mechanism
and important unresolved optimizations. It adds no Lean declarations and
does not make a new venue submission.

## The organizing observation

The physical information cost and the ordinary fluctuation assign
different weights to the same transitions between eigenvectors. The
background spectral range is a worst-case bound on that mismatch. The
transitions actually coupled by the information observable can provide a
smaller and more physical resource. At the same time, a finite perturbation
can be placed in a sector of very small statistical weight. This preserves
a large fluctuation-to-information ratio while making the states difficult
to distinguish from a finite sample.

The capacity problem expresses another version of this distinction.
Classical capacity optimality constrains probabilities under an
information-cost weighting; quantum dimension constrains a different
weighting. In the high-order regime solved below, the ability to approach
a missing spectral mode is decisive. Capacity above `log(d-1)` prevents
that mode from disappearing. Its approach to zero determines the singular
moment growth.

These are precise connections between resource constraints and the
weights assigned to rare directions. A universal law of efficient
computation does not follow. Simultaneous unitary conjugation preserves
these information quantities but can change the computation required for
a useful measurement. The last part of the mechanism note makes that
obstruction explicit.

## Results of this continuation

All statements in this table have complete written derivations in the
linked notes. Their scope is separate from the source's 807-declaration
formal record. Literature priority is not established.

| Question | Result | Derivation |
|---|---|---|
| What mechanism is hidden in the two-variable finite-resource frontier? | An exact decomposition with nonnegative weights separates a spectral term from two scalar exponential remainders. It gives `F(B,Delta)<B coth(B/2)+Delta` and solves the entire leading large-background correction. | [Frontier decomposition](agent-frontier/FRONTIER_DECOMPOSITION.md) |
| What does the exceptional-qubit reduction cost in an actual normalized system? | `V<=FD-D^2`, strict nonattainment, and `F-F_d=Theta(1/d)` for fixed finite resources. Approaching within `epsilon` also costs `Omega(1/epsilon)` copies for fixed-error discrimination; a dilution family matches both orders. | [Dimension and sample cost](DIMENSION_AND_SAMPLE_COST.md) |
| Can the physical resource be made local? | An observable-weighted RMS modular frequency replaces global spectral width. Falk–Bruch gives a nonlinear double-commutator bound with a sharp square-root exponent. A fixed-support Gibbs perturbation also has a volume-independent linear bound controlled by all background terms touching its support. | [Mechanism connections](agent-mechanism/MECHANISM_CONNECTIONS.md) |
| What happens above moment shift one in the capacity problem? | Complete finite/infinite threshold and an exact quantum maximum. Near the rank threshold, the quantum/classical moment ratio diverges at fixed dimension. The finite classical optimum remains open. | [Supercritical phase diagram](agent-recovery/SUPERCRITICAL_PHASE_DIAGRAM.md) |
| Can the same data determine circuit complexity? | No. Explicit families have identical information profiles while a counting argument separates easy discrimination from exponentially large finite-gate measurements. This is existential and does not provide efficiently preparable explicit hard states. | [Computational obstruction](agent-mechanism/MECHANISM_CONNECTIONS.md#5-identical-information-profiles-can-require-very-different-computations) |

### 1. The frontier has an additive large-background law

Write `D=D(rho||sigma)`, `V=V(rho||sigma)`,
`B=osc(log rho)` and `Delta=osc(log rho-log sigma)`. The source's exact
two-dimensional exceptional-block reduction implies the new bound

\[
V<\left[B\coth(B/2)+\Delta\right]D-D^2,
\qquad B,\Delta,D>0.
\]

More strongly, for every fixed `Delta>0`,

\[
\boxed{F(B,\Delta)=B+\Delta
-2B\sqrt{\frac{2(\Delta-1+e^{-\Delta})}{\Delta}}e^{-B/2}
+o(Be^{-B/2}).}
\]

The old source proved `F/B -> 1`. The new argument determines the additive
term and the leading exponentially small deficit. It also localizes every
maximizing block. A rare background eigenvalue of order `exp(-B)` competes
with the cost of shifting the spectrum; minimizing the resulting pair of
terms produces the factor `exp(-B/2)`.

Faithful normalized qubits realize this same asymptotic expansion. This
does not imply finite-parameter attainment: the limit `B->infinity` is
different from fixing `B,Delta` and approaching their exact frontier.
The exact finite-parameter optimizer and its transition between a boundary
and an interior solution remain open.

### 2. A two-level extremizer can require an arbitrarily large realization

For every fixed finite `B>=0,Delta>0`, let `F_d` be the best normalized
ratio in dimension `d`. The new result is

\[
\boxed{F-F_d=\Theta(1/d).}
\]

Two observations make the lower bound possible. The block identity gives
`F-V/D>=D`. The full finite-contrast frontier is strictly larger than its
infinitesimal coefficient, so an approaching family cannot make its actual
perturbation uniformly small. Bounded background ratio then forces every
active direction to have probability at least a constant divided by `d`.
The source's dilution construction, with an explicit small rescaling to
respect closed contrast boundaries, gives the matching upper bound.

For a fixed target error below one half, an `epsilon`-close pair needs
`Omega(1/epsilon)` independent copies even with collective measurements.
The construction needs only `O(1/epsilon)` copies. The dimension statement
is a `Theta(log(1/epsilon))` qubit count, not an exponential qubit or gate
lower bound.

### 3. The global energy range can be unnecessarily pessimistic

Let `A=log rho-log sigma-DI` and define

\[
b_{\rm rms}^2=
\frac{\operatorname{Tr}\rho[\log\rho,A]^*[\log\rho,A]}{V}.
\]

The ordinary/canonical covariance comparison strengthens to

\[
W\ge\frac{2\tanh(b_{\rm rms}/2)}{b_{\rm rms}}V.
\]

This averages over frequencies actually present in `A`. It can remain
bounded when the whole Hamiltonian's spectral width grows with volume.
For a local Gibbs perturbation, a direct estimate controls this resource
using the local Hilbert-space dimension, temperature, and the total
background interaction touching its support. No bound on remote terms is
needed. The derivation is explicit and deliberately non-sharp.

Without fixed local support, the established Falk–Bruch comparison still
gives a useful nonlinear information consequence. Put

\[
J=\operatorname{Tr}\rho[A,[-\log\rho,A]],\qquad
K=\kappa(\Delta)D-D^2.
\]

Then

\[
\boxed{V^2\le K^2+JK/4.}
\]

Thus bounded `J` and contrast force ordinary variance to vanish at least
on the square-root scale as information tends to zero. A rescaled source
qubit family proves that exponent sharp. The full fixed-positive-contrast
leading constant is still open. Falk–Bruch itself and local marginal
eigenvalue floors are established mathematics; this note credits them and
derives their information consequences.

### 4. The high-order quantum capacity frontier is exactly solvable

For moment shift `t>1` (Petz order `1+t>2`) and capacity `C`, compare
classical channels with **at most `d` input and `d` output letters** against
quantum channels with output dimension at most `d>=2`. The quantum input
count is unrestricted; the maximizing construction uses `d` inputs. The
complete threshold is:

| Capacity | Classical and quantum moment suprema |
|---|---|
| `C=0` | Both equal one. |
| `0<C<=log(d-1)` | Both infinite; the interval is empty for `d=2`. |
| `log(d-1)<C<=log d` | Both finite; the quantum value below is exact. |

Let `p` be the unique number in `(0,1/d]` satisfying

\[
h(p)+(1-p)\log(d-1)=C.
\]

Then

\[
\boxed{Q_t(d,C)=p^{1-t}+(d-1)^t(1-p)^{1-t}.}
\]

The source's pure Fourier ensemble attains it. The scalar extremizer
belongs to the familiar one-small-eigenvalue and flat-complement family;
the note explicitly relates this to Berry–Sanders and Sakai–Iwata rather
than claiming a new general entropy-extremization principle.

For `C=log(d-1)+delta`, `delta->0+`,

\[
Q_t\sim\left[\frac{\log(1/\delta)}\delta\right]^{t-1},
\qquad
A_t\le d(1-e^{-\delta})^{1-t}.
\]

Consequently their ratio diverges at least logarithmically to the power
`t-1`, at fixed dimension. This is a distinction between the defined Petz
moment envelopes at ordinary capacity; it is not a communication-rate or
coding-exponent claim.

For `d>=3`, an explicit classical channel also proves divergence on the
finite side. Its moment has leading behavior

\[
M_t\sim\frac{[\log(d-1)]^t}{[\log(1/\delta)]^t}\,
\delta^{1-t}\le A_t(d,\log(d-1)+\delta).
\]

Every row has the same divergence `C` to the actual output, certifying
global capacity optimality. This lower construction and the classical
upper bound still differ by a logarithmic factor; no exact classical
critical asymptotic is claimed.

## Recovery, failed approaches and adjacent work

[The recovery ledger](agent-recovery/RECOVERY_LEDGER.md) preserves the old
claims, source identity and unsuccessful shortcuts. All 89 recorded proof
input hashes and seven recorded evidence hashes matched the exact source
snapshot. The 807 public declarations include supporting lemmas. We did
not rerun an unchanged Lean build or claim that the full analytic frontier
chain was already formalized.

The sibling thermal project already rules out linear control from small
absolute commutators alone. That obstruction is compatible with the
nonlinear `J` bound and reinforces the need to normalize frequency control
by the fluctuation being bounded. The quantum-cut project studies
saturation of universally nonnegative entropy combinations, with different
observables and domains; its conclusions are not transferred to arbitrary
state pairs here. No unrestricted quantum-network capacity conjecture is
settled by this continuation.

An attempted generalization of the rank-one dimension reduction was
abandoned as a new claim after finding it already proved in Section 7 of
the source's dimension-two note. This is recorded to prevent duplicate
credit in a later continuation.

## Internal review and numerical evidence

The frontier asymptote, dimension/sample law, and local-resource arguments
were each independently rederived or checked by other ChatGPT agents.
The capacity extremizer and separation were also independently reviewed.
The overlap characterization of the maximizing quantum ensemble was
restricted to `C<log d` after review identified its degenerate uniform
endpoint. No unresolved concrete mathematical objection was found in the
main statements. This is internal AI review, not external peer review.

Diagnostics include 348 high-precision scalar frontier cases and 87 direct
matrix comparisons; 22 dilution cases and small direct-matrix cross-checks;
100 generic and 40 local Gibbs matrix pairs; six interacting chains; actual
Fourier channels; exact-capacity classical endpoint constructions; and
scalar multiplicity/optimizer searches. Failed optimizer convergence is
reported in the capacity diagnostic rather than treated as evidence.
The universal claims rest on the written arguments, not numerical scans.

[The research status and integrity manifest](RESEARCH_STATUS.json) records
the verification scope and SHA-256 hashes of the continuation files.

![Quantitative comparisons](discovery_overview.svg)

The figure uses explicit witnesses in panels A and B, finite-chain
diagnostics in C, and the proved quantum formula/classical upper bound in
D. The associated scripts and JSON records are kept next to each note.

## Most valuable next questions

The scientific questions now sharpen to the following:

1. What is the optimal *local* resource coefficient when support,
   temperature and interaction strength are fixed? The current bound is
   independent of volume but coarse. A sharp version would say which of
   the unrestricted frontier mechanisms can actually occur in a fixed
   physical region.
2. Is the best fixed-contrast, fixed-double-commutator small-information
   coefficient `sqrt(J/2)`, or can a finite contrast increase it? The
   current result fixes the exponent and the shrinking-contrast constant.
3. What determines the remaining finite-resource optimizer transition?
   The exact remainder decomposition supplies a much simpler starting
   point than general matrix optimization.
4. What is the exact classical high-order envelope near the rank
   threshold? The quantum answer is now exact, and the remaining
   classical bounds leave a quantitative gap.

The first two questions have the clearest path from the existing
information theory to a statement about interacting physical systems.
Any circuit-complexity extension must first state its preparation,
measurement and classical-processing model.
