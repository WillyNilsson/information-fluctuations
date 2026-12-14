# Information fluctuations under physical and alphabet constraints

**Research directed by Willy Nilsson; mathematical development, implementation,
formalization and writing by ChatGPT.** Started 13 December 2026 on an isolated
branch of OpenAIAnthropicMathExtensions, based on commit
`67286c6ccd2b4d862d930031dc0391fc69f4bbc7`.

This package develops the connection between capacity, information
fluctuations, distinguishability and physical resources. Its Lean library
proves dimension-independent quantum resource bounds, their channel and
positive-order Petz extensions, and the complete finite classical capacity
envelope for orders between one and two. It also proves exact quantum
constructions, strict classical/quantum separations, and an operational
finite-copy testing limit for actual complex states.
Two manuscripts give the complete written arguments and further results.
A [companion argument](UNIFIED_ARGUMENT.md) expresses their shared proof
mechanism through relative-entropy cost and distinguishes the three resource
constraints used by the physical, classical and quantum results.
The [claim registry](claims.json) distinguishes every principal formal
claim from the written extensions. The former internal-contrast conjecture
now has a written proof and yields a two-variable maximum.
Priority and independent expert review remain outstanding.

## Publication and external verification

Both version1 papers are published on certXiv: [physical resources](https://certxiv.org/abs/certxiv:2612.00085) and [capacity moments](https://certxiv.org/abs/certxiv:2612.00086). Both earned **TCB-0** through independent venue builds and kernel replay of the exact submitted source. The [publication record](CERTXIV_PUBLICATION.md) preserves the edition hashes, verification reports and completed AI reviews. The written-proof gaps listed below remain outside the formal coverage.

## Read the papers

- [Completion release: new results and remaining formal boundary](RELEASE_NOTES.md)
- [Plain-language guide to both papers](PLAIN_LANGUAGE.md)
- [Physical information resources, fluctuations and distinguishability (PDF)](publication/Physical_Information_Resources.pdf)
- [Rényi Moments at Capacity: Verified Finite Envelopes and Classical–Quantum Asymptotics (PDF)](publication/Fixed_Capacity_Renyi_Envelopes.pdf)
- [Information budgets: the common argument (PDF)](publication/Information_Budgets.pdf)
- [The common information-budget argument (source)](UNIFIED_ARGUMENT.md)
- [Verification evidence and exact limits](VERIFICATION.md)
- [Successful hosted verification and archived evidence](evidence/hosted-ci-receipt.json)
- [Compiled theorem statements and recursive axiom dependencies](evidence/theorems.json)

The PDFs and their Markdown/LaTeX sources are included. The dedicated
[GitHub workflow](../../.github/workflows/information-unification.yml)
builds the library, checks the claim references, audits the compiled axioms,
replays the proof objects in a fresh kernel and runs the numerical diagnostics.

## The idea in ordinary language

The average information carried by a system leaves out how unevenly that
information arrives. A system can deliver a little information most of the
time and a very different amount on rare occasions. Those fluctuations matter
when we ask how many observations are needed, how reliably information can be
used, and how two possible physical preparations can be told apart.

The physical result identifies two quantities that must be accounted for:
how much the preparation is changed, and how unequal the underlying energy
levels already are. A small change on top of a very large background field
can behave differently from a small change in an otherwise balanced system.
The theorem gives explicit bounds that depend on both. Two limiting regimes
have matching examples, so their best constants are determined exactly.

The capacity result asks a different but connected question: if two systems
have the same optimal average information rate and the same number of output
letters or quantum dimensions, how much can their rare-information events
differ? For a precisely defined family of likelihood moments, the classical
and quantum maxima obey different scaling laws. There is also a sharp
change at Rényi order two: above that order, even a fixed finite alphabet
and fixed capacity allow unbounded moments across a family of channels.

These are statements about mathematical information quantities and models.
The package does not establish a new fundamental physical law or a practical
speedup for communication hardware.

## Main results

### 1. Physical contrast needs a background spectral resource

For two positive quantum states, let $D$ be relative entropy, $V$ its
information variance, $\Delta$ the spectral width of
$\log\rho-\log\sigma$, and $B$ the spectral width of $\log\rho$.
For Gibbs states, these widths equal inverse temperature times the energy
width of the change and of the background Hamiltonian, respectively.

Define $\kappa(x)=x^2/(x-1+e^{-x})$, with $\kappa(0)=2$, and
$c(B)=2\tanh(B/2)/B$, with $c(0)=1$. The written proof gives

$$
V\le\min\left\{
\frac{\kappa(\Delta)D-D^2}{c(B)},
\ \kappa(B+\Delta)D-D^2
\right\}.
$$

The analogous inequality holds for channel information variance at capacity,
and more generally at every input prior. The exact best local ratio $V/D$
is $B\coth(B/2)$ as the allowed contrast tends to zero. At fixed allowed
positive contrast, the best ratio divided by $B$ tends to one as $B$ grows.

A two-level example holds the physical contrast fixed while $D$ tends to
zero and $V$ approaches a positive constant. Its background energy spread
grows. The same example has diverging Petz Rényi divergences at every fixed
order above one. This shows why contrast alone cannot replace the pair of
resources in the theorem.

**Formal scope:** the second branch, $V\le\kappa(B+\Delta)D-D^2$,
is proved in Lean for arbitrary faithful complex states and for actual
quantum ensembles. Its proof includes the matrix-logarithm and
Nussbaum–Szkoła moment identities. Lean also proves the corresponding
positive Petz-moment bounds for every $t\ge0$, and the fixed-contrast
unbounded variance-to-information ratio for actual complex qubits.
Lean now also proves the exact large-background leading coefficient one,
including a uniform upper bound over all finite dimensions and matching
actual qubits. The exact local coefficient $B\coth(B/2)$ is formalized in
both directions for every $B\ge0$, with value two at zero. The new proof uses actual noncommutative
trace-exponential derivatives and a dimension-independent operator-norm
estimate, together with the canonical comparison $c(B)V\le W\le V$.
It does not require BMV. The sharper finite-contrast BMV branch retains its
written-proof status.

[Complete statements, proofs, channel extension and prior-art discussion](MAIN_RESULT.md)

### 2. Capacity constrains a whole family of rare-event measures

For a classical channel used at capacity, write
$R=W(y\mid x)/q(y)$ and $M_t=\mathbb E R^t$. These moments give more
weight to unusually informative events as $t$ grows. For a channel with
at most $d$ inputs and outputs, with $d\ge2$, capacity $C$ in nats, and $0<t\le1$,

$$
M_t\le1+C\frac{d^{1+t}-(1+t)d+t}{d\log d-d+1}.
$$

At fixed positive capacity and increasing $d$, the optimal classical and
quantum moments have the respective leading scales

$$
\frac{Cd^t}{\log d},\qquad
\frac{C^{1-t}d^t}{(\log d)^{1-t}}.
$$

The note also proves the optimal quantum small-capacity scale at fixed
dimension and constructs fixed-size, fixed-capacity channels for which
$M_t$ is unbounded when $t>1$. These are ordinary/Petz Rényi moments of
the joint state relative to the product of its marginals. They are distinct
from optimized Rényi channel capacity and from a coding error exponent.

For a finite example, set capacity to **one bit** ($C=\log 2$) and allow
1,024 classical outputs or 1,024 quantum dimensions. Every classical
capacity-achieving system in the specified class has
$M_1\le120.410580$. The quantum construction achieves $M_1=1024$.
The separation concerns this particular likelihood moment; both systems
still have the same one-bit capacity.

[Complete envelope theorem, constructions and literature comparison](RENYI_RESOURCE_ENVELOPE.md)

A short [supplementary note](SMALL_WITNESS_AND_STRICTNESS.md) supplies an
exact two-symbol example showing why the arbitrary-input extension matters.
It also proves that the finite classical upper bound is always strict at
positive capacity; the matching result is its leading asymptotic scale.

**Formal scope:** the $t=1$ classical bound is proved strictly in Lean,
including both alphabet bounds, the zero-capacity equality case and the exact
binary witness. The complete finite family for every $0<t\le1$ is also
formalized through explicit real Stieltjes integrals, and `CapacityStrict`
proves strictness throughout that range at positive capacity. The theorem starts from actual global Shannon optimality
and includes deletion and reindexing of inactive inputs and unused outputs.
The exact quantum Fourier capacity and every nonnegative-order profile are
formalized, together with the unconditional dimension bound for arbitrary
PSD ensembles. Consequently the quantum order-two maximum is exactly $d$
at every $0<C\le\log d$. At zero information every moment equals one.
The leading quantum upper asymptotic is proved with constant one, uniformly
over actual ensembles. `QuantumLower` now constructs actual globally optimal
Fourier channels with exactly the prescribed capacity and matching leading
constant. The classical leading upper bound and the matching erasure
construction are also formalized. At every order $t>1$, Lean also proves
unbounded moments at exactly fixed capacity on a fixed alphabet, using
actual channels and globally maximizing positive priors. Other limits
have their separately recorded scope in [the registry](claims.json).
`QuantumSmallCapacity` and `QuantumSmallLower` also close both directions
of the fixed-dimension, vanishing-capacity quantum asymptotic, including
dimension two and exact capacity throughout the lower family. The
diagonal quantum embedding is now formalized in `QuantumClassical`,
including exact Holevo capacity, global optimality against all priors,
actual Petz moments and fixed-dimension unboundedness above order two.
`CapacityJensen` additionally proves the sharper finite envelope obtained
from the channel's actual information-cost distribution, with zero priors,
unused outputs and the removable scalar center included.

[Detailed capacity theorem coverage and audit](CAPACITY_FORMAL_COMPLETION.md)

### 3. What the physical example means for actual observations

The two-level family also allows a finite-sample calculation. Its optimal
equal-prior testing error after $n$ copies differs from an explicit pure-state
formula by at most $ne^{-B}$. At $n/B^2\to\tau$, the error tends to

$$
\frac{1-\sqrt{1-e^{-\tau a^2}}}{2},
$$

where $2a$ is the fixed contrast. This ties the changing information
statistics to an actual observation count. The pure-state limit is known
from earlier quantum statistics; the calculation here places it within the
same resource-constrained family.

[Finite-copy proof, moment hierarchy and scope of the limit](FINITE_SAMPLE.md)

**Formal scope:** both the finite-copy comparison and the displayed limit
are now Lean theorems for actual complex tensor-product states. The testing
error is defined as an infimum over all binary quantum effects. The proof
constructs the optimal pure-state effect and proves the mixed-state bounds;
it does not assume the testing formula as a scalar proxy.

### 4. One family connects the physical and capacity results

The formal Fourier pure-state construction has a faithful counterpart
$\rho_x=bI+cP_x$, with $b>0$, $c\ge0$ and $db+c=1$. Lean computes its
actual globally attained capacity, every nonnegative-order Petz moment,
and the logarithmic interval-width bound $B=\log(b+c)-\log b$. The physical
resource bounds then apply to these same matrices:

$$
V_{\rm cq}\le\kappa(2B)C-C^2,\qquad
M_t\le1+A_t(2B)C.
$$

At fixed finite background width, the moment approaches one as capacity
approaches zero. The pure family keeps its order-two moment equal to $d$
at every positive capacity because it lies at an unbounded spectral-width
boundary. The approach to that boundary, including the divergence of its
logarithmic interval-width parameter, is now formalized. Lean also proves a
strict binary quantum/classical separation at positive noise, so exact purity
is not required for the separation. This makes the relationship between the
two papers concrete.

An exact two-state example also proves a classical/quantum separation in
the smallest nontrivial dimension: the pure matrices with entries
$\frac1{17}\bigl(\begin{smallmatrix}16&\pm4\\\pm4&1\end{smallmatrix}\bigr)$
have global capacity $\log17-\frac{16}{17}\log16$, quantum moment two,
and exceed every classical capacity-achieving channel with the same
capacity and smaller alphabet size two. Positivity, capacity, moments and
the strict comparison are all formalized.

### 5. A structural reduction of the remaining optimization

The [finite-frontier addendum](FRONTIER_EXPLORATION.md) proves that the
largest variance-to-information ratio over arbitrary finite dimensions
equals a simpler optimization over an exceptional block embedded in an
increasingly large common background. It also proves that the background
state in this block can be restricted to two distinct eigenvalues, with
unrestricted multiplicities. At zero background spectral width, the exact
frontier is $\kappa(\Delta)$.

The actual normalized-state/block equivalence, including growing-dimension
dilution and closed-boundary approximation, now has a complete Lean proof.
The zero-background formula is formalized as well: every ratio below the
coefficient can be exceeded, while every finite positive-information pair
remains strictly below it. The
[frontier completion note](FRONTIER_FORMAL_COMPLETION.md) gives the exact
statements. The Lieb-concavity restriction to two background eigenvalues
remains part of the written dimension-reduction argument.

The subsequent [dimension-three proof](FRONTIER_DIMENSION_THREE.md) and
[dimension-two closure](FRONTIER_DIMENSION_TWO.md) reduce the full frontier
to an exact three-parameter scalar supremum over exceptional qubit blocks.
The last step uses the established log-concave varentropy inequality to
control the Hessian of a cubic trace exponential. This is a complete written
proof that survived separate internal reviews. Its complete analytic
chain has not been formalized in Lean. `FrontierDimension.lean`
now proves the actual irreducible-matrix dimension bound, alongside the
previous algebraic identities in `Frontier.lean`. `BoundaryMinimum.lean`
proves the boundary-minimum principle from the actual Frechet Hessian by
a negative quadratic perturbation. The specialized cubic Hessian and
log-concave varentropy interfaces remain written.

The new [saturation theorem](FRONTIER_SATURATION.md) proves that the internal
contrast can always use its full allowance. The frontier is therefore an
explicit maximum over two bounded scalar variables, attained by an
exceptional block and approached by the normalized dilution construction.
Its scalar and positive-measure comparison steps are Lean-verified in
`FrontierSaturation.lean`; its full matrix chain remains written. The
maximizing parameters have not been expressed in a closed elementary
formula. Numerical outputs in [exploration](exploration) are illustrations,
with no claimed global optimization certificates.

## Evidence and formal scope

The verification layers are deliberately explicit:

| Layer | What it establishes |
|---|---|
| Written proofs | Complete physical and capacity arguments, including the BMV comparison, matching asymptotic constructions and the exact reduction of the physical frontier to exceptional qubit blocks |
| Internal AI review | Separate derivations and adversarial readings of the two main manuscripts; no independent human review |
| Lean library | Strict finite classical envelope; matching classical and quantum large-alphabet limits; fixed-size supercritical unboundedness; actual quantum constructions and support boundaries; exact local and large-background physical coefficients; noncommutative trace calculus; finite-copy testing; actual matrix dimension and boundary-minimum theorems |
| Numerical diagnostics | Independent matrix reconstructions, random finite cases, capacity balance, tensor-product Helstrom checks and illustrative asymptotic examples |

The finite-contrast BMV entropy comparison and the complete two-dimensional
frontier reduction retain their written-proof status. The actual-channel
sharpness counterparts are formalized in both directions, including
capacity-achieving witnesses and the large-background limit.
The exact boundaries are recorded claim by claim. [VERIFICATION.md](VERIFICATION.md)
records the compiled declarations, recursive axiom audit, source hashes and
fresh replay; formal correctness does not establish novelty or scientific
acceptance.

## Relation to earlier work

The capacity project starts from the KL-cost weighting in the repository's
[existing dispersion manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/67286c6ccd2b4d862d930031dc0391fc69f4bbc7/notes/dispersion.tex). Sason and Verdú
already give the same scalar formula under a pointwise likelihood-ratio cap.
That also covers uniform optimal input distributions directly. The proposed
extension covers arbitrary optimal inputs using a weighted-mean constraint
and concavity, then derives the matching classical/quantum comparison.

The physical argument uses Stahl's BMV theorem, known canonical covariance
and skew information, and methods present in Rey-Bellet's recent quantum
robustness paper. Quantum coherence corrections and local pure-state
discrimination are established subjects. The proposed contribution is the
explicit combined resource bounds, their exact regimes, and the connection
to capacity and the higher moments. A targeted search did not settle
whether those precise results have appeared elsewhere. Both manuscripts
identify close primary sources and the remaining priority questions.

## Reproduce

From the repository root, using the existing locked Lean toolchain:

```sh
bash research/information-unification/tools/check-lean.sh
python3 -m pip install -r research/information-unification/requirements.txt
python3 research/information-unification/diagnostics/physical_resources.py
python3 research/information-unification/diagnostics/renyi_envelope.py
python3 research/information-unification/diagnostics/finite_copy.py
```

After a successful local proof gate, `tools/record_evidence.py` packages its
exact source hashes, compiled statements and replay logs. The
[hosted evidence packager](tools/record_hosted_evidence.py) validates downloaded
GitHub artifacts against their digests, checked commit, proof inputs, theorem
catalogue and numerical results before refreshing the archived receipt. Its
header documents the metadata schema and command.

The three numerical scripts run without network access or changes to source
files. Their stored outputs are in [results](results). The numerical
dependencies are isolated to this research package. The default `Extensions`
Lean target and its theorem registry retain their existing scope.

The optional frontier searches and their reproduction commands are described
in the addendum. A [three-dimensional follow-up](exploration/THREE_DIMENSIONAL_SEARCH.md)
records twelve earlier searches and their exact domain restrictions. Those
numerical searches did not establish the dimension reduction; its subsequent
written proof is linked above. Figure regeneration additionally uses
`matplotlib==3.10.8` with `tools/plot_results.py`.

To rebuild the two manuscripts and the companion argument with Pandoc, Tectonic and the DejaVu fonts:

```sh
python3 research/information-unification/tools/build_publication.py
```

Tectonic downloads its TeX bundle on first use; a complete XeLaTeX
installation is supported as a fallback. PDF typography may depend on the
installed font versions. The proof verification does not depend on the PDF
build. A few spectral-helper proof routes were adapted from QICLean;
[the attribution and license notice](third_party/NOTICE.md) records their
source. QICLean itself is not a build dependency.

![Analytic examples of the physical-resource and capacity-moment results](figures/information_resources.png)

The left panel uses the proved two-level formulas at fixed contrast two. The
right panel compares the explicit quantum construction with the classical
upper bound and an erasure construction, all at one-bit capacity. Curves
between integer alphabet sizes display the analytic formulas.

## Questions that remain

The physical frontier now has an exact two-parameter scalar characterization
using exceptional blocks of dimension at most two. The next mathematical
questions are whether the scalar maximizing parameters admit a simpler
formula and how
the boundary changes when relative information itself is fixed. Completing
the full frontier proof and the BMV analytic interface in Lean is a separate
formalization task. For the Rényi result, the sharp finite-alphabet classical
supremum and its equality cases remain open. A focused expert review of the
exact formulations and their prior art is needed before making a priority claim.
