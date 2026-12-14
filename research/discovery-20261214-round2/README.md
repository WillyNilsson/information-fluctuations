# Continuation II: sharp resource laws and the role of the environment

**14 December 2026. Research direction: Willy Nilsson. Mathematical
development, computation, internal review and writing: ChatGPT.**

This continues the isolated research branch from
[`da2cf4f5294d46948ff0f97b85774cf6db5e8913`](https://github.com/WillyNilsson/information-fluctuations/tree/da2cf4f5294d46948ff0f97b85774cf6db5e8913).
The original requested source snapshot was
`82c81a5ae7fff7dee0ab80725f712930a6995d0c`. The two manuscripts, formal
proofs, verification records and first continuation are preserved. This
round adds written research arguments and targeted diagnostics. It adds
no Lean declarations and makes no venue submission.

## What changed scientifically

Three previously unresolved questions now have written resolutions.

| Question from the first continuation | Result of this continuation | Scope |
|---|---|---|
| Can finite contrast increase the leading small-information fluctuation coefficient at fixed double commutator? | No. The exact coefficient is `sqrt(j/2)`, including an exact prescribed positive contrast. | All faithful finite-dimensional state pairs; uniform in dimension. |
| How strongly can a local observable's ordinary variance exceed its susceptibility? | A cubic bound gives optimal dimension growth `Theta(d^(1/3))` and optimal exponential rate `exp((2/3+o(1))x)`. | Fixed local interaction budget x=beta J, arbitrary finite baths; exact finite prefactors remain open. |
| What is the missing logarithmic factor in the classical high-order capacity envelope? | The complete critical asymptotic and leading constant are now determined. | At most d inputs, d>=3; upper proof permits any finite output alphabet. |

The shared mechanism becomes more precise. The ordinary variance,
canonical susceptibility and higher likelihood moments assign different
weights to rare spectral events. A local environment can make those
events predominantly quantum by coupling them to a large energy gap.
Normalization and capacity optimality independently limit how rare the
relevant directions may be. These are quantitative statements about the
defined resources; they do not supply a universal law of efficient
computation.

## 1. A direct sharp small-information bound

For normalized faithful states, put

\[
L=\log\rho-\log\sigma,\quad D=\operatorname{Tr}\rho L,\quad
N=\operatorname{Tr}\rho L^2=V+D^2,\quad M=\lambda_{\max}(L),
\]

\[
J=\operatorname{Tr}\rho[L,[-\log\rho,L]],\qquad
\kappa(z)=\frac{z^2}{z+e^{-z}-1},\quad\kappa(0)=2.
\]

The new inequality is

\[
\boxed{N\le D\,\kappa\!\left(M+\frac{J}{2N}\right),
\qquad N^2\le(M+2)DN+JD/2.}
\]

It follows that, for every fixed `Delta>0,j>=0`,

\[
\boxed{\lim_{\epsilon\downarrow0}
\sup_{\substack{0<D\le\epsilon,\;\operatorname{osc}(L)\le\Delta\\J\le j}}
\frac V{\sqrt D}=\sqrt{j/2}.}
\]

The same leading constant holds with `osc(L)=Delta` exactly. Qubits
approach the bounded-contrast limit; a scalar spectator level gives an
exact-width three-dimensional construction. Thus the fixed-positive-
contrast coefficient left open in the first round is resolved.

The proof uses the standard spectral likelihood variable X. Its first
two moments agree with those of L, but its third moment has the defect

\[
\mathbb E X^3=\operatorname{Tr}\rho L^3+J/2.
\]

Reweighting the law by `X^2/N` and applying Jensen to the convex exponential
remainder `h(x)=integral_0^1(1-s)e^(-sx) ds` gives the inequality. The
argument is independent of the old exceptional-block reduction, BMV,
and Falk-Bruch.

The cubic defect itself is established quantum-work mathematics, explicitly
present in Ma, Mitchell and Sela, PRL 135, 130402 (2025). The new candidate
contribution is the weighted-Jensen consequence and sharp information
envelope. See [the full derivation](agent-frontier/SHARP_SMALL_INFORMATION_LAW.md).

## 2. A sharp growth theory for local resources

Take a Gibbs state for

\[
H=I_S\otimes H_E+U,\qquad \beta\|U\|\le x,
\]

and a nonconstant local observable A on S. U includes every background
term touching S. The bath dimension and its Hamiltonian are unrestricted.
Write V for ordinary variance, W for canonical variance, and

\[
v_0=\operatorname{Var}_{I_S/d}(A),\qquad
\chi(A)=\frac{\operatorname{osc}(A)^2}{4v_0}.
\]

Stahl's explicit BMV measure contains positive atoms at the eigenvalues
of A. Their masses are the partition functions of the corresponding
compressed Hamiltonians, divided by the full partition function. Bounded
U protects a minimum amount of mass at every such eigenvalue, giving

\[
W\ge e^{-2x}v_0.
\]

Keeping this susceptibility floor inside the RMS-frequency comparison
yields

\[
\boxed{r^3-r\le\chi(A)x^2e^{2x},\qquad r=V/W.}
\]

Since `1<=chi(A)<=d/2`, a convenient explicit upper bound is

\[
\frac VW\le1+[(d/2)x^2e^{2x}]^{1/3}.
\]

The more informative form keeps chi. For a balanced plus/minus observable,
`chi=1`, independent of dimension. For a rank-one projection,
`chi~d/4`. The dimension cost arises from spectral rarity of the measured
observable.

There is a second bottleneck on the bath side. If its dimension is e and
its uncoupled Gibbs state is `tau_E`, the bound sharpens to

\[
r^3-r\le x^2e^{2x}
\min\{\chi(A),e\|\tau_E\|_\infty\}.
\]

A fixed bath dimension therefore prevents unbounded amplification even
when the local system grows. A thermally flat bath has
`e||tau_E||_infinity=1`, also giving dimension-independent control.
The exchange family below spends both local and bath dimension; with
upper bounds d and e the sharp joint growth is
`Theta_x(min(d,e)^(1/3))`. See the
[bath resource corollary](agent-locality/BATH_RESOURCE_COROLLARY.md).

An explicit exchange model with local and bath dimensions `m+1` has
interaction norm exactly x and gives, at fixed `x>0`,

\[
\frac VW\sim\frac13(x^2m)^{1/3}.
\]

Consequently, if `R_d(x)` is the optimal ratio with local dimension at
most d and arbitrary finite bath,

\[
\boxed{R_d(x)=\Theta_x(d^{1/3}).}
\]

A local qubit and one bath qubit also suffice to attain

\[
\frac VW\sim\frac{e^{-1/3}}3x^{1/3}e^{2x/3}
\quad (x\to\infty).
\]

Together with the upper bound, this proves

\[
\boxed{\lim_{x\to\infty}\frac{\log R_d(x)}x=\frac23
\quad\text{for every fixed }d\ge2.}
\]

The remaining polynomial factor lies between the exhibited `x^(1/3)`
and the upper `x^(2/3)`; neither the optimal prefactor nor the full finite
frontier is claimed solved. Bath energy scales vary along these optimizing
families. The result is not a low-temperature assertion for a single
fixed Hamiltonian, nor a theorem under additional uniform bath-energy or
interaction-geometry restrictions.

The minimal example is already quantitative. For a two-qubit model with
`x=4`, an exact rational interval calculation proves

\[
V/W>5.649,
\qquad 4\coth4<4.003.
\]

Thus replacing a global energy width by twice the local interaction norm
would fail. The bath can amplify local fluctuations beyond the isolated
system's limit.

The same growth exponents hold for the original ordinary information
ratio of Gibbs states differing by a local perturbation, at any fixed
positive contrast allowance. This follows from the canonical information
bound for the upper estimate and `V(rho||sigma_s)/D(rho||sigma_s)->2V(A)/W(A)`
for the lower constructions. See [the upper theorem and resource definitions](BMV_ATOMIC_LOCAL_BOUND.md)
and [the exact bath constructions](agent-locality/BATH_ASSISTED_LOCAL_FLUCTUATIONS.md).

## 3. The classical critical envelope is now exact to leading order

Let `A_t(d,C)` and `Q_t(d,C)` denote the source's capacity-achieving
classical and quantum Petz-moment envelopes, with moment shift `t>1`.
The Petz order is `1+t>2`. For classical channels, the original definition
bounds both alphabets by d; quantum output dimension is at most d and
the input count is unrestricted.

Fix `d>=3`, set `c_*=log(d-1)`, and let `C=c_*+delta`, `delta->0+`.
The completed asymptotic is

\[
\boxed{A_t(d,c_*+\delta)\sim
[\log(d-1)]^t\frac{\delta^{1-t}}{[\log(1/\delta)]^t}.}
\]

The new upper bound uses only the input-alphabet constraint, so the same
leading answer holds with arbitrary finite output alphabets. The known
generalized Z-channel supplies the matching construction. That family
is explicitly described in Shulman and Feder (2004), and is credited as
prior work; the candidate contribution is its critical high-order
extremality.

Combining this with the exact quantum answer from the first continuation
gives the complete separation asymptotic

\[
\boxed{\frac{Q_t}{A_t}\sim
\frac{[\log(1/\delta)]^{2t-1}}{[\log(d-1)]^t}.}
\]

Two pieces close the missing logarithm. Deleting one input and comparing
the resulting mixture divergences forces its optimal prior to be at
least asymptotic to `delta log(1/delta)/log(d-1)`. A sharp row moment/KL
comparison imposes another logarithmic penalty. Input entropy shows that
only one prior can vanish at this threshold, fixing the leading constant.

The binary endpoint is qualitatively different. The established optimal
prior restriction `1/e<p<1-1/e` bounds every classical likelihood ratio,
so for fixed t,

\[
A_t(2,C)=1+O_t(C)\longrightarrow1,
\]

while for `t>1`,

\[
Q_t(2,C)\sim[\log(1/C)/C]^{t-1}\longrightarrow\infty.
\]

These are moment-envelope statements at ordinary capacity, not
communication-rate or coding-exponent claims. See
[the critical proof](agent-capacity/CLASSICAL_CRITICAL_ASYMPTOTIC.md).
An additional [binary slope note](agent-capacity/BINARY_SLOPE_AND_INTERIOR_OPTIMA.md)
reduces its first correction to a scalar optimization and records a
provable interval of interior optimizers; full phase classification and
uniqueness are left open.

## Cross-thread connection and verification

The third-moment method extends to subnormalized comparison operators.
The conditional-information application and its relation to the latest
public entropy-rigidity threads are recorded separately in
[the conditional bridge](agent-frontier/SUBNORMALIZED_CONDITIONAL_BRIDGE.md).
It supplies a dimension-independent bound when contrast and the double
commutator are controlled. It does not improve the sibling's stronger
fixed-dimension `I log(1/I)` behavior, establish CMI sharpness, or settle
an unrestricted network-capacity question.

The local upper/lower arguments and their information transfer were
cross-reviewed by three other ChatGPT agents. The third-moment identity
and sharp coefficient were checked independently by the parent and
mechanism agents. The parent independently audited the classical
mixture, prior-floor, moment, and single-vanishing-input proof. No concrete
unresolved objection was found in the principal statements. This is
internal AI review, not external peer review or a novelty verdict.

The frontier agent additionally checked the binary slope reduction,
including nonuniform joint limits, both endpoint expansions, and the
bath-resource corollary. Those checks found no concrete gap and are
recorded in its internal review note.

Targeted diagnostics include 90-digit direct matrix checks, an exact
rational certificate for the minimal bath example, independent dense
matrix comparisons of the block formulas, 144 random local Gibbs
examples checking BMV atom floors and the cubic information bound, and
high-precision exact-capacity channel checks. The universal claims rest
on the written arguments. Numerical optimization is not presented as a
global certificate.

All diagnostic programs and results are included. `RESEARCH_STATUS.json`
records the result scope and file hashes. The root `plot_round2.py`
recreates the figure below from exact finite-family formulas and proved
envelopes.

![Continuation II quantitative comparisons](round2_overview.svg)

## What remains worth solving

The original exact finite `(B,Delta)` optimizer transition remains open.
For the newly specified local problem, the sharp exponents are established,
but finite coefficients and the polynomial factor at large x remain
unresolved. Restricting the bath's energy scales and geometry could change
the physically realizable frontier and is a distinct, promising question.
The classical capacity critical asymptotic is complete; its exact
finite-capacity envelope and the full binary optimizer phase diagram are
separate remaining questions.

The most useful scientific shift is that the environment has become an
explicit resource in the theory. Its effect can now be bounded, attained
in a minimal model, and distinguished from the spectrum of the local
observable itself.
