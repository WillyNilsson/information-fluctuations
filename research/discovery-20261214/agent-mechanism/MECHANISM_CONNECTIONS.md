# Modular-frequency resources and the limits of an information-to-complexity principle

14 December 2026. Research directed by Willy Nilsson; mathematical work and
internal analysis by ChatGPT. Source baseline: information-fluctuations
`82c81a5ae7fff7dee0ab80725f712930a6995d0c`.

This is a research notebook, not a new manuscript or a priority claim. All
new statements below are written deductions. No additional Lean declarations
were produced. The key variance comparison is the established Falk–Bruch
inequality, derived here in the notation needed by this project. The proposed
connection is its application to the project's finite-contrast information
bound, together with a sharply scaled witness and an explicit computational
counterexample. Novelty has not been established.

## 1. The background width is a worst-case modular-frequency budget

Let rho and sigma be faithful finite-dimensional density matrices. Set

\[
L=\log\rho-\log\sigma,\quad D=\operatorname{Tr}\rho L>0,
\quad A=L-DI,
\]

\[
V=\operatorname{Tr}\rho A^2,\qquad
W=\int_0^1\operatorname{Tr}(\rho^sA\rho^{1-s}A)\,ds.
\]

In an eigenbasis of rho, let its eigenvalues be p_i, let
z_ij=log p_i−log p_j, and let ell_ij be their logarithmic mean, with
ell_ii=p_i. Then

\[
V=\sum_{ij}\frac{p_i+p_j}{2}|A_{ij}|^2,
\qquad W=\sum_{ij}\ell_{ij}|A_{ij}|^2.
\]

The quotient of the two weights is

\[
c(|z|)=\frac{2\tanh(|z|/2)}{|z|},\qquad c(0)=1.
\]

Thus W/V is exactly an average of c over the frequencies actually coupled
by A. The existing background width B merely replaces every such frequency
by its largest possible value. It is not intrinsically the only physical
resource available.

### A state-dependent RMS replacement

Define the squared commutator resource

\[
S=\operatorname{Tr}\rho[\log\rho,A]^*[\log\rho,A],
\qquad b_{\rm rms}=\sqrt{S/V}.
\]

The partial fraction expansion

\[
c(\sqrt{x})=
\sum_{k=0}^{\infty}\frac{8}{(2k+1)^2\pi^2+x}
\]

shows that x↦c(sqrt(x)) is decreasing and convex on x≥0. With the
ordinary-variance weights, the average of z² is S/V. Jensen therefore gives

\[
\boxed{W\ge c(b_{\rm rms})V.}
\tag{1}
\]

This recovers W≥c(B)V because b_rms≤B, but can be much stronger when the
observable does not couple to the extreme background levels. It is an
elementary spectral/Jensen consequence, not a newly introduced covariance.

## 2. A nonlinear information bound requiring no global spectral width

Define the nonnegative double-commutator resource

\[
J=\operatorname{Tr}\rho[A,[-\log\rho,A]].
\tag{2}
\]

The sign in (2) is essential. Its spectral representation is

\[
J=\sum_{ij}(p_i-p_j)(\log p_i-\log p_j)|A_{ij}|^2
 =\sum_{ij}\ell_{ij}z_{ij}^2|A_{ij}|^2\ge0.
\tag{3}
\]

Use the canonical weights ell_ij|A_ij|²/W as a probability distribution.
Their mean squared frequency is J/W. The ratio of ordinary to canonical
weight is

\[
f(x)=\frac{\sqrt{x}}2\coth\frac{\sqrt{x}}2,
\quad f(0)=1.
\]

The partial fraction expansion

\[
f(x)=1+2x\sum_{k=1}^{\infty}\frac1{x+4\pi^2k^2}
\]

proves that f is increasing and concave. Jensen yields the Falk–Bruch
comparison

\[
V\le W f(J/W)
 =\frac12\sqrt{JW}\coth\left(\frac12\sqrt{J/W}\right).
\tag{4}
\]

The right side is increasing in W. For example its partial fraction
expansion is a sum of increasing functions of W. Also sinh(x)≥x implies
x coth(x)≤sqrt(1+x²). Consequently

\[
V^2\le W^2+JW/4.
\tag{5}
\]

Let M=lambda_max(L), which is nonnegative by normalization, and put

\[
K=\kappa(M)D-D^2,
\qquad \kappa(x)=\frac{x^2}{x-1+e^{-x}},\quad\kappa(0)=2.
\]

The source manuscript proves W≤K using the established BMV representation.
Combining it with (4) and (5) gives

\[
\boxed{
 V\le\frac12\sqrt{JK}\coth\left(\frac12\sqrt{J/K}\right),
 \qquad V^2\le K^2+\frac14JK.
}
\tag{6}
\]

At J=0 the continuous value is K. Here D>0 implies V,W,K>0; the
zero-information pair is handled directly by rho=sigma.

If only osc(L)≤Delta is given, replace M by Delta. The result requires no
bound on osc(log rho). In particular, bounded J and bounded Delta imply
V=O(sqrt(D)) as D tends to zero. A sequence with a nonvanishing ordinary
variance and vanishing relative entropy must have unbounded J. More
quantitatively, whenever V>K,

\[
J\ge \frac{4(V^2-K^2)}{K}.
\tag{7}
\]

This is an information application of a known thermal comparison. It must
not be described as a new fluctuation-dissipation theorem.

### The square-root exponent cannot be improved

Use the source's isospectral qubit family, writing its background width as
B and its half contrast as a:

\[
r=\tanh(B/2),\quad s=a/B,\quad c=\sqrt{1-s^2},\qquad
\rho_\pm=(I+r(cZ\pm sX))/2.
\]

Exactly,

\[
D=ra^2/B,\quad V=a^2-D^2,
\quad J=2Bra^2(1-a^2/B^2).
\tag{8}
\]

Fix j>0 and choose a²=j/(2B). For sufficiently large B this is admissible
and J<j. Then

\[
J\to j,\qquad D\sim\frac{j}{2B^2},\qquad
V\sim\frac{j}{2B},\qquad
\frac{V}{\sqrt D}\to\sqrt{j/2}.
\tag{9}
\]

The contrast tends to zero, so K~2D. Equation (6) has the same leading
constant in this regime. Thus the exponent one half and that shrinking-
contrast coefficient are sharp for bounded double-commutator resource.
No exact leading coefficient is asserted for the whole fixed-positive-
Delta optimization.

## 3. Local Gibbs perturbations: what locality does and does not provide

Assume beta>0. For rho proportional to exp(−beta H), and sigma proportional to
exp(−beta(H+P)), the information operator is beta P plus a scalar. Hence

\[
J=\beta^3\langle[P,[H,P]]\rangle_\rho.
\tag{10}
\]

If H=sum_X h_X and P is supported on S, only terms touching S contribute.
Writing J_S=sum_{X intersect S nonempty}||h_X|| gives

\[
0\le J\le4\beta^3\|P\|^2J_S.
\tag{11}
\]

Therefore (6) gives volume-independent continuity of the ordinary
information variance for fixed beta, fixed perturbation strength, and
bounded total interaction strength touching the perturbation support.
The global energy range may diverge with the volume.

This statement applies to comparing two Gibbs preparations differing by a
local perturbation. An actual mutual-information operator involves marginal
logarithms and is generally not supported on that region, so that problem
requires separate analysis.

### A stronger, deliberately non-sharp linear bound at fixed local support

There is a direct refinement when dim(H_S)=d_S is fixed. Suppose

\[
H=I_S\otimes H_E+V_{SE},\qquad \|V_{SE}\|\le J_{\rm loc},
\]

and sigma differs from rho by a perturbation P_S⊗I_E. This V_SE includes
every onsite or interaction term touching S. It cannot omit a large local
background field.

First the reduced Gibbs state has the lower bound

\[
\rho_S\ge \frac{e^{-2\beta J_{\rm loc}}}{d_S}I_S.
\tag{12}
\]

For a proof, fix a unit vector psi in S and diagonalize H_E, with
eigenvectors e_j and energies E_j. Scalar Jensen for the spectral measure
of H in psi⊗e_j gives

\[
\langle\psi,e_j|e^{-\beta H}|\psi,e_j\rangle
\ge e^{-\beta\langle\psi,e_j|H|\psi,e_j\rangle}
\ge e^{-\beta J_{\rm loc}}e^{-\beta E_j}.
\]

Summing and using trace-exponential monotonicity to obtain
Z_H≤d_S e^(beta J_loc) Z_E proves (12) in every vector psi. No operator
monotonicity of the exponential has been assumed.

The global information operator L is beta P_S plus a scalar, so

\[
[\log\rho,L]=-\beta[V_{SE},L].
\]

Subtracting the midpoint of L's spectral interval gives

\[
S\le\beta^2J_{\rm loc}^2\operatorname{osc}(L)^2.
\]

On the other hand (12) and the two extreme eigenvalues of L imply

\[
V\ge \frac{e^{-2\beta J_{\rm loc}}}{2d_S}
       \operatorname{osc}(L)^2.
\]

Both equations concern the original global quantities. No local logarithm
is substituted for a global one. It follows that

\[
b_{\rm rms}\le
b_*:=\sqrt{2d_S}\,\beta J_{\rm loc}e^{\beta J_{\rm loc}}.
\]

Combining (1) with the source's canonical information inequality proves

\[
\boxed{V\le
\frac{\kappa(\Delta)D-D^2}{c(b_*)},
\qquad \Delta=\beta\operatorname{osc}(P_S).}
\tag{13}
\]

This coefficient is crude and no optimality claim is made. Its point is
that fixed-support, bounded-strength local Hamiltonians permit a linear
bound independent of the total system size. Merely bounding unnormalized
commutators is substantially weaker. Local Gibbs marginals bounded away
from zero, independently of total volume, are established in the Hamiltonian
learning and equilibrium-certification literature; see Bakshi et al.,
Corollary 2.14, and Fawzi et al., supplementary Lemma 2.10, listed below.
The elementary proof of (12) is included to fix the specific constant and
the exact bounded-support assumptions used here. No priority is claimed
for the local spectral-floor principle.

### An interacting spin-chain example

Take an open chain with

\[
H_N=-h\sum_{i=1}^N Z_i-g\sum_{i=1}^N X_i
    -J_c\sum_{i=1}^{N-1}Z_iZ_{i+1},\qquad P=\lambda X_1.
\]

The terms touching the perturbed spin have norm at most
J_loc=|h|+|g|+|J_c|, and d_S=2. Therefore (13) has a coefficient independent
of N. For h>0, the expectation difference between the two fully
Z-polarized product vectors is 2hN, so osc(H_N)≥2hN. The global background
width B_N=beta osc(H_N) consequently diverges at least linearly with N.
The local result remains fixed.

For the explicit parameters h=0.4, g=0.2, J_c=0.3, beta=0.7, lambda=0.15,
the proven coefficient in (13) is about 3.059352. The diagnostic evaluates
the actual Gibbs matrices for N=2 through 7. Their global background widths
increase from 1.310556 to 5.145764, while the actual ratios V/D run from
2.088110 to 2.092935. Their RMS modular frequencies remain below 0.826,
far below the volume-growing global width. These finite numerical values
illustrate the proved volume-independent estimate; they do not establish
an infinite-chain numerical limit.

## 4. Compatibility with the sibling thermal obstruction

The public sibling repository `thermal-information-fluctuations` proves a
separable two-qubit sequence where interaction norms, every fixed-order
commutator norm, and every fixed-window imaginary-time perturbation norm
vanish while ordinary information variance divided by mutual information
diverges. Both absolute information and absolute variance vanish.

That result rules out obtaining a uniform linear ratio from absolute
perturbation norms alone. It does not contradict (6), which is nonlinear,
or (13), which additionally bounds every background term touching a fixed
support. The sibling construction lets those background fields grow.
Nor does it control the normalized resource S/V in (1). Normalization by
the fluctuation scale is the key distinction.

The relevant public notes were read on 14 December 2026:

- [Canonical interaction bound](https://github.com/WillyNilsson/thermal-information-fluctuations/blob/main/notes/CANONICAL_INTERACTION_BOUND.md).
- [Energy conservation and obstruction](https://github.com/WillyNilsson/thermal-information-fluctuations/blob/main/notes/ENERGY_CONSERVATION_AND_OBSTRUCTION.md).

## 5. Identical information profiles can require very different computations

All quantities above, all Petz moments, and unrestricted discrimination are
invariant under a simultaneous unitary change of basis. Computational access
depends on the specified gates, readout, and classical processing. An
elementary example shows that a universal complexity law cannot be inferred
from these scalar invariants.

Let d=2^n, fix 0<eta<1, and take any balanced Boolean sign function
f:{0,1}^n→{−1,+1}. Put

\[
O_f=\operatorname{diag}(f(x)),\quad
\rho_f=(I+\eta O_f)/d,\quad
\sigma_f=(I-\eta O_f)/d,
\quad b=\log\frac{1+\eta}{1-\eta}.
\]

Every f gives faithful commuting states with exactly

\[
B=b,\quad\Delta=2b,\quad D=\eta b,
\quad V=b^2(1-\eta^2),
\]

\[
\operatorname{Tr}\rho_f^{1+t}\sigma_f^{-t}
=\frac{1+\eta}{2}e^{tb}+\frac{1-\eta}{2}e^{-tb}.
\tag{14}
\]

Their unrestricted equal-prior success probability is (1+eta)/2. The
function f(x)=(−1)^x_1 permits this optimum by measuring one qubit.
Every other balanced f is a simultaneous permutation conjugate of this
same pair, and therefore has the same full information profile.

### A counting lower bound, including quantum measurements

Fix a finite gate set of one- and two-qubit gates. Measurement circuits
start with the n-qubit state and clean ancillas, use at most s gates, and
finally measure one designated output bit. Classical processing must also
be implemented by gates. There is no free oracle for f and no free arbitrary
classical postprocessing. Nonuniform circuits may depend on f.

For one such circuit, let E be its induced binary effect and
e_x=⟨x|E|x⟩ in [0,1]. Its success advantage for the pair is

\[
\frac\eta d\left|\sum_x f(x)e_x\right|.
\]

Let f be uniformly random among balanced functions. Set
a_x=e_x−(1/d)sum_y e_y, so sum a_x²≤d/4. The balanced condition gives
sum f(x)e_x=sum f(x)a_x. Independent Rademacher signs satisfy Hoeffding's
bound

\[
\Pr\left(\left|\sum_x f(x)a_x\right|\ge d\epsilon\right)
\le2e^{-2d\epsilon^2}.
\]

Conditioning on balance increases that probability by at most sqrt(2d),
because binomial(d,d/2)/2^d≥1/sqrt(2d). Consequently

\[
\Pr_{\rm balanced}(\text{advantage}\ge\eta\epsilon)
\le2\sqrt{2d}\,e^{-2d\epsilon^2}.
\tag{15}
\]

Only 2s ancillas need be touched by an s-gate circuit. Relabeling unused
ancillas, the number of such circuits is bounded by

\[
N_s\le(s+1)(n+2s)[g(n+2s)^2]^s
\]

for a fixed constant g depending on the finite gate set. A union bound with
(15) shows that, for every fixed epsilon in (0,1/2), some balanced f has
advantage below eta epsilon for every circuit with

\[
s\le c_\epsilon\frac{2^n}{n}
\tag{16}
\]

when n is sufficiently large, with a positive constant c_epsilon.
The result is existential; an efficiently preparable explicit hard family
is not claimed. A random truth table already has an exponentially large
description.

The example shows the exact limitation relevant here: identical spectra,
physical widths, entropy, variance, and entire moment profiles do not
determine computational accessibility. Even commuting states suffice.
Locating or recognizing a two-dimensional exceptional block can require
information not present in the two scalar frontier parameters. This is a
straightforward counting application in the established field of restricted
measurements and strong quantum complexity, not a new complexity separation.

## 6. Connections worth retaining

1. The resource controlling ordinary versus canonical variance is an
   observable-weighted distribution of modular frequencies. The global
   background width, its RMS replacement, and the Falk–Bruch
   double-commutator comparison are different summaries of that distribution.
2. The exceptional-block frontier describes concentration of information
   cost into a small sector. Its dimension and sampling costs are distinct
   from the circuit complexity needed to access the sector.
3. Absolute commutator control supplies nonlinear stability; normalized
   modular-frequency control supplies linear stability. Confusing these
   statements would repeat the sibling thread's failed approaches.
4. A useful next theoretical question is a sharp tradeoff between
   information D, variance V, contrast Delta, and J, especially whether the
   small-D leading coefficient at fixed positive Delta is sqrt(J/2).
   Equation (6) proves a finite bound and (9) fixes the shrinking-contrast
   coefficient, but does not settle that broader optimization.

## 7. Primary-source checks and scope

- H. Falk and L. W. Bruch, *Susceptibility and Fluctuation*, Physical Review
  **180**, 442–444 (1969), [DOI](https://doi.org/10.1103/PhysRev.180.442).
  The original publisher abstract explicitly states susceptibility/variance
  comparisons using the first frequency moment and a double commutator.
  Equations (3)–(5) above independently derive the version used here.
- L. W. Bruch, *Susceptibility and Fluctuation. II. Determination of the
  Frequency Moments*, Physical Review B **2**, 721 (1970),
  [DOI](https://doi.org/10.1103/PhysRevB.2.721).
- F. G. S. L. Brandao, W. Chemissany, N. Hunter-Jones, R. Kueng and
  J. Preskill, *Models of Quantum Complexity Growth*, PRX Quantum **2**,
  030316 (2021), [author PDF](https://www.preskill.caltech.edu/pubs/preskill-2021-complexity.pdf),
  [DOI](https://doi.org/10.1103/PRXQuantum.2.030316). Its definition of strong
  complexity uses restricted distinguishing measurements. The balanced
  classical-label construction above is an elementary related application.
- Z. Ji, Y.-K. Liu and F. Song, *Pseudorandom Quantum States* (2018),
  [author preprint](https://eprint.iacr.org/2018/544.pdf). This is broader
  context for computational versus statistical indistinguishability;
  no cryptographic assumption or theorem from it is needed above.
- A. Bakshi, A. Liu, A. Moitra and E. Tang, *Learning quantum Hamiltonians
  at any temperature in polynomial time*,
  [arXiv:2310.02243v2](https://arxiv.org/html/2310.02243v2),
  Corollary 2.14, “No small local marginals.” It gives a local-observable
  second-moment lower bound whose constants depend on locality, interaction
  degree and temperature, without the total system size. Theorem 2.13
  attributes an underlying variance estimate to Anshu, Arunachalam,
  Kuwahara and Soleimanifar. This literature means that local spectral
  lower bounds must be treated as established context.
- H. Fawzi, O. Fawzi and S. O. Scalet, *Certified algorithms for equilibrium
  states of local quantum Hamiltonians*, Nature Communications (2024),
  [DOI](https://doi.org/10.1038/s41467-024-51592-3),
  [author-deposited supplementary information](https://api.repository.cam.ac.uk/server/api/core/bitstreams/77f601c5-f487-4710-80d3-ffcf18694498/content),
  Lemma 2.10. It applies the preceding local-observable bound to obtain a
  positive subsystem spectral floor for a KMS state, independently of
  volume. It does not assert equation (13) in the passages inspected.

An indexed December 2026 preprint, *Thermal Envelopes for Quantum Fisher
Information: Static-Correlator Bounds and Thermodynamic-Limit Witness
Ceilings*, arXiv:2612.10986, appears directly relevant to spectral moment
optimization. The official arXiv record could not be opened during this
check. Its mirrored claims are not used as support for any theorem here.
Its content and provenance should be checked before claiming any novelty
in moment refinements of Falk–Bruch.

The included numerical diagnostic tests actual random matrix identities and
bounds, the local-Gibbs corollary, and the qubit scaling. It is a regression
check, not a proof or priority certificate. On the recorded run it passed
100 generic matrix pairs, 40 random local-Gibbs pairs, six interacting
spin-chain pairs, and six analytic evaluations of the square-root witness.
