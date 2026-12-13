# Information budgets: the common argument behind the two papers

Research directed by Willy Nilsson. Mathematical development, formalization,
implementation and writing by ChatGPT. This note explains the common proof
structure and records additional finite bounds. The change of measure and
standard inequalities used here are established mathematical tools; no
priority is claimed for those ingredients.

## 1. The question and the mathematical object

An average information quantity becomes useful for controlling fluctuations
only after specifying which further resources are available. The two papers
study different such resources. Their proofs can be expressed using the
same finite likelihood law and the same nonnegative relative-entropy cost.

Let a finite reference law have weights \(q_i\ge0\), and let \(r_i\ge0\)
be likelihood ratios, with

\[
\sum_i q_i=1,\qquad \sum_iq_ir_i=1.
\]

The compared law is \(P_i=q_ir_i\). Write

\[
\phi(r)=r\log r-r+1,\quad \phi(0)=1,\qquad
D=\sum_iq_i\phi(r_i)=\sum_iP_i\log r_i.
\]

Terms of the form \(0\log0\) are zero. Since \(\phi\ge0\), positive
information \(D>0\) defines another probability law,

\[
\boxed{\qquad \nu_i=\frac{q_i\phi(r_i)}D.\qquad}                 \tag{1}
\]

This law weights events by their contribution to relative entropy. Its
normalization is an exact identity, not a modeling assumption.

For every function \(f\) with \(f(1)=0\),

\[
\sum_iq_if(r_i)
 =D\,\mathbb E_\nu\!\left[\frac{f(R)}{\phi(R)}\right].          \tag{2}
\]

The quotient's value at one is irrelevant because that event has zero
\(\nu\)-weight. Equation (2) is formalized as
`InformationBudget.cost_transfer_identity`. In particular,

\[
V=D\,\mathbb E_\nu\!\left[
       \frac{R(\log R)^2}{\phi(R)}\right]-D^2,                   \tag{3}
\]

where \(V=\operatorname{Var}_{P}(\log R)\). For \(t>0\), put

\[
M_t=\sum_iP_ir_i^t,\qquad
g_t(r)=\frac{r^{1+t}-(1+t)r+t}{\phi(r)}.
\]

The same normalization gives

\[
M_t=1+D\,\mathbb E_\nu g_t(R).                                \tag{4}
\]

Thus a resource can act either by restricting possible likelihood ratios
or by restricting their averages under a specified law. Keeping track of
*which law* carries a resource constraint is essential.

## 2. Why zero cells must be retained

If \(r_i=0\), then \(P_i=0\), but the cost contribution is
\(q_i\phi(0)=q_i\). Deleting that reference mass changes the cost law.
The formal definitions include it.

For strictly positive ratios, setting \(U=\log R\) gives the familiar
equivalent identity

\[
q\phi(R)=P\bigl(e^{-U}-1+U\bigr).                              \tag{5}
\]

The physical proof uses this exponential remainder. The capacity proof
uses \(\phi\). They are the same cost on positive cells. Equation (5)
must not be extended to a zero ratio by treating \(\log0\) as a finite
information value. `InformationBudget.exp_cost_identity` proves the
positive-ratio identity, while `zero_ratio_cost` records the boundary term.

## 3. Three resource constraints and their consequences

### A. A bound on the possible log likelihoods

If \(U\le M\) and \(\mathbb E_Pe^{-U}=1\), the scalar remainder
argument gives

\[
V\le\kappa(M)D-D^2,\qquad
\kappa(M)=\frac{M^2}{e^{-M}-1+M},\quad \kappa(0)=2.
\]

It also bounds all nonnegative exponential orders. This is the support
constraint used in the physical paper.

For a faithful quantum pair, the Nussbaum–Szkoła spectral construction
provides an auxiliary likelihood law whose mean and variance equal the
actual relative entropy and ordinary relative-entropy variance. Its
positive exponential moments equal the actual Petz trace moments. It is
not asserted to be the outcome law of one common measurement.

The spectrum of \(\log\rho-\log\sigma\) does not by itself bound that
auxiliary likelihood support. A background log-spectral width \(B\) and
an operator-contrast width \(\Delta\) give the bound \(U\le B+\Delta\).
The resulting variance and moment inequalities are formally proved for
actual matrices in the original quantum modules.

The fixed-contrast qubit family explains the need for this distinction.
Its contrast operator has spectrum \(\{-a,a\}\), while its auxiliary
information law has values \(\{-B,0,B\}\). The new
`PhysicalSharpness.asymptotically_sharp_resource_growth` proves the exact
leading growth in \(B\): for every fixed positive allowed contrast and
every \(\varepsilon>0\), sufficiently large \(B\) gives a universal
coefficient \((1+\varepsilon)B\), while actual qubit states require a
coefficient greater than \((1-\varepsilon)B\).

The exact local coefficient at fixed \(B\ge0\) is now formalized as well.
The actual trace-exponential curvature is the canonical quadratic form
\(W+D^2\). Its monotonicity in the positive matrix argument and a
dimension-independent operator-norm estimate give
\[
\bigl(1-\delta e^{B+\delta}\bigr)(W+D^2)\le2D.
\]
Together with \(c(B)V\le W\), this yields the limiting coefficient
\(B/\tanh(B/2)\), with continuous value two at zero. Actual two-level
states prove necessity, including a maximally mixed witness for zero
background width. This local
argument does not use the positive BMV measure required by the sharper
finite-contrast branch; both proof routes are recorded with their exact scope.

### B. A bound under the relative-entropy cost law

At a classical channel's capacity-achieving prior, every active row has
the same divergence to the average output. This supplies

\[
\mathbb E_\nu R\le d,
\qquad d=\min\{\text{number of inputs},\text{number of outputs}\}.
\]

This is an average under \(\nu\), not a pointwise likelihood-ratio cap.
The exact binary example in the capacity paper has a likelihood ratio
\(5/2\) although its alphabet size is two.

For \(d>1\), the scalar supporting line for \(g_1(r)=(r-1)^2/\phi(r)\) gives

\[
M_1\le1+D\frac{(d-1)^2}{d\log d-d+1}.                         \tag{6}
\]

`InformationBudget.orderTwo_bound_from_cost` proves this for any finite
likelihood law with the stated cost budget. The channel specialization
is strict at positive capacity. `CapacitySupport` now derives it from
actual global Shannon optimality, including zero input weights and unused
output symbols. The support restriction and the transfer back to the
original alphabets are part of the proof.

The full \(0<t\le1\) finite classical family is now formalized in
`CapacityIntegral` and `CapacityFractional`. Its fractional branch derives
an affine majorant from exact real Stieltjes integrals and a proved weighted
covariance inequality. The final theorem assumes only an actual globally
maximizing prior and a stochastic channel; zero cells and support transport
are included. `CapacityStrict` proves strictness at every positive capacity
throughout \(0<t\le1\). Its quantitative certificate is the product of a
strictly positive supporting slope and the unused KL-cost budget.

### C. A dimension budget under the compared law

For a quantum ensemble, positivity and normalization give a different
resource inequality:

\[
\mathbb E_P R=M_1
 =\sum_xp_x\operatorname{Tr}\rho_x^2\bar\rho^{-1}\le d.        \tag{7}
\]

Here \(d\) is the output dimension. Unlike the classical constraint in
Section B, the expectation is under \(P\). Replacing it by an expectation
under \(\nu\) would be an unsupported strengthening.

The new quantum development proves (7) for all positive-semidefinite output
states, including pure states and singular averages. Negative powers use the
generalized inverse, zero on the kernel. `QuantumSupport` proves directly
from the actual average that its zero eigenvalues carry no compared
probability, then derives the exact normalized likelihood law. No support
condition is supplied by the caller.

For any \(k>1\), nonnegative relative-entropy cost gives

\[
P(\log R\ge k)\le\frac{D}{k-1}.
\]

Split \(M_t\) below and above this threshold. Below it, the contribution
is at most \(e^{tk}\). Above it, weighted Hölder and (7) give

\[
\boxed{\quad
M_t\le e^{tk}+d^t\left(\frac{D}{k-1}\right)^{1-t},
\qquad 0<t\le1,\ k>1.
\quad}                                                       \tag{8}
\]

The finite scalar bound is `InformationBudget.fractional_moment_bound`.
The quantum specialization is proved from actual matrices and actual
Holevo information for every probability prior. Capacity optimality is not
needed. With \(L=\log d\) and \(k=L-(2/t)\log L\), the normalized
right side tends to one. `QuantumAsymptotics.eventual_quantum_upper_bound`
proves the fully quantified statement: for fixed \(C>0\), \(0<t\le1\)
and every \(\varepsilon>0\), all sufficiently large dimensions and all
ensembles with information \(C\) satisfy

\[
M_t\le (1+\varepsilon)
       \frac{C^{1-t}d^t}{(\log d)^{1-t}}.                     \tag{9}
\]

The actual Fourier pure-state construction is also formalized. Given a
strictly positive spectrum \(q\) in dimension \(d\), its global capacity
is \(H(q)\) and its complete profile is
\(M_t=\sum_jq_j^{1-t}\). Lean proves the existence of such a spectrum
at every \(0<C\le\log d\), and hence the exact order-two maximum
\(Q_1(d,C)=d\). At zero information every moment is one, also formally
proved. `QuantumLower` now solves the spectrum's entropy constraint exactly
and proves the matching fractional-order lower limit for those actual
capacity-achieving states. The upper and lower leading constants agree.
The classical upper limit and the corresponding erasure-channel lower
limit are separately formalized as well.

The complementary limit at fixed dimension is formalized in
`QuantumSmallCapacity` and `QuantumSmallLower`:
\[
Q_t(d,C)-1\sim(d-1)^t
\left(\frac{C}{\log(1/C)}\right)^{1-t},\qquad C\downarrow0,
\quad d\ge2,\quad0<t\le1.
\]
The upper proof removes the unit baseline from the second-moment budget,
leaving the sharp resource \(d-1\). Its finite precursor follows from
\(\phi(r)\ge(\sqrt r-1)^2\), a likelihood split, and weighted Hölder.
The lower proof solves the small entropy constraint exactly and proves
the required inverse-entropy scaling before returning to actual Fourier
matrices. Thus both large-dimension and small-capacity limits share the
same information-cost framework, with different parts of its budget
becoming active.

### D. A finite-resource bridge between the constructions

The pure Fourier example lies at a singular spectral boundary. To connect
it to the physical resource theorem, replace each rank-one projector
\(P_x\) by

\[
\rho_x=bI+cP_x,\qquad b>0,\ c\ge0,\ db+c=1.
\]

These are faithful states whose logarithmic spectra lie in an interval of width
\(B=\log(b+c)-\log b\). Their actual uniform average is diagonal with
entries \(b+cq_j\). The exact capacity is the entropy of that average
minus the common output entropy. `QuantumDepolarized` proves global
optimality, the actual matrix logarithms and the profile

\[
M_t=\sum_j\left[b^{1+t}+
       \bigl((b+c)^{1+t}-b^{1+t}\bigr)q_j\right](b+cq_j)^{-t}.
                                                               \tag{10}
\]

The physical theorem now applies to these same states and proves

\[
V_{\rm cq}\le\kappa(2B)C-C^2,\qquad
M_t\le1+A_t(2B)C\quad(t\ge0).                                \tag{11}
\]

At a fixed finite \(B\), the latter bound forces each fixed positive-order
moment back toward one as capacity tends to zero. The pure family can
keep \(M_1=d\) at every positive capacity because it is outside that
fixed finite-background regime. This is a concrete compatibility check
between the two papers, using one family of actual quantum matrices.

`QuantumDepolarizedLimit` proves the boundary passage itself: along
\(c=1-db\), capacity and each fixed nonnegative-order profile converge
to the pure formulas as \(b\to0\), while the displayed logarithmic interval
width tends to infinity as \(b\downarrow0\). In the nontrivial binary
construction this parameter describes the two-level background spectrum.
The module also proves that a strict gap above the classical envelope
survives sufficiently small positive noise. An unconditional faithful binary
witness is included, with comparison to every classical capacity maximizer
at the same actual noisy capacity. Thus the separation persists away from
exact purity, while the singular limiting resource is tracked explicitly.

## 4. What this connects, and what it leaves distinct

The connection is an exact proof mechanism. A nonnegative cost adds up
to relative entropy; reweighting by that cost identifies the extra
likelihood resource that controls another information quantity. Physical
spectral resources give a support constraint. Classical capacity
stationarity gives a cost-weighted ratio budget. Quantum dimension gives
a ratio budget under the compared law, which yields a different bound.

These are mathematical statements within existing classical and quantum
information theory. They do not posit a new physical dynamics, identify
every higher moment with a direct measurement, or turn the moment scores
into a transmission rate.

The remaining questions are mathematically specific. The sharper
canonical-variance branch uses a positive trace-exponential representation
whose proof is the BMV/Stahl theorem. The finite-resource frontier now has a complete written reduction to
exceptional blocks of dimension at most two, and hence an explicit
two-parameter scalar maximum. The dimension proof connects a cubic
trace-exponential Hessian with the established varentropy bound for a
log-concave distribution on a five-dimensional simplex. It preserves the
distinction between optimizing a value and block diagonalizing every
admissible pair: many pairs with two-level backgrounds are irreducible in
higher dimensions. The full dimension reduction is not yet a Lean theorem;
its actual matrix dimension inequality, boundary minimum principle,
trace-exponential derivatives, algebraic core and canonical covariance
comparison are formalized. The final reduction from three
parameters to two follows from the now-proved saturation of internal
contrast. Its scalar shift inequality and positive-measure transfer are
also formalized; the projection's BMV representation remains a written input.
The remaining scalar maximizer has not been solved in closed form.

## 5. Relation to the source arguments

The cost-weighting step follows the earlier dispersion argument in the
user-supplied repository, pinned at
`67286c6ccd2b4d862d930031dc0391fc69f4bbc7`. Functional domination of
divergences, the Nussbaum–Szkoła construction, weighted Hölder, Donald's
identity, and matrix spectral calculus are established ingredients.
The manuscripts cite their sources and distinguish the proposed
contributions from those ingredients.

The formal ledger is `VERIFICATION.md`; the exact claim-to-declaration
mapping is `claims.json`. The scientific question of originality remains
separate from proof verification.
