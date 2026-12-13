# Reduction of the exceptional-block frontier to dimension three

**Status.** The calculations below give a complete finite-dimensional written
reduction of the exceptional-block supremum to dimensions at most three,
using the variational and background-spectrum reductions proved in
`FRONTIER_EXPLORATION.md`. The subsequent note
`FRONTIER_DIMENSION_TWO.md` establishes the sharper reduction to dimension
two; the present note preserves the independent three-dimensional proof
step on which that conclusion rests.
The new three-dimensional reduction is not yet a Lean theorem: it uses
finite-dimensional differential calculus, a compactness argument, and a
dimension count. The actual matrix dimension inequality, spectral
multiplicity bounds and the irreducibility interface now have separate
Lean proofs in `FrontierDimension.lean`; optimizer stationarity and
compactness remain written interfaces. The ordinary/canonical covariance comparison
used in the compactness argument now has a separate actual-matrix Lean
proof in `Canonical.lean`.

## Why the background spectral restriction alone does not give dimension two

The established background-spectrum reduction restricts the normalized
background to two eigenvalues, with arbitrary multiplicities. Equivalently,
its logarithm has the form \(H = c I + B P\), where \(P\) is an orthogonal
projection. The perturbation \(L\) remains an arbitrary Hermitian matrix.
Jordan's two-projection lemma would apply if \(L\) were also affine in a
projection. It does not apply just because \(H\) has two eigenvalues.

There is an exact obstruction to that shortcut. In dimension three put

\[
P=\frac13\begin{pmatrix}1&1&1\\1&1&1\\1&1&1\end{pmatrix},
\qquad L=\operatorname{diag}(-d,0,d),\qquad d>0.
\]

Then \(P=P^*=P^2\). For every \(B>0\), the faithful normalized background

\[
\omega=\frac{e^{BP}}{\operatorname{Tr}e^{BP}}
       =\frac{I+(e^B-1)P}{e^B+2}
\]

has exactly two eigenvalues with log-width \(B\); also
\(\operatorname{osc}(L \oplus  0)=2d\). Nevertheless this pair is irreducible. Indeed, any matrix
commuting with \(L\) is diagonal because its diagonal entries are distinct.
If \(A=\operatorname{diag}(a_1,a_2,a_3)\) also commutes with \(P\), its \((i,j)\) commutator entry is
\((a_i-a_j)/3\), so all three diagonal entries agree. The common commutant is
therefore exactly the scalar matrices. A nontrivial simultaneous orthogonal
block decomposition would give a nontrivial commuting block projection,
which is impossible.

The same construction works in every dimension \(d\ge 3\): use a rank-one
projection whose generating vector has no zero coordinate, and a diagonal
perturbation with distinct entries. Commuting with the diagonal matrix
forces diagonality, and commuting with the rank-one projection forces every
diagonal entry to be equal.

This is **not** a counterexample to the conjecture that some maximizing or
approximating exceptional block has dimension at most two. It proves that
the conjecture needs a genuine optimization argument. The background
spectral reduction alone cannot turn every admissible pair into qubit blocks.

## Necessary equations for an active optimizer

Write

\[
N(L)=\operatorname{Tr}\omega L^2,\qquad
G(L)=\operatorname{Tr}\omega L+
       \operatorname{Tr}e^{\log\omega-L}-1,
\qquad R=N/G.
\]

Here \(G>0\) for nonzero \(L\), as established in the first frontier note.
Set \(\tau =\exp(\log \omega -L)\); this matrix is positive but is generally not normalized.
At a differentiable interior critical point with ratio \(r\), variation of
the whole Hermitian matrix \(L\) gives

\[
\omega L+L\omega=r(\omega-\tau).
\]

This follows from
\(dN[L](E)=\operatorname{Tr}E(\omega L+L\omega)\) and
\(dG[L](E)=\operatorname{Tr}E(\omega-\tau)\). It cannot be imposed on directions blocked by the
spectral-width constraint. In particular, endpoint eigenvalues need the
corresponding one-sided optimality inequalities.

For variations within a fixed unitary orbit of \(L\), which preserve all
its eigenvalues and hence preserve the width constraint, the necessary
condition is the weaker commutator equation

\[
[L,\,\omega L+L\omega-r\omega+r\tau]=0.
\]

If the reduced background is \(\omega =mI+kP\) and
\(\log \omega =cI+BP\), this can also be written

\[
[P,\,k(L^2-rL)-rB\tau]=0.
\]

The identity follows using \([\log \omega -L,\tau ]=0\). It is also exactly the
stationarity equation obtained by rotating \(P\) while holding its rank and
the spectrum of \(L\) fixed. Thus those two families of rotational variations
do not supply independent constraints; simply counting both does not yield
an extra dimension restriction.

## A positive reduction theorem for full interior stationary points

The stronger full-gradient equation does yield a genuine reduction. Assume
\(B>0\), \(m>0\), \(k>0\), \(\omega =mI+kP\), and \(\log \omega =cI+BP\). Let \(L\ne 0\) be a full
interior stationary point of \(R\), so every Hermitian variation is allowed,
and put \(r=R(L)>0\). The full-gradient equation is

\[
r\tau=r\omega-\omega L-L\omega.
\]

Because \(\tau =\exp(\log \omega -L)\) commutes with \(\log \omega -L\), expansion of its
commutator gives

\[
k[P,L^2]+\bigl(B(2m+k)-kr\bigr)[P,L]=0.
\]

Consequently, for

\[
\alpha=\frac{B(2m+k)}k-r,
\qquad C=L^2+\alpha L,
\]

both \(P\) and \(L\) commute with the Hermitian matrix \(C\). Decompose into the
orthogonal spectral subspaces of \(C\). Within any one such subspace, \(L\)
satisfies the scalar quadratic equation \(z^2+\alpha z=\lambda\), and therefore has at
most two eigenvalues. If there are two, write its restriction as an affine
function of an orthogonal projection \(Q\); if there is only one, its
restriction is scalar. Jordan's lemma for the two projections \(P,Q\) then
gives common invariant subspaces of dimension at most two. The scalar case
can be diagonalized with \(P\) in one-dimensional subspaces. Thus \(\omega\) and \(L\)
have a common orthogonal block decomposition with blocks of size one or two.

Each block gives an admissible normalized exceptional pair after dividing
the restricted background by its trace. Its background log-width is at
most \(B\), and \(\operatorname{osc}(L_{\mathrm{block}}\oplus0)\) is at most that of the original \(L\).
Let \(w_j=\operatorname{Tr} \omega _j\), and let \(N_j,G_j\) be the numerator and denominator for
the normalized block. The scalar shift of the logarithm under normalization
shows exactly that

\[
N=\sum_j w_jN_j,\qquad G=\sum_j w_jG_j.
\]

If \(L_j=0\), both terms vanish and that block is omitted. For every other
block, \(G_j>0\). Since \(L\ne 0\), at least one such block remains, and

\[
R=\sum_{j:G_j>0}\frac{w_jG_j}{G}\frac{N_j}{G_j}
\]

is a convex combination. Therefore **every nonzero full interior stationary
value is bounded by the supremum of the one- and two-dimensional
exceptional-block values**. This is a proved finite-dimensional written
reduction, using the standard two-projection Jordan lemma. It is not yet a
Lean theorem, and does not establish that a constrained global optimizer
is interior or even attained.

## The boundary case for the stationary-point argument

At a constrained stationary point with fixed interval \(lI\le L\le uI\), the
normal-cone condition instead has the form

\[
\omega L+L\omega-r\omega+r\tau=Z_+-Z_-,
\quad Z_\pm\ge0,
\]

where \(Z_+\) is supported on the \(u\)-eigenspace and \(Z_-\) on the
\(l\)-eigenspace. This normal form follows directly from elementary feasible
variations, with no constraint-qualification assumption. Write the
Hermitian gradient as \(A\). Every unitary conjugation of \(L\) remains in the
box, so \(\operatorname{Tr}(A[K,L])=0\) for every skew-Hermitian \(K\), and hence \([A,L]=0\).
Thus \(A\) is block diagonal in the spectral subspaces of \(L\). On an
interior eigenspace, sufficiently small Hermitian perturbations of either
sign remain in the box; their first derivatives force that block of \(A\)
to vanish. On the upper endpoint eigenspace, negative positive-semidefinite
perturbations are feasible; the maximum condition gives \(\operatorname{Tr}(AE)\ge0\) for
every positive-semidefinite \(E\) there, so that block of \(A\) is positive
semidefinite. The corresponding positive perturbations on the lower
endpoint force its block to be negative semidefinite. These are precisely
\(Z_+\) and \(-Z_-\) above. The interval has positive width, so its two endpoint
eigenspaces are disjoint.

The same commutator calculation gives

\[
\left[P,L^2+\alpha L-\frac Bk(Z_+-Z_-)\right]=0.
\]

The multipliers commute with \(L\), but need not be scalar on either endpoint
eigenspace and need not commute with \(P\). As a result, a spectral fiber of
the new commuting matrix need not contain only two eigenvalues of \(L\).
Optimizing the scalar location of the interval supplies a trace condition
on the endpoint multipliers when that location is free; it does not by
itself remove the matrix-valued multipliers.

This stationary-point argument does not by itself give dimension two.
The boundary structure nevertheless allows a complete reduction to
dimension three, as follows.

## Boundary fibers have at most three levels for each of two operators

Put \(q(x)=x^2+\alpha x\), \(Z=Z_+-Z_-\), and
\(F=q(L)-(B/k)Z\). The preceding calculation shows that \(F\) commutes with
both \(P\) and \(L\). Decompose into its orthogonal spectral fibers \(F=zI\).
All the operators in the stationarity equation preserve these fibers.

In such a fiber, every eigenvalue of \(L\) strictly inside \((l,u)\) satisfies
\(q(x)=z\), because the endpoint multipliers vanish there. There are at most
two such interior eigenvalues. If there are two, say \(x_1<x_2\), then

\[
q(l)-z=(l-x_1)(l-x_2)>0.
\]

But on the lower endpoint eigenspace,
\(F=q(l)I+(B/k)Z_-\ge q(l)I\), so that endpoint cannot occur in the fiber \(F=zI\).
Only the upper endpoint can be added to the two interior roots. If there
is at most one interior root, adding both endpoints also gives at most
three levels. Thus \(L\) has at most three distinct eigenvalues on each fiber.

There is a second spectral restriction. Set \(T=BP-L\). Since
\(\omega =mI+kP\), necessarily \(\log \omega =(\log m)I+BP\), and hence \(\tau =m \exp(T)\).
On the fiber, substitute
\(Z=(k/B)(L^2+\alpha L-zI)\) into the stationarity equation. Expanding
\(T^2=B^2P-B(PL+LP)+L^2\) gives exactly

\[
T^2+(r-B)T-\frac{Brm}{k}\bigl(e^T-I\bigr)=zI.
\]

The scalar function

\[
\psi(t)=t^2+(r-B)t-\frac{Brm}{k}(e^t-1)
\]

has strictly negative third derivative because \(B,r,m,k>0\). Four distinct
solutions of \(\psi (t)=z\) would give a zero of \(\psi '''\) by three applications of
Rolle's theorem. Consequently \(T\) also has at most three spectral values
on the fiber. Finally \(L+T=BP\) has at most two.

## An elementary dimension bound for a (3,3,2) Hermitian triple

The following finite-dimensional argument avoids invoking the classification
of algebras associated with Dynkin diagrams.

Let \(A_1+A_2+A_3=0\) be an irreducible Hermitian triple on \(\mathbb C^d\). For each \(i\),
let

\[
\mathcal O_i=\{[K,A_i]:K^*=-K\},
\]

a real vector space of Hermitian matrices. If the eigenvalue multiplicities
of \(A_i\) are \(m_{ij}\), diagonalizing \(A_i\) shows that

\[
\dim_{\mathbb R}\mathcal O_i=d^2-\sum_jm_{ij}^2.
\]

Consider the real-linear sum map from the direct sum of these three spaces
to the Hermitian trace-zero matrices. The trace-inner-product orthogonal
complement of its image consists exactly of trace-zero Hermitian matrices
commuting with every \(A_i\). Irreducibility forces each such matrix to be
scalar: otherwise one of its nontrivial spectral subspaces is a common
invariant subspace. Trace zero then forces the scalar to vanish. The sum
map is therefore onto and has rank \(d^2-1\).

Its kernel contains the global conjugation directions

\[
K\longmapsto([K,A_1],[K,A_2],[K,A_3]),
\]

because the three matrices sum to zero. This map has kernel exactly \(i\mathbb R I\)
in the skew-Hermitian space, again by irreducibility, so its image has real
dimension \(d^2-1\). Rank-nullity now gives

\[
\sum_{i,j}m_{ij}^2\le d^2+2.
\]

If the three spectral cardinalities are at most \((3,3,2)\), Cauchy–Schwarz
on each multiplicity list gives the opposite estimate

\[
\sum_{i,j}m_{ij}^2\ge\frac{d^2}{3}+\frac{d^2}{3}+\frac{d^2}{2}
=\frac76d^2.
\]

Hence \(d^2\le 12\) and the integer \(d\) is at most three. This uses only real
linear maps and their dimensions; no integrability of orbit tangent
directions or smoothness of an orbit intersection is assumed.

Apply the lemma within each spectral fiber to
\((A_1,A_2,A_3)=(L,T,-BP)\), and then decompose into irreducible common invariant
subspaces. Since the matrices are Hermitian, orthogonal complements of
common invariant subspaces are invariant too. Every resulting block has
dimension at most three. It is also invariant for \(\omega\), and the block
quotient averaging argument above applies. Thus **every nonzero maximizer
for a fixed two-level background has value bounded by the supremum of
admissible exceptional blocks in dimensions at most three**.

As a consistency check, the same \((3,3,2)\) dimension bound follows from
Theorem 2 of Krugljak–Popovych–Samoilenko,
[*The spectral problem and star-representations of algebras associated with
Dynkin graphs*](https://arxiv.org/abs/math/0407418). Their two nondegenerate
E6 possibilities both have ambient dimension three. That classification
is not required by the elementary proof just given.

## From maximizers to the full supremum, including the puncture at zero

Fix \(B>0\), \(\Delta >0\), a finite dimension, and a faithful normalized two-level
background \(\omega\). The set

\[
\mathcal K_\Delta=\{L=L^*:\operatorname{osc}(L\oplus0)\le\Delta\}
\]

is compact: the spectral-width condition is closed and implies
\(-\Delta I\le L\le \Delta I\). The quotient is continuous on this set except at the removed
point \(L=0\). That point cannot be ignored without a separate argument.

Matrix exponential analyticity and the standard second derivative formula
give, uniformly over the finite-dimensional unit sphere of Hermitian \(A\),

\[
G(tA)=\frac{t^2}{2}\operatorname{form}(\omega,A)+O(t^3),
\qquad N(tA)=t^2\operatorname{Tr}\omega A^2.
\]

The first-order terms cancel because \(\operatorname{Tr}\omega=1\). The verified covariance
comparison gives
\(\operatorname{form}(\omega,A)\ge c(B)\operatorname{Tr}(\omega A^2)\), and faithfulness bounds \(\operatorname{Tr}(\omega A^2)\) below by a positive
constant times the squared Hilbert–Schmidt norm. It follows that

\[
\limsup_{L\to0,L\ne0}R(\omega,L)\le 2/c(B).
\]

The one- and two-dimensional block supremum is at least \(2/c(B)\). Indeed,
the explicit normalized qubit pair has \(L\) with eigenvalues \(\pm a\),
\(N=a^2\), \(G=D=\tanh(B/2)a^2/B\), so its exceptional quotient is exactly
\(B/\tanh(B/2)=2/c(B)\) for any \(0<a\le \min(B,\Delta /2)\).
Therefore, any candidate whose value exceeds the three-dimensional
block supremum also exceeds the limiting value at zero. Remove a sufficiently
small neighborhood of zero: compactness then gives a nonzero global maximizer
whose value is at least that candidate's value.

Choose an interval \([l,u]\) of width \(\Delta\) containing both the spectrum of that
maximizer and zero. The matrix box \(\{lI\le L\le uI\}\) is contained in
\(\mathcal K_\Delta\), so the same matrix maximizes the quotient on that box. The first-order
normal-cone condition used above follows by admissible Hermitian variations
and supplies the endpoint-supported positive multipliers. There is no need
to assume that the interval location is itself an interior variable.

The preceding dimension-three decomposition contradicts the supposedly
larger value. Combined with the established background extreme-point
reduction, this proves

\[
\boxed{\quad
F(B,\Delta)
=\sup_{1\le d\le3}\ \sup_{\substack{\omega>0,\ \operatorname{Tr}\omega=1\\
\operatorname{osc}(\log\omega)\le B\\
L=L^*\ne0,\ \operatorname{osc}(L\oplus0)\le\Delta}}
\frac{\operatorname{Tr}\omega L^2}
{\operatorname{Tr}\omega L+\operatorname{Tr}e^{\log\omega-L}-1}
\quad}.
\]

Here \(F\) is the all-dimensional normalized-state variance/relative-entropy
frontier from the earlier exact reduction. This statement concerns a
supremum; it does not assert attainment by a normalized pair in fixed
dimension. The exceptional blocks are realized by the earlier dilution
construction, including its treatment of boundary contrast slack.

The case \(B=0\) already has the scalar answer \(\kappa (\Delta )\). The zero-contrast case
has no nonidentical faithful normalized pair and is excluded from the
positive-resource theorem above. This proof step reduces the remaining
question from arbitrary dimension to whether genuine three-dimensional
exceptional blocks can outperform one- and two-dimensional ones. The
subsequent note `FRONTIER_DIMENSION_TWO.md` answers that question in the
negative by a separate optimization argument. No numerical scan is used
in the present dimension-three proof.

## A second-variation check, not a resolution of the last case

At a constrained local maximum, a rank-one perturbation supported in an
interior \(\lambda _i\) eigenspace is feasible in both signs. The Hessian of \(N-rG\)
in that direction is

\[
2\omega_{ii}-r\operatorname{form}(\tau,E_{ii}).
\]

The upper canonical/arithmetic comparison gives
\(\operatorname{form}(\tau,E_{ii})\le\tau_{ii}\), and the interior first-order equation gives
\(r\tau_{ii}=(r-2\lambda_i)\omega_{ii}\). Nonpositivity of the Hessian therefore implies
\(\lambda _i\le (r-2)/2\). This is a necessary test only. The quadratic vertex is
\((r-B \coth(B/2))/2\), so this test does not by itself rule out the larger
interior root or remove the remaining three-dimensional case.

For the two-projection decomposition used in the interior argument, a
primary reference is P. R. Halmos,
[*Two Subspaces*](https://www.ams.org/tran/1969-144-00/S0002-9947-1969-0251519-5/S0002-9947-1969-0251519-5.pdf),
Transactions of the American Mathematical Society 144 (1969), 381–389.

The commutator/centralizer dimension estimate above belongs to the
established additive Deligne–Simpson and Scott-type dimension machinery.
See W. Crawley-Boevey, *On matrices in prescribed conjugacy classes with
no common invariant subspace and sum zero*,
[arXiv:math/0103101](https://arxiv.org/abs/math/0103101),
[DOI:10.48550/arXiv.math/0103101](https://doi.org/10.48550/arXiv.math/0103101).
The formal implementation of this estimate and its application to the
present spectral restrictions do not assert a new general dimension
inequality.

## Canonical bound and BMV

The desired entropy/canonical-covariance comparison is equivalent to

\[
f''(0)\,\frac{e^{-M}-1+M}{M^2}\le D,
\quad
f(t)=\operatorname{Tr}e^{\log\rho-tL},
\quad f(0)=f(1)=1,
\quad -f'(0)=D.
\]

One tempting elementary route would establish
\(f''(t)\ge \exp(-Mt)f''(0)\) from \(L\le MI\), and then integrate twice. That comparison
is a noncommutative positivity assertion. It does not follow from scalar
convexity of the exponential, nor from operator monotonicity of the
exponential (which fails). The BMV representation proves it, but replacing
that representation by the comparison as an unproved hypothesis would only
hide the same proof obligation.

The independent ordinary/canonical covariance comparison is tractable by
the actual matrix spectral theorem and scalar logarithmic means. Formalizing
that comparison isolates BMV as the remaining substantive ingredient in the
sharper branch; it does not claim an elementary replacement for BMV.
