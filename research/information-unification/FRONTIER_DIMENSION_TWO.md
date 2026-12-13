# The exceptional-block frontier reduces to dimension two

13 December 2026. Research direction: Willy Nilsson. Mathematical
development and independent checks: ChatGPT research agents.

**Status and scope.** This is a complete written argument for the remaining
dimension-three-to-dimension-two reduction. It uses the established
log-concave varentropy theorem of Fradelizi–Madiman–Wang, as well as standard
contour and divided-difference formulas. These ingredients and their
application below have **not** been formalized in Lean. The abstract boundary
minimum principle is now proved from the actual Frechet Hessian in
`BoundaryMinimum.lean`, and the actual matrix dimension inequality is proved
in `FrontierDimension.lean`. Together with the algebraic identities in
`Frontier.lean`, these certify substantial ingredients, but not the complete
analytic theorem in this note.

The dimension-three reduction is preserved separately in
`FRONTIER_DIMENSION_THREE.md`. The exact exceptional-block and background
spectrum reductions are in `FRONTIER_EXPLORATION.md`. This note proves the
two-dimensional conjecture stated there, conditional only on those written
reductions and the cited established theorems. It does not assert a closed
elementary formula for the remaining three-parameter scalar optimization or
attainment by a normalized pair of qubit states. The subsequent
[saturation theorem](FRONTIER_SATURATION.md) proves that the internal
contrast can use its full allowance. It turns the three-parameter supremum
below into an attained maximum over two bounded parameters. The present
note preserves the dimension-reduction step used by that theorem.

## 1. Statement and the remaining task

For a faithful normalized matrix \(\omega\) and a nonzero Hermitian matrix \(L\), put

\[
N(\omega,L)=\operatorname{Tr}\omega L^2,
\qquad
G(\omega,L)=\operatorname{Tr}\omega L+
\operatorname{Tr}e^{\log\omega-L}-1,
\qquad R=N/G.
\]

The earlier proof establishes \(G>0\) whenever \(L\ne 0\). The exceptional-block
admissibility conditions are

\[
\omega>0,\quad \operatorname{Tr}\omega=1,\quad
\operatorname{osc}(\log\omega)\le B,\quad
L=L^*\ne0,\quad \operatorname{osc}(L\oplus0)\le\Delta.
\tag{1}
\]

The extra zero in the last condition is essential. For \(B>0\), \(\Delta >0\),
write the normalized-state frontier as

\[
F(B,\Delta)=\sup_{\rho,\sigma}
\frac{V(\rho\Vert\sigma)}{D(\rho\Vert\sigma)}
\]

where the supremum runs over faithful trace-one states \(\rho,\sigma\) with positive relative
entropy, \(\operatorname{osc}(\log\rho)\le B\), and
\(\operatorname{osc}(\log\rho-\log\sigma)\le\Delta\). The previous
notes prove that this frontier equals the exceptional-block supremum, and
that the latter can be
restricted to dimensions at most three. The background spectrum can also
be restricted to two eigenvalues with ratio exactly \(e^B\), with unrestricted
multiplicities before the dimension reduction.

**Theorem 1 (dimension two).** For every \(B>0\), \(\Delta >0\),

\[
\boxed{\quad
F(B,\Delta)=
\sup_{1\le d\le2}\ \sup_{(\omega,L)\text{ satisfying the resource bounds}}
\frac{\operatorname{Tr}\omega L^2}
{\operatorname{Tr}\omega L+\operatorname{Tr}e^{\log\omega-L}-1}.
\quad}
\tag{2}
\]

The normalized pairs defining \(F\) remain faithful and can have arbitrarily
large dimension. Equation (2) identifies the size of the exceptional block
that approaches the supremum through the earlier dilution construction.
It does not replace that construction by a claim about normalized qubit
pairs. Boundary contrast values use the same slight scaling of \(L\) and
subsequent dilution as in the earlier proof.

It suffices to show that any three-dimensional exceptional block with a
two-level background is dominated by a block of size at most two. If a
three-dimensional background initially has three eigenvalues, first apply
the earlier background extreme-point reduction with \(L\) fixed. At least
one two-level background has no smaller quotient. A scalar background
commutes with \(L\) and immediately splits into one-dimensional blocks.

## 2. A two-dimensional minimum principle

We first record a calculus lemma. Subscripts denote partial derivatives in
the real coordinates \((u,v)\).

**Lemma 2.** Let \(\Omega\) be a compact, nondegenerate triangle in \(\mathbb R^2\). Suppose
\(F\) is \(C^2\) on an open neighborhood of \(\Omega\), with

\[
F_{vv}>0,\qquad
\det\operatorname{Hess}F\le0
\quad\text{on }\Omega.
\tag{3}
\]

For every affine function \(\ell\), the minimum of \(F-\ell\) on \(\Omega\) is attained on
the boundary of \(\Omega\).

**Proof.** Put \(J=F-\ell\). For \(\varepsilon>0\), consider
\(J_\varepsilon(u,v)=J(u,v)-\varepsilon u^2\). Its Hessian determinant is

\[
\det\operatorname{Hess}J_\varepsilon
=\det\operatorname{Hess}F-2\varepsilon F_{vv}<0.
\tag{4}
\]

An interior local minimum of a twice differentiable function has a
positive-semidefinite Hessian and hence a nonnegative determinant.
Consequently every global minimum of \(J_\varepsilon\), which exists by
compactness, lies on the boundary of \(\Omega\).

Let \(m_\partial=\min_{\partial\Omega}J\) and
\(R=\max_{(u,v)\in\Omega}u^2\). The boundary is nonempty and compact, so
both quantities exist. If \(x_\varepsilon\) is a boundary minimizer of
\(J_\varepsilon\), then for every \(x\in\Omega\),

\[
J(x)\ge J_\varepsilon(x)
\ge J_\varepsilon(x_\varepsilon)
\ge m_\partial-\varepsilon R.
\]

Letting \(\varepsilon\downarrow0\) gives \(J(x)\ge m_\partial\) throughout
\(\Omega\), proving the claim. This perturbation argument also works for
any nonempty compact planar domain. \(\square\)

Only the non-strict determinant inequality is needed. No strictness or
equality characterization of the log-concave theorem below is assumed.

## 3. The Hessian of a cubic trace exponential

Fix a real number \(s\). For real \((u,v)\), let

\[
P_{u,v}(z)=z^3-sz^2+uz-v.
\]

Define the real analytic function

\[
\mathcal F(u,v)=\operatorname{Tr}\exp C(u,v),\qquad
C(u,v)=
\begin{pmatrix}0&0&v\\1&0&-u\\0&1&s\end{pmatrix}.
\tag{5}
\]

The characteristic polynomial of this companion matrix is \(P_{u,v}\).
Thus, at points where all three roots \(t_1,t_2,t_3\) are real,

\[
\mathcal F(u,v)=e^{t_1}+e^{t_2}+e^{t_3},
\tag{6}
\]

with algebraic multiplicities. Formula (5) makes analyticity through
repeated roots explicit. It does not require the companion matrix to be
Hermitian or diagonalizable.

**Lemma 3.** At every real-rooted point \((u,v)\),

\[
\mathcal F_{vv}>0,\qquad
\det\operatorname{Hess}\mathcal F\le0.
\tag{7}
\]

**Proof.** Choose a positively oriented contour surrounding the three
roots. Locally in the coefficients, the same contour gives

\[
\mathcal F=
\frac1{2\pi i}\oint e^z\frac{P'(z)}{P(z)}\,dz.
\]

For a coefficient direction \((a,b)\), the polynomial perturbation is
\(h(z)=az-b\). Differentiating once and integrating a derivative around the
closed contour gives

\[
D\mathcal F[(a,b)]
=-\frac1{2\pi i}\oint\frac{e^zh(z)}{P(z)}\,dz.
\]

Differentiating a second time gives the exact expression

\[
D^2\mathcal F[(a,b),(a,b)]
=\frac1{2\pi i}\oint\frac{e^z(az-b)^2}{P(z)^2}\,dz.
\tag{8}
\]

There is no extra factor of two in (8): the first derivative has already
been integrated by parts. The right side is the fifth confluent divided
difference of \(z\mapsto e^z(az-b)^2\) at the six real knots

\[
(t_1,t_1,t_2,t_2,t_3,t_3).
\]

The contour formula and the Genocchi–Hermite formula for divided differences
give a convenient probabilistic expression. Let
\(S=(S_1,\ldots,S_6)\) be uniformly distributed on the five-dimensional standard
simplex \(S_j\ge0\), \(\sum_jS_j=1\), and let \(Z\) be its scalar product with those six
knots. Then the divided difference of a smooth function \(f\) is
\(\mathbb E[f^{(5)}(Z)]/5!\). These formulas include repeated knots by continuity; see
de Boor, *Divided Differences*, Section 9, particularly the contour and
Genocchi–Hermite representations.

Put

\[
A=\frac{\mathbb E e^Z}{5!}>0,\qquad
d\nu=\frac{e^Z}{\mathbb E e^Z}\,d\mathbb P.
\tag{9}
\]

The elementary derivative identity

\[
\frac{d^5}{dz^5}\bigl(e^z(az-b)^2\bigr)
=e^z\bigl((az-b)^2+10a(az-b)+20a^2\bigr)
\]

therefore turns (8) into

\[
D^2\mathcal F[(a,b),(a,b)]
=A\left[
\bigl(a\mathbb E_\nu Z-b+5a\bigr)^2
+a^2\bigl(\operatorname{Var}_\nu Z-5\bigr)
\right].
\tag{10}
\]

In particular,

\[
\mathcal F_{vv}=A,\quad
\mathcal F_{uv}=-A(\mathbb E_\nu Z+5),\quad
\mathcal F_{uu}=A(\mathbb E_\nu Z^2+10\mathbb E_\nu Z+20),
\]

and

\[
\det\operatorname{Hess}\mathcal F
=A^2\bigl(\operatorname{Var}_\nu Z-5\bigr).
\tag{11}
\]

The tilted measure \(\nu\) has a log-concave Lebesgue density in \(\mathbb R^5\): it is
proportional to the exponential of an affine function on the full-dimensional
simplex and zero outside that convex set. On the simplex, its log density
differs from \(Z\) by a constant. The established log-concave varentropy
inequality, \(\operatorname{Var}(\log f(X))\le n\) for a log-concave probability density on
\(\mathbb R^n\), therefore gives

\[
\operatorname{Var}_\nu Z\le5.
\]

This is Theorem 2.3 of Fradelizi–Madiman–Wang; their definition permits a
convex potential taking the value \(+\infty\) outside a convex support. Equations
(9) and (11) prove (7). Repeated roots cause no difficulty in either the
divided-difference representation or the log-concave density. \(\square\)

For a direct normalization check, at the triple root zero the formulas give
\(F_{vv}=1/120\), \(F_{uv}=-1/24\), and \(F_{uu}=1/6\), agreeing with the Taylor series
of (5). This check is not used as a proof.

## 4. Projection weights give an affine coefficient triangle

Consider a three-dimensional two-level normalized background

\[
\omega=mI+kP,\qquad m>0,\ k>0,\quad
B=\log((m+k)/m)>0,
\]

where \(P\) is an orthogonal projection. The cases \(P=0\) or \(P=I\) are
scalar and already split into one-dimensional blocks. If \(L\) has at most
two eigenvalues, the two-projection lemma applied to \(P\) and the spectral
projection of \(L\) gives common blocks of dimension at most two.

It remains to consider a nonscalar projection and three distinct eigenvalues
of \(L\). Diagonalize \(L=\operatorname{diag}(\lambda_1,\lambda_2,\lambda_3)\), and set \(D=-L=\operatorname{diag}(d_1,d_2,d_3)\).
In dimension three either \(P\) or \(I-P\) has rank one. Write this rank-one
projection as \(vv^*\) and let \(p_i=|v_i|^2\). Diagonal phases commute with \(L\)
and do not affect any of the quantities in the quotient. We may therefore
take \(v_i=\sqrt{p_i}\), and vary \(p\) over the closed probability triangle.

For rank-one \(P\), put \((a,b,\eta )=(m,k,B)\); for rank-two \(P\), put
\((a,b,\eta )=(m+k,-k,-B)\). In both cases

\[
\omega(p)=aI+bv(p)v(p)^*,\qquad
\log\omega(p)=(\log a)I+\eta v(p)v(p)^*.
\tag{12}
\]

These matrices remain faithful, normalized, and isospectral as \(p\) varies,
including at the boundary. Moreover

\[
\begin{aligned}
N(p)&=a\sum_i\lambda_i^2+b\sum_i p_i\lambda_i^2,\\
\mu(p)&=\operatorname{Tr}\omega(p)L
       =a\sum_i\lambda_i+b\sum_i p_i\lambda_i,\\
\operatorname{Tr}e^{\log\omega(p)-L}
       &=a\operatorname{Tr}e^{D+\eta v(p)v(p)^*}.
\end{aligned}
\tag{13}
\]

Thus \(N\) and \(\mu\) are affine in \(p\). The spectrum of \(L\) is unchanged, so
the contrast condition in (1) is unchanged.

Let \(Q(z)=\prod_i(z-d_i)\), \(Q_i(z)=\prod_{j\ne i}(z-d_j)\). The determinant lemma,
first away from the three \(d_i\) and then by polynomial continuation, gives

\[
\det(zI-D-\eta vv^*)=Q(z)-\eta\sum_i p_i Q_i(z).
\tag{14}
\]

Its coefficient of \(z^2\) is constant because \(\sum_i p_i=1\). Write the polynomial
as \(z^3-sz^2+uz-v\); the remaining coefficients \((u,v)\) depend affinely on
\(p\). This affine map is invertible on the plane \(\sum_i p_i=1\).

For completeness, write \(S=\sum_i d_i\) and \(\sigma_2=\sum_{i<j}d_i d_j\). A variation
\(\delta p\) with \(\sum_i\delta p_i=0\) gives

\[
\delta u=-\eta\sum_i d_i\delta p_i,
\qquad
\delta v=\eta\sum_i(d_i^2-Sd_i)\delta p_i.
\tag{15}
\]

If both vanish, then \(\sum_i\delta p_i=\sum_i d_i\delta p_i=\sum_i d_i^2\delta p_i=0\). The Vandermonde
matrix is invertible because the \(d_i\) are distinct, and \(\eta \ne 0\), so
\(\delta p=0\). This proves the claimed affine invertibility.

The closed probability triangle is consequently mapped to a compact,
nondegenerate triangle \(\Omega\) in the coefficient plane. Every point of this
triangle is real-rooted, because (14) is the characteristic polynomial of
the Hermitian matrix \(D+\eta vv^*\). Its trace exponential is exactly the
analytic function \(F\) in (5). Hence Lemmas 2 and 3 apply on the whole
triangle, including any repeated-root boundary points.

## 5. Pushing every three-dimensional quotient to a smaller block

Take any \(p_0\) in the triangle and let \(r=R(\omega(p_0),L)>0\). The positivity
follows from \(\omega >0\), \(L\ne 0\), and \(G>0\). For any other \(p\), define

\[
H(p)=N(p)-rG(p)
     =N(p)-r\mu(p)+r-ra\mathcal F(u(p),v(p)).
\tag{16}
\]

Here \(ra>0\); all terms other than the last are affine in \((u,v)\) by the
invertibility just proved. Maximizing \(H\) is therefore equivalent to
minimizing \(F-\ell\) for an affine \(\ell\). Lemma 2 gives a boundary point \(p_*\)
that attains the global maximum of \(H\). Since \(H(p_0)=0\),

\[
H(p_*)\ge0,
\qquad
R(\omega(p_*),L)\ge r,
\tag{17}
\]

where division is legitimate because \(G(\omega(p_*),L)>0\).

At a boundary point at least one \(p_i\) is zero. Its coordinate vector is
then a common eigenvector of \(L\) and the rank-one projection \(vv^*\).
Thus \(\omega(p_*)\) and \(L\) have a common orthogonal decomposition into blocks
of sizes one and two, possibly further reducible. Their normalized block
quotients retain the background and contrast bounds in (1).

Explicitly, if \(w_j\) is the trace of the restricted background and \(N_j,G_j\)
are formed after dividing it by \(w_j\), logarithmic scalar shifts give

\[
N=\sum_jw_jN_j,\qquad G=\sum_jw_jG_j.
\]

For a zero restriction \(L_j=0\), both \(N_j\) and \(G_j\) vanish. Omit those
blocks. All remaining \(G_j\) are strictly positive, and at least one remains
because \(L\ne 0\). Consequently the full quotient is the convex combination

\[
R=\sum_{j:G_j>0}\frac{w_jG_j}{G}\,R_j.
\]

At least one block of dimension at most two therefore has quotient at
least the value in (17), and hence at least the original value \(r\).

This argument works for every three-dimensional two-level block; it does
not assume an attained maximum of the original frontier, an interior
optimizer, or strict spectral contrast slack. Combined with the preceding
dimension-three and background reductions, it proves Theorem 1. \(\square\)

## 6. An explicit three-parameter formula for the finite frontier

For \(B>0\), the two-dimensional background extreme-point reduction permits
fixing its eigenvalue ratio at \(e^B\). After a joint unitary change of basis,
write

\[
\omega=\frac{I+r_B Z}{2},\quad r_B=\tanh(B/2),\qquad
L=tI+a\bigl(cZ+\sqrt{1-c^2}X\bigr),
\]

where \(a\ge 0\), \(-1\le c\le 1\), and \(X,Z\) are the usual Hermitian Pauli matrices.
The eigenvalues of \(L\) are \(t\pm a\). The contrast condition including zero is
equivalent to

\[
0\le a\le\Delta/2,\qquad |t|\le\Delta-a.
\tag{18}
\]

Indeed, if the two eigenvalues straddle zero, their width is \(2a\); if they
have the same sign, the width after including zero is \(|t|+a\). Together
these are exactly (18). The zero matrix is only \((t,a)=(0,0)\) and is
excluded. Scalar one-dimensional blocks are already represented by \(a=0\)
in dimension two, regardless of \(B\).

Direct Pauli algebra gives

\[
\begin{aligned}
N&=t^2+a^2+2tr_Bac,\\
G&=t+r_Bac+
e^{-t}\frac{\cosh\sqrt{B^2/4+a^2-Bac}}{\cosh(B/2)}-1.
\end{aligned}
\]

Define the explicit scalar quotient

\[
\mathcal R_B(t,a,c)=
\frac{t^2+a^2+2t\tanh(B/2)ac}
{t+\tanh(B/2)ac+
e^{-t}\cosh\sqrt{B^2/4+a^2-Bac}/\cosh(B/2)-1}.
\]

Consequently Theorem 1 is the exact finite scalar characterization

\[
\boxed{\quad
F(B,\Delta)=
\sup_{\substack{0\le a\le\Delta/2,\ |t|\le\Delta-a\\
-1\le c\le1,\ (t,a)\ne(0,0)}}\mathcal R_B(t,a,c).
\quad}
\tag{19}
\]

The denominator is positive throughout this punctured parameter domain by
the actual matrix remainder argument. Equation (19) is an exact reduction,
not an asserted elementary solution of the scalar maximization. It includes
commuting cases \(c=\pm 1\), scalar contrasts \(a=0\), and noncommuting cases.
The limiting puncture and the distinction between an exceptional block
and a normalized state pair remain as described above.

For \(B=0\), the previous scalar result already gives
\(F(0,\Delta )=\kappa (\Delta )\). At \(\Delta =0\) there is no nonidentical faithful normalized pair
with positive relative entropy; that case is excluded rather than assigned
an artificial quotient.

## 7. Extension to a rank-one background in any dimension

The mechanism is not special to cubic polynomials. Let a monic polynomial
of degree \(d\ge 3\) have only real roots. Fix all its coefficients except the
last two, written as \(uz-v\), and let \(F\) be the sum of the exponentials
of its roots, counted with multiplicity. The companion-matrix definition
again makes \(F\) analytic in \((u,v)\). The calculation in Section 3 now has
\(2d\) repeated knots and uses the divided difference of order
\(n=2d-1\). For the exponentially tilted uniform \(n\)-simplex,

\[
D^2F[(a,b),(a,b)]
=A\left[(a\mathbb E_\nu Z-b+na)^2+
a^2(\operatorname{Var}_\nu Z-n)\right],
\qquad A=\frac{\mathbb E e^Z}{n!}>0.
\]

The same established log-concave theorem gives
\(F_{vv}=A>0\) and \(\det\operatorname{Hess}F=A^2(\operatorname{Var}_\nu Z-n)\le0\) on every real-rooted coefficient
slice.

Consequently, a faithful normalized two-level background that is an affine
function of a rank-one projection, or of its complement, can be reduced
directly to blocks of dimension at most two in any finite dimension.
Here are the additional details needed for that statement.

First suppose \(L\) has distinct eigenvalues, and the rank-one generating
vector has strictly positive weights in its eigenbasis. The rank-one
determinant identity (14) remains valid in dimension \(d\). Its affine map
from weights to the \(d-1\) non-leading, non-trace coefficients is invertible:
if \(\sum_i\delta p_i Q_i(z)=0\), evaluate at each distinct \(d_j\) to obtain
\(\delta p_j Q_j(d_j)=0\), and \(Q_j(d_j)\ne 0\) forces \(\delta p_j=0\).

At an interior weight vector, fix all but the last two polynomial
coefficients. The inverse affine map identifies this coefficient plane
with a two-dimensional affine slice of the weight simplex. Its intersection
with the closed weight simplex is a compact convex polygon with nonempty
relative interior, because the initial weights are strictly positive.
Every point of this polygon is real-rooted: it still represents the
Hermitian matrix \(D+\eta vv^*\).

Lemma 2 applies to a compact convex polygon just as to a triangle. Its
proof uses compactness and a negative quadratic perturbation: the
perturbed Hessian has a strictly negative direction at every interior
point, and its boundary minima pass to a boundary minimum of the original
function. Hence an affine
perturbation of \(F\) has a minimum on the polygon boundary. Such a boundary
point has a zero weight; if all weights were positive, it would have a
relative neighborhood inside the weight simplex and hence inside the
polygon. The quotient argument of Section 5 therefore splits off at least
one scalar coordinate without decreasing the best normalized block
quotient. Repeating on the remaining block reduces the dimension until
it is at most two.

If the generating vector already has a zero weight, split off that
coordinate first. If \(L\) has repeated eigenvalues, let \(E_j\) be its
distinct spectral projections and choose the direction \(E_jv\) in each
eigenspace where it is nonzero. The orthogonal complement of this direction
inside that eigenspace is invariant under both \(L\) and \(vv^*\); the rank-one
projection vanishes there, so these complementary directions are scalar
background blocks. On the span of the nonzero \(E_jv\), the eigenvalues of
\(L\) are distinct and the rank-one weights are positive. Apply the preceding
argument to this span. Normalizing every retained block preserves
faithfulness and can only reduce the allowed background and contrast
widths; zero-contrast blocks are omitted as before.

This extension does not replace the dimension-three argument for arbitrary
background multiplicities: before that reduction, a two-level background
can have both eigenspaces of dimension greater than one. It explains the
general coefficient-slice mechanism used to settle the remaining
three-dimensional case. It is also a written result, not a Lean theorem.

## 8. Attribution, dependencies, and formal status

The use of log-concave varentropy is an application of an established
theorem, not a new variance inequality. The new candidate contribution of
this chain is the resulting dimension reduction for this specific physical
fluctuation frontier. Mathematical priority has not been exhaustively
searched and is not claimed here.

The complete dependency chain is:

1. The exceptional-block equality, positivity, dilution, and boundary
   scaling in `FRONTIER_EXPLORATION.md`.
2. Lieb's trace concavity for the two-level background restriction.
3. The written dimension-three argument in `FRONTIER_DIMENSION_THREE.md`,
   including its compactness, endpoint variation, and real dimension count.
4. The contour and Genocchi–Hermite divided-difference identities, the
   established log-concave varentropy theorem, and the quadratic-perturbation
   boundary minimum argument above.

The actual matrix dimension inequality, the boundary minimum principle,
the trace-exponential derivatives, and selected algebraic and
canonical-variance ingredients have Lean proofs. The boundary theorem uses
the actual Frechet Hessian of a globally $C^2$ function; the trace-exponential
application satisfies this regularity. Neither the specialized cubic
Hessian/varentropy interface nor (19) is a complete Lean theorem in the
present package. This distinction must be retained in any abstract,
manuscript, release note, or public summary.

Primary references:

- C. de Boor, *Divided Differences*, Surveys in Approximation Theory 1
  (2005), 46–69, Section 9. [Author PDF](https://pages.cs.wisc.edu/~deboor/sat/papers/2/2.pdf),
  [arXiv:math/0502036](https://arxiv.org/abs/math/0502036),
  [DOI](https://doi.org/10.48550/arXiv.math/0502036).
- M. Fradelizi, M. Madiman, L. Wang, *Optimal Concentration of Information
  Content for Log-Concave Densities*, Theorem 2.3 and Definition 2.2.
  [Author PDF](https://perso.math.u-pem.fr/fradelizi.matthieu/pdf/FMW15-hdp-revised.pdf),
  [arXiv:1508.04093](https://arxiv.org/abs/1508.04093).
- E. H. Lieb, *Convex trace functions and the Wigner–Yanase–Dyson
  conjecture*, Advances in Mathematics 11 (1973), 267–288, Theorem 6.
  [DOI](https://doi.org/10.1016/0001-8708(73)90011-X).
- P. R. Halmos, *Two Subspaces*, Transactions of the American Mathematical
  Society 144 (1969), 381–389.
  [Primary PDF](https://www.ams.org/tran/1969-144-00/S0002-9947-1969-0251519-5/S0002-9947-1969-0251519-5.pdf).
