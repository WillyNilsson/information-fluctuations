# Internal proof review: the dimension-two frontier

13 December 2026. Internal mathematical review performed by ChatGPT under
Willy Nilsson's research direction. This record describes a separate
rederivation and adversarial reading; it is not independent human review or
an end-to-end Lean certificate.

## Conclusion and scope

No concrete mathematical gap was found in the passage from dimension three
to dimension two, conditional on the preceding written exceptional-block and
dimension-three reductions and the cited established theorems. Positivity,
block normalization, the background extreme-point reduction and dilution
were also checked.

The exact conclusion is that, for positive background and contrast
allowances, the unrestricted-dimensional normalized-state frontier equals
the supremum of the exceptional-block quotient over blocks of size at most
two. Approaching normalized state pairs can require increasing ambient
dimension. Attainment by normalized qubit pairs, an elementary formula for
the scalar optimizer and mathematical priority are not established.

## Checks on the analytic step

For the cubic \(P(z)=z^3-sz^2+uz-v\), a coefficient direction
\(h(z)=az-b\) gives

\[
D\mathcal F=-\frac{1}{2\pi i}\oint\frac{e^zh(z)}{P(z)}\,dz,
\qquad
D^2\mathcal F=\frac{1}{2\pi i}\oint\frac{e^zh(z)^2}{P(z)^2}\,dz.
\]

The second formula has no additional factor of two. Integration by parts
in the trace-resolvent representation gives these expressions directly.
Six repeated knots give a fifth divided difference. Its fifth-derivative
coefficients are \(10\) and \(20\), yielding

\[
\det\operatorname{Hess}\mathcal F
=A^2\bigl(\operatorname{Var}_{\nu}Z-5\bigr),\qquad A>0.
\]

As an independent normalization check, at the triple-zero root the entries
are \(\mathcal F_{uu}=1/6\), \(\mathcal F_{uv}=-1/24\) and
\(\mathcal F_{vv}=1/120\). Their determinant is \(-1/2880\), consistent
with the identity.

The varentropy theorem applies to the density on the full five-dimensional
simplex. Its logarithm is affine on the simplex, with convex potential
equal to \(+\infty\) outside; this is allowed by the cited definition. The
argument does not apply the dimension-five bound to a one-dimensional
density for the scalar random variable \(Z\). Repeated knots are included
by the confluent formulas and analyticity of the companion-matrix trace.

The boundary-minimum lemma needs only a nonpositive Hessian determinant.
The zero set of the vertical derivative through an interior minimizer is
an implicit graph. Its restricted objective is concave, hence constant at
the global minimum. Compactness and the positive lower bound on the
vertical second derivative bound the graph's derivative and force a
limiting boundary point.

## Checks on replacement and normalization

The coefficient map from the projection-weight triangle is affine and
invertible for three distinct contrast eigenvalues and a nonzero
rank-one coefficient. The Vandermonde argument covers rank-one and
rank-two backgrounds, including the negative coefficient used in the
rank-two representation.

For a quotient \(r=N/G>0\), the boundary minimum gives a point with
\(N-rG\ge0\), and therefore no smaller quotient. This replacement works
for every admissible three-dimensional block; it does not require that
the initial block be a maximizer or irreducible.

For a common invariant decomposition and normalized component states,

\[
N=\sum_jw_jN_j,\qquad G=\sum_jw_jG_j.
\]

Every nonzero contrast block has \(G_j>0\), and a zero block contributes
neither numerator nor denominator. A surviving block of size at most two
therefore has at least the original quotient. Normalizing that block adds
a scalar to its logarithm, preserving logarithmic oscillation. Restricting
the contrast and adjoining zero cannot increase its spectral width.

Repeated contrast eigenvalues are handled by the two-projection
decomposition before using the coefficient triangle. Scalar backgrounds
split into scalar blocks. For dilution at a saturated contrast bound,
first replacing \(L\) by \(\gamma L\), taking the dilution limit and then
sending \(\gamma\uparrow1\) is justified by continuity and the positive
denominator of every nonzero block.

## Source chain

- [Exceptional blocks, positivity and dilution](../FRONTIER_EXPLORATION.md)
- [Dimension-three stationary reduction](../FRONTIER_DIMENSION_THREE.md)
- [Dimension-two closure and scalar formula](../FRONTIER_DIMENSION_TWO.md)
- C. de Boor, [Divided Differences](https://arxiv.org/pdf/math/0502036),
  Section 9, including the contour and Genocchi–Hermite formulas.
- M. Fradelizi, M. Madiman and L. Wang,
  [Optimal Concentration of Information Content For Log-Concave Densities](https://arxiv.org/pdf/1508.04093),
  Definition 2.2 and Theorem 2.3.

The complete reduction remains a written proof. Its selected formalized
ingredients and the remaining interfaces are listed in
[VERIFICATION.md](../VERIFICATION.md) and [claims.json](../claims.json).
