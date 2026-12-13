# Prior-art update: Schmitt's tracial joint spectral measure paper

13 December 2026. A bounded comparison for the present research package.

**Assessment.** Schmitt's paper is directly relevant prior work on classical
representations of quantum relative entropy and on comparisons involving
quantum information variance. It should be cited in the discussion of
classicalization. Its variance proposition has a different quantity and
inequality direction from the upper bounds in `MAIN_RESULT.md`. I did not
find the present two-resource frontier, its dimension-two reduction, or the
fixed-contrast counterexample in the examined version. This comparison with
one paper does not establish novelty or priority.

**Source examined:** Lukas Schmitt, *Relative entropy representations via
tracial joint spectral measures*, [arXiv:2609.12547v1](https://arxiv.org/abs/2609.12547v1),
11 September 2026, 18 pages. The [primary PDF](https://arxiv.org/pdf/2609.12547v1)
was read directly, including Section 6.2 and the relevant representation and
support statements.

## Exact theorem comparisons

| Schmitt v1 | Comparison with this package |
|---|---|
| Theorem 3.3 and Corollary 3.5 construct classical probability measures $P,Q$ from the tracial joint measure, with $D(P\Vert Q)=D(\rho\Vert\sigma)$. [Pages 5–6](https://arxiv.org/pdf/2609.12547v1#page=5) | This is substantive conceptual overlap with scalar-to-quantum information arguments. We must not present the general classicalization strategy as new. Our two branches use BMV and Nussbaum–Szkoła laws, respectively. |
| Proposition 6.5 proves $V_{\mathrm{TJ}}(\rho\Vert\sigma)\le V(\rho\Vert\sigma)$, where $V_{\mathrm{TJ}}=\operatorname{Var}_{P}\log(dP/dQ)$. [Page 12, equations (71)–(73)](https://arxiv.org/pdf/2609.12547v1#page=12) | The right side is our ordinary quantum variance. This comparison supplies a lower comparison for it, rather than an upper bound by relative entropy. It does not identify $V_{\mathrm{TJ}}$ with our canonical variance $W$. |
| Remark 2.3 transfers $m\sigma\le\rho\le M\sigma$ to $m\le dP/dQ\le M$. Proposition 6.7 bounds relative-entropy loss under a positive trace-preserving map between $\Delta\chi^2/(2M)$ and $\Delta\chi^2/(2m)$. [Pages 4 and 12–13](https://arxiv.org/pdf/2609.12547v1#page=12) | These are multiplicative Loewner resources and a contraction statement. Its $\chi^2=\operatorname{Tr}[(\rho-\sigma)D\log(\sigma)[\rho-\sigma]]$ is a metric expression at $\sigma$, distinct from the variance of the logarithm difference used here. |
| Proposition 6.2 reproduces the binary testing region with the classical pair; Theorem 6.4 characterizes commutation through polygonality or finitely many affine testing-curve pieces. [Pages 10–11](https://arxiv.org/pdf/2609.12547v1#page=10) | This concerns testing geometry. It does not give the constrained optimization or exceptional-block reduction defining our fluctuation frontier. |

## Why the variance result does not subsume the main bound

Our parameters are

\[
B=\operatorname{osc}(\log\rho),\qquad
\Delta=\operatorname{osc}(\log\rho-\log\sigma),\qquad
d=D(\rho\Vert\sigma).
\]

Theorem 1 of `MAIN_RESULT.md` bounds the ordinary variance from above by

\[
V\le\min\left\{
\frac{\kappa(\Delta)d-d^2}{c(B)},\quad
\kappa(B+\Delta)d-d^2\right\}.
\]

Combining an upper bound on $V_{\mathrm{TJ}}$ with
$V_{\mathrm{TJ}}\le V$ cannot prove this upper bound on $V$: the
comparison runs in the wrong direction for that deduction. The canonical
quantity $W$, the tracial-joint quantity $V_{\mathrm{TJ}}$, and the
ordinary variance $V$ should therefore remain explicitly distinguished.

The resource conditions also differ. A multiplicative Loewner sandwich
implies corresponding bounds on the logarithm difference by operator
monotonicity of the logarithm. The converse implication with the same
constants does not hold for noncommuting matrices. In particular, the
fixed logarithmic contrast in our explicit qubit family does not give a
fixed multiplicative Loewner sandwich. Schmitt's support statement
therefore does not invalidate the family's unbounded $V/d$, or remove the
need to track the background resource in our bounds.

## Frontier and publication positioning

The frontier here maximizes $V/d$ over all finite dimensions at prescribed
$(B,\Delta)$. The written chain in `FRONTIER_EXPLORATION.md`,
`FRONTIER_DIMENSION_THREE.md`, and `FRONTIER_DIMENSION_TWO.md` identifies it
with an exceptional-block supremum, reduces that block to dimension at most
two, and gives a three-parameter scalar optimization. The subsequent
`FRONTIER_SATURATION.md` reduces this further to an attained two-variable
maximum using a projection BMV measure and a scalar remainder inequality.
No corresponding
resource-constrained extremal or dimension-reduction statement was located
in Schmitt v1.

The appropriate positioning is therefore: **established representation and
variance-comparison literature; a candidate contribution in the particular
two-resource bounds, explicit obstruction, and exact frontier reduction.**
Schmitt should be included alongside the prior BMV and Nussbaum–Szkoła
machinery. Neither this review nor the available Lean certificates settle
mathematical priority. The complete frontier reduction also remains a
written proof, separate from the formalized statements in this package.

## Established tools in the new formal interfaces

The matrix centralizer dimension inequality formalized in
`FrontierDimension.lean` belongs to the established additive
Deligne–Simpson/Scott-type dimension machinery. The new implementation
derives it from the trace pairing and rank–nullity, then connects it to
actual Hermitian eigenvalue multiplicities. This is a formalization and an
application within the frontier proof, not a claim that the dimension
inequality was discovered here. A primary contextual reference is W.
Crawley-Boevey, *On matrices in prescribed conjugacy classes with no common
invariant subspace and sum zero*, Duke Mathematical Journal **118** (2003),
[author preprint](https://arxiv.org/abs/math/0103101).

O. Heinävaara, *Tracial joint spectral measures*,
[author preprint](https://arxiv.org/abs/2310.03227), supplies a newer
structural route to Stahl's BMV theorem and stronger trace-derivative
positivity results. This is relevant established representation theory,
not an additional theorem of this package. The noncommutative Duhamel
derivatives in `TraceExponential.lean` are likewise standard analytic
identities whose actual-matrix formalization supports the new applications.

## The familiar local factor

J. Lambert and E. S. Sørensen, *From Classical to Quantum Information
Geometry: A Guide for Physicists*, New Journal of Physics **25**, 081201
(2023), [primary PDF](https://arxiv.org/pdf/2302.13515v3), Appendix B.1
(B2)/(B4), give the transverse-qubit ordinary and canonical variances.
With $B=2\beta|\Delta_{\rm paper}|$, their ratio implies the local
factor $B/\tanh(B/2)$ by a Gibbs-tilt expansion. This implication is our
translation of their formulas. The factor and qubit mechanism are
established ingredients; the present local result supplies an explicit
dimension-uniform formulation and Lean verification. This comparison does
not establish priority for the separate finite-resource frontier.
