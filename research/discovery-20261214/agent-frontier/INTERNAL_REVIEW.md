# Internal review and diagnostic record

14 December 2026. These checks were performed by ChatGPT agents. They are
not external human peer review or Lean certification.

## Frontier decomposition and asymptotic result

The parent agent independently audited Sections 2–6 of
`FRONTIER_DECOMPOSITION.md` and reported no concrete proof gap. Its audit
specifically rederived the decomposition with nonnegative weights, checked the localization
steps

\[
S/\mathcal D=O(\eta)\ \Longrightarrow\
\delta=O(b\eta),\quad
d^2=O(\eta\zeta/b)\ \Longrightarrow\ d=O(\eta),
\]

the bounds \(\delta,\zeta=\Theta(b\eta)\), uniform use of the
arithmetic-geometric mean inequality on the resulting compact rescaled
interval, and the normalized-qubit construction.

The source-equivalence corollary was stated in its stronger quadratic
form, \(V<[B\coth(B/2)+\Delta]D-D^2\), after this review.

`check_frontier_decomposition.py` was run with 90 decimal digits and seed
2026121401. Its diagnostics checked 348 scalar instances, including
commuting boundary points, and 87 independent direct 2-by-2 matrix
instances. Maximum relative discrepancies were approximately
\(1.86\times10^{-70}\) for the scalar identities and
\(3.82\times10^{-74}\) for the direct matrix comparison. It also checked
20 explicit asymptotic witnesses, both as exceptional blocks and as
faithful normalized qubit pairs. All diagnostic assertions passed.

These computations validate the implemented examples and algebraic
identities. The global asymptotic optimization is supported by the written
proof, not by a global numerical certificate.

## Cross-review of the dimension and sample result

This frontier agent independently read the parent's
`../DIMENSION_AND_SAMPLE_COST.md`. No concrete proof gap was found.
Specifically checked:

- The derivative \(R'(0)=2\) proves \(F>K_0(B)\) with admissible small
  unsaturated contrasts.
- The lower Hessian estimate uses eigenvalue bounds on a Hermitian
  exponent and does not presume operator monotonicity of the exponential.
- The fixed-dimension gap proof handles both small and non-small contrast
  regimes uniformly in dimension.
- In the closed-boundary dilution, the chosen scaling leaves enough slack
  for either sign of the background logarithm shift.
- The bulk eigenvalue \(1/d\) stays between the exceptional eigenvalues,
  preserving the background spectral ratio.
- The second-order dilution coefficient is consistent with direct Taylor
  expansion.
- The quantum Pinsker constant and square-root Chernoff sufficiency give
  matching orders of sample count with natural logarithms.

## Cross-review of the supercritical capacity result

This frontier agent independently read the recovery agent's
`../agent-recovery/SUPERCRITICAL_PHASE_DIAGRAM.md`. The scalar extremizer
and fixed-dimension separation arguments passed internal review. Checked
the Lagrange multiplier signs, the positive tangent Hessian at two small
coordinates, classical compactness and strictness, the deleted-input
Donald identity, the moment comparison, and the classical equality-endpoint
unboundedness construction.

One endpoint wording issue was reported: the statement that each active
pure vector has squared overlap \(\epsilon\) with a one-dimensional small
eigenspace needs \(C<\log d\). At \(C=\log d\), the average is uniform
and that characterization does not apply. This does not affect the stated
envelope formula or separation theorem. The parent was asked to route the
correction to the author; this agent did not edit the other agent's file.
