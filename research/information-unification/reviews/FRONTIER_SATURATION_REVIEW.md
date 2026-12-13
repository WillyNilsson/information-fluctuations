# Independent internal review of the frontier saturation argument

13 December 2026. Reviewer: the ChatGPT physical-information research agent.
This is an independent internal AI-agent review, not external human review
or a claim of exhaustive literature priority checking.

I read `FRONTIER_SATURATION.md` and independently rederived its mathematical
chain. I found no substantive gap in the stated written theorem.

The checks were as follows.

- At fixed scalar shift and post-perturbation gap, eliminating the squared
  contrast radius makes both numerator and denominator affine in the
  remaining coordinate. The displayed feasible interval is necessary and
  sufficient, including the radius-zero case.
- The only excluded zero-matrix endpoint has zero shift and unchanged gap.
  The quotient is constant at every nonzero point on that slice, and a
  nonzero feasible endpoint exists when both resource bounds are positive.
- The three endpoint types are exactly commuting blocks, full internal
  width, and semidefinite blocks with an outer eigenvalue equal to the
  allowed positive or negative contrast.
- For a projection, the BMV measure has support in its spectral interval,
  unit mass, and first moment equal to its state expectation. The argument
  uses that first moment for the ordinary numerator; it does not identify
  the measure's second moment with the ordinary quantum second moment.
- The scalar shift remainder has zero endpoint values and nonpositive
  second derivative. Its integrated comparison, the quadratic scaling
  inequality, and the convex secant inequality give the claimed dominance
  by a full-width projection. Negative semidefinite reflection and the
  scalar projection cases are covered separately.
- After saturation the parameter rectangle is compact and contains no zero
  contrast matrix. Strict positivity of the trace-exponential remainder
  therefore justifies an attained exceptional-block maximum. The note
  correctly distinguishes this from attainment by normalized qubit pairs.

The result still relies on the preceding written dimension reduction and
on the established projection case of BMV. `FrontierSaturation.lean`
formalizes the scalar and measure-comparison part, not the complete matrix
frontier theorem. The note states this distinction explicitly.
