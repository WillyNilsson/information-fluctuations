# The maximally mixed endpoint and the complete local coefficient

13 December 2026. Research direction: Willy Nilsson. Mathematical work and
implementation: ChatGPT research agents.

The exact local theorem now includes every nonnegative background width,
with coefficient

$$
K_*(B)=
\begin{cases}
2,& B=0,\\[2mm]
B/\tanh(B/2),&B>0.
\end{cases}
$$

`LocalEndpoint.exact_local_coefficient_nonnegative` is the complete
all-finite-dimension statement. For every $B\ge0$, every coefficient
strictly larger than $K_*(B)$ is valid on some positive contrast
neighborhood. Every coefficient valid on any positive contrast
neighborhood is at least $K_*(B)$. These statements concern actual faithful,
normalized complex density matrices and the actual trace-log relative
entropy and information variance.

The upper argument is the BMV-free proof in `LOCAL_CANONICAL_BOUND.md` and
`LocalCanonical.lean`. The positive-$B$ lower witnesses were already
verified in `PhysicalSharpness.lean`. The additional endpoint proof is
particularly direct.

## An actual two-level witness

Take

$$
\rho=\frac12 I,
\qquad
\sigma_a=\frac{e^{aZ}}{2\cosh a},
\qquad a>0,
$$

where $Z=\operatorname{diag}(1,-1)$. Both matrices are positive definite
and have trace one. Their actual matrix logarithms satisfy

$$
\log\rho=-\log2\,I,\qquad
\log\sigma_a=-\log(2\cosh a)\,I+aZ.
$$

Consequently

$$
L_a=\log\rho-\log\sigma_a=\log(\cosh a)\,I-aZ,
\qquad
D_a=\log(\cosh a),\qquad V_a=a^2.
$$

The first state's background width is zero, and the contrast width is
$2a$. The formal construction uses the existing real Pauli-state family
and its verified embedding into complex matrices; the CFC logarithm,
positivity, normalization and moment identifications are all proved.

For $a>0$, $\cosh a>1$, so $D_a>0$. Mathlib's verified scalar series
inequality gives

$$
\cosh a\le e^{a^2/2},\qquad
D_a\le a^2/2,
\qquad
2D_a\le V_a.
$$

For any positive contrast bound $\delta$, choose $a=\delta/2$. If a
uniform coefficient $K$ were valid at background width zero and contrast
bound $\delta$, this actual pair would give

$$
2D_a\le V_a\le K D_a.
$$

Since $D_a>0$, necessarily $K\ge2$. The prior local upper proof supplies
every coefficient $2+\varepsilon$ on a sufficiently small positive
neighborhood. This closes the endpoint without an additional limiting
quotient calculation.

## Exact formal interfaces

The new module `LocalEndpoint.lean` exports:

- `actual_zero_background_witness`: actual admissible complex states with
  $D=\log\cosh a$, $V=a^2$, $D>0$, and $2D\le V$.
- `zero_background_coefficient_necessary`: any uniform local coefficient
  at $B=0$ is at least two.
- `exact_zero_background_coefficient`: the two-sided endpoint statement.
- `exact_local_coefficient_nonnegative`: the combined theorem for all
  $B\ge0$.
- `polarization_eq_tanh`: the exact identity between the exponential
  polarization used by the witness code and $\tanh(B/2)$.
- `local_coefficient_closed_form`: the piecewise expression for $K_*(B)$
  above, including the endpoint value two.

The scalar series input is Mathlib's `Real.cosh_le_exp_half_sq` in
[`Trigonometric/Series.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean).
This endpoint argument makes no claim to a new scalar hyperbolic-function
inequality. It completes the actual-state formal sharpness theorem for the
research package.

The sharp finite-contrast canonical inequality retains its written-proof
status. The channel sharpness theorem is formalized separately in
`LocalChannelQubit`, with the nontrivial channel statement restricted to
$B>0$. This module proves the actual-state endpoint and the complete local
state coefficient.
