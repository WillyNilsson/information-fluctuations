# Independent internal review of the local BMV bound

14 December 2026. Reviewed `../BMV_ATOMIC_LOCAL_BOUND.md` and `../agent-locality/BATH_ASSISTED_LOCAL_FLUCTUATIONS.md` read-only. This is a mathematical cross-review within the same research continuation, not external peer review or formal certification.

No concrete gap was found in the claimed upper bound, matching dimension exponent, matching exponential resource rate, or transfer to the local information frontier.

## Primary BMV formula

Independently opened Stahl's primary paper, https://arxiv.org/pdf/1107.4875 . Lemma 1 diagonalizes the exponent within degenerate eigenspaces of the Laplace-direction matrix. Theorem 2, equation (1.12), gives the point masses used in the root note, with the remaining component absolutely continuous. Grouping degenerate atoms therefore gives the stated compressed-Hamiltonian partition function. Shifting the direction matrix by a scalar to make it positive is legitimate; the resulting measure remains compactly supported. Only an atomic lower bound is needed for the ensuing inequality, although the exact formula is supported by the source.

## Upper chain

The local compression retains the same bath Hamiltonian. Bounding the touching term by its operator norm and comparing **traces** of exponentials gives each atomic mass at least `exp(-2x) m_a/d`. Taking variance around the actual Gibbs mean yields `W>=exp(-2x)v_0`; no operator-monotonicity claim about the exponential is used.

Centering the local observable at its spectral midpoint gives `||[log rho,A]||<=x osc(A)` and hence `T<=x^2 osc(A)^2`. The preceding RMS comparison and `y^2 coth^2 y<=1+y^2` yield `r^2<=1+T/(4V)`, therefore `r^3-r<=T/(4W)` with `r=V/W>=1`. The factors of four and the direction of each inequality are correct. Both variances are positive for a nonconstant observable in the finite faithful Gibbs state.

The shape range `1<=chi<=d/2` follows from the uniform spectral variance upper bound and the two extreme eigenvalues' lower bound. The examples of balanced spectra and rare projections have the advertised shape factors.

## Lower constructions and transfer

The exchange family has the stated interaction norm `sqrt(h^2/4+g^2)`, active-block eigenvalues, observable matrix elements and category probabilities. Its ordinary and canonical off-diagonal terms differ by the expected factor `2/r` at large modular gap. Under the four stated asymptotic assumptions, `m exp(h)->infinity` follows from `E^3=g^2 m exp(h)` and `g^2/E->0`. Thus `p_- ->1`, and the isolated population is asymptotic to `exp(-h)/m`; both upper-active and spectator populations are negligible. This justifies the diagonal variance asymptotic used in the lower proof, including a potentially implicit normalization step.

Balancing `E^3=g^2 m exp(h)` gives `W~3 exp(-h)/m` and `V/W~E/3`. The fixed-resource growing-dimension and fixed-dimension growing-resource parameter choices satisfy every stated assumption. Their exponents match the root bound. The remaining polynomial discrepancy in the large-resource limit is correctly retained as unresolved.

For each fixed finite model, the exponential-perturbation Taylor expansion gives information ratio tending to `2V/W`. Taking this local perturbation limit before varying dimension or resource is valid for a supremum lower bound and needs no uniform Taylor remainder. The upper transfer uses the existing canonical finite-contrast information inequality and the cubic covariance ratio. The resulting two sharp growth exponents follow.

The model's scope matters: bath energies may vary and are unrestricted, the local dimension is bounded where specified, and the original Hamiltonian's touching term carries the stated resource budget. The root note explicitly preserves these assumptions, so the claims do not silently become fixed-Hamiltonian cooling laws or bounded-energy many-body locality statements.
