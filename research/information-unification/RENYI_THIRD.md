# Rényi moments at capacity, supplementary Lean proofs

This local increment targets [paper v2](https://certxiv.org/abs/certxiv:2612.00086v2) on the [original proof repository](https://github.com/WillyNilsson/information-fluctuations/tree/82c81a5ae7fff7dee0ab80725f712930a6995d0c). It adds eight modules to the existing namespace and leaves the published snapshot untouched.

## A shorter route to the quantum maximum

Take a finite ensemble of density matrices in dimension d, with any probability prior. Suppose t > 1 and log(d−1) < C < log d. The threshold is on the ensemble's actual Holevo information, which must be **at least** C. No optimizing prior is required for the upper bound. The matching example has capacity exactly C and uses an optimal prior.

1. Choose 0 < a < b with a+(d−1)b = 1 and entropy C. The intermediate value theorem applies as a moves from 0 to 1/d. See RenyiParameters.lean.
2. The average state's entropy is at least the information. Tangent lines to −x log x, at a on one coordinate and b on all others, show each eigenvalue is at least a. This also deals with potential zero eigenvalues.
3. Put r = 1−t. Interpolate x^r by A+Bx+kx log x, matching values at a and b and the derivative at b. The coefficient k is positive by strict convexity of both functions giving the tangent remainders. For their difference G (interpolant minus power), xG″(x) = k−r(r−1)x^(r−1) is strictly increasing. If G were negative anywhere on [a,∞), the mean value theorem applied between that point and the prescribed zeros, using G′(b)=0, would give three ordered points where G′ has a peak. Applying it once more would contradict the increase of xG″. Thus the interpolant is an upper bound. Sum it and use the entropy constraint to obtain a^(1−t)+(d−1)b^(1−t). See RenyiSpectrum.lean. This avoids a constrained Hessian argument.
4. In the spectral trace formula replace each density eigenvalue raised to 1+t by its upper bound, the eigenvalue itself. Averaging reduces the matrix moment to the power sum just bounded. The existing Fourier construction with weights (a,b,…,b) realizes equality. See RenyiSharp.lean.

This strengthens the hypothesis range of the upper bound in the manuscript. It may also be an immediate corollary of the existing argument. There is no separate novelty claim.

## Boundary construction

RenyiV2.lean extends the existing rare-event proof without changing the prior declarations. For positive k the common channel's capacity is strictly below C as its logarithmic correction is negative. Convergence to C ensures eventual positivity. Hence the same construction applies when C = log(d−1) > 0. Both the classical and commuting quantum conclusions quantify over every requested moment bound.

## Completion of the v2 finite-envelope results

The remaining finite assertions are now formalized as follows. All names in this section are in InformationUnification.Renyi.

| Export | Meaning |
|---|---|
| parameters_unique | The ordered interior pair solving the mass and entropy equations is unique. |
| quantum_endpoint, classical_endpoint, endpoint_attained | At C=log d and t>1 the maximum is d^t in both models, witnessed by a noiseless channel and its diagonal embedding. |
| uniform_gap | For fixed positive C≤log d and 0<t≤1 a classical maximizer exists and its value is strictly below 1+C g_t(d). |
| strict_classical | In the open finite high-order range a classical maximum exists and is strictly below the formula achieved in sharp_quantum_interior. Use parameters_unique to identify the two pairs. |
| square_representative | Every admissible classical experiment with both alphabet sizes at most d has a square representative with the same moment. |
| full_dimension | When information exceeds log(d−1), any allowed quantum output space of dimension at most d has dimension exactly d. |

RenyiCompact.lean encodes a feasible experiment using the continuous entropy difference and a closed family of inequalities against **all** competing priors. The equivalence feasible_iff verifies the relation to the original mutual information. At disappearing outputs the row bound is W(−log q) ≤ C+1 on active cells, from the nonnegative divergence cost and x log x ≥ x−1. For 0<t≤1 each moment summand is bounded by W^t because pW≤q≤q^t. Together these prove continuity even at t=1. The compactness proof gives existence of a positive gap. RenyiDeficit.lean separately proves a quantitative bound. For each active row the deficit is at least C/2. Averaging gives T ≤ (m−1/2)C for m used outputs, and half_envelope transfers this to every optimizing prior with any output budget d ≥ m.

For higher orders the entropy bound forces all outputs to be used. Some output has probability at most 1/d. A deterministic active row reaching it would have divergence at least log d, contradicting balance. Thus a genuinely fractional active cell forces strictness. RenyiPadding.lean handles the alphabet quantifiers. It duplicates input rows with zero prior, pushes competitors back by merging copies, and inserts zero columns. The quantum dimension argument uses the entropy tangent at 1/(d−1).

The Lean statements use a maximum witness and IsMaxOn, rather than a separate extended-real supremum. The upper and lower bounds, parameter uniqueness and alphabet reductions are separate exports. The new code covers the requested remaining v2 finite results. Other prose in the paper, including the independent operator-concavity discussion, has not been translated line by line. This branch adds the new declarations to the library entry point and claims registry. A full fresh repository kernel replay is separate from these targeted builds and axiom checks.


## Replay

From the repository root run `bash research/information-unification/tools/check-lean.sh` on Linux. For just the new dependencies use `lake build InformationUnification.RenyiDeficit InformationUnification.RenyiEndpoint InformationUnification.RenyiPadding InformationUnification.RenyiV2`.
