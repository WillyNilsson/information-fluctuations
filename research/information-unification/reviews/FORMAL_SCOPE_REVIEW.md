# Independent formal-scope review

13 December 2026. Internal review by a separate ChatGPT research agent.
This is a scientific statement review, not external peer review or a new
claim of literature priority.

This review covers the earlier completion release at
`4cb0616db9d500020841ab89451e22ef26654725`. Later formal additions and
changed status boundaries are reviewed in `CERTXIV_EXTENSION_REVIEW.md`.

## Scope and method

Reviewed the new and changed claims relative to repository commit
`9c85e817994522f61e912f7466e802c373ce39f5`, comparing their wording with
the actual Lean definitions and named theorem statements. The final snapshot
contains 17 new or changed claims. Its `claims.json` SHA256 is
`c1300c5c617e9f9bf061d65f54290b5d7e80cf4a2e7d7234dde38b7f24b9b55a`.
Imported compiled modules were queried directly for 59 named declarations
and their axiom dependencies, covering every Lean declaration named by
those 17 claims. Those queries succeeded with strict elaboration and
reported only `propext`, `Classical.choice`, and `Quot.sound`.

The final queries include the newly exported `FrontierSaturation.lean` and
all six public `LocalEndpoint.lean` declarations. This review did not run
the whole release gate or fresh kernel replay. The release gate remains
the authority for complete source-to-evidence verification.

## Outcome and corrections

No unresolved mathematical scope mismatch was found in the reviewed
registry snapshot. Three missing qualifications were reported immediately
and have been corrected in `claims.json`:

1. The local matrix estimate and usable local coefficient require
   `delta * exp(B + delta) < 1`, with nonnegative resource parameters.
2. The paired classical leading asymptotic fixes `C > 0` and
   `0 < t <= 1`. Its lower construction alone works for every `t > 0`;
   that does not extend the uniform upper bound beyond order two.
3. The attained two-variable exceptional-block saturation formula assumes
   `B > 0` and `Delta > 0`. The zero-background formula is separate, and
   zero contrast admits no distinct normalized state pair.

## Checks of the substantive interfaces

| Claim group | Verified scope |
|---|---|
| `CapacityStrict` | The endpoint quantifies over actual stochastic matrices and every global Shannon optimizer, including zero prior weights and unused outputs. It requires positive capacity and `0 < t <= 1`. The quantitative gap first applies to the actual balanced support restriction; positivity of the supporting slope and the strict cost budget are proved. |
| Classical large-dimension asymptotics | The upper bound is uniform over actual global optimizers at exactly the fixed positive capacity. The matching erasure channel has `N` inputs and `N+1` outputs. The separate output-size normalization removes that one-symbol overhead, so the common alphabet-budget interpretation is justified. |
| Quantum large-dimension asymptotics | The upper bound applies to actual normalized PSD ensembles, without a capacity-optimality assumption. The lower construction gives actual normalized Fourier states, exactly prescribed capacity, a globally optimal uniform prior, and the actual Petz moment profile. PSD, rather than faithful, is the correct state scope. |
| Supercritical moments | `fixed_alphabet_unbounded` keeps both alphabets exactly `Option (Fin N)`, requires `0 < C < log N` and `t > 1`, and exceeds every real threshold at exactly capacity `C`. Prior weights and output probabilities are strictly positive. Transition entries need only be nonnegative; no claim of strictly positive transition matrices is made. |
| Fixed-dimension small capacity | The upper and lower endpoints match the excess `M_t - 1`, with fixed dimension at least two and `0 < t <= 1`. The upper endpoint allows arbitrary PSD ensembles, singular average states, and zero priors. The lower endpoint gives actual globally optimal Fourier ensembles at exactly `C = exp(-L)`. Since `L` ranges over all sufficiently large reals, this covers every sufficiently small positive capacity. The endpoint `t = 1` is included; the result is a limit through positive capacities, not a value asserted at capacity zero. |
| `TraceExponential` and `LocalCanonical` | These are actual noncommutative exponential, derivative, trace, operator-norm, and CFC-power statements. The canonical curvature is identified with `W + D^2`; ordinary variance is connected through the separately proved canonical comparison. The local upper direction is uniform in matrix dimension. No BMV representation is assumed in this chain. |
| `LocalEndpoint` | Actual faithful normalized complex qubits at background width zero have `D = log(cosh a)`, `V = a^2`, and a contrast bound `2a`. They prove necessity of coefficient two. Combined with the local upper bound, the exact two-sided local statement now holds for every `B >= 0`, with the separately verified piecewise coefficient `K(0)=2`, `K(B)=B/tanh(B/2)` for `B>0`. The statement is the limiting optimum: every strictly larger coefficient works in some positive neighborhood; it does not assert that the limiting coefficient itself works on a positive neighborhood. |
| `FrontierDimension` | The dimension-three endpoint uses actual complex Hermitian matrices, an actual common-invariant-subspace irreducibility condition, zero sum, and spectrum cardinalities at most `3, 3, 2`. The spectral restrictions remain hypotheses; the theorem does not derive them from optimizer stationarity. Its linear-algebra argument is correctly described as standard dimension machinery. |
| `FrontierBlocks` | Strict remainder positivity, homogeneous scaling, actual block logarithms/exponentials, trace normalization, and quotient selection are proved. Selection uses a finite nonempty family of nonempty blocks and a nonzero total perturbation. Background log intervals shift by one scalar upon normalization, preserving width; perturbation intervals descend unchanged. The theorem does not construct an irreducible decomposition or the dilution limit. |
| `BoundaryMinimum` | The conclusion is a minimum **over the given compact set** attained on its boundary. The hypotheses are global real `C2` regularity, a nonempty compact planar set, positive actual `yy` Hessian entry, and nonpositive symmetrized Hessian determinant on its interior. Convexity or nonempty interior is not silently required. The cubic trace-exponential Hessian identity is not part of this theorem. |
| `FrontierSaturation` scalar core | The probability-measure comparison requires an actual probability measure, almost-everywhere support in `[0,1]`, explicit integrability, and positive denominators for its division form. The affine-ratio and coordinate lemmas do not themselves construct a matrix BMV measure or certify the full frontier theorem. The registry preserves this distinction. |

## Written saturation theorem: boundary audit

No gap was found in `FRONTIER_SATURATION.md` on its stated positive-resource
domain, assuming the preceding written exceptional-qubit reduction and
the cited projection BMV representation.

- The feasible interval in equation (11) follows exactly from
  `(v - r*b)^2 <= r^2*q^2` and the upper bound on `a^2`. Its lower endpoint
  already has `a^2 = (q-b)^2 >= 0`, so no extra feasibility restriction
  is missing.
- The sole zero-matrix puncture is `t=0, q=b, v=0`. On that slice every
  nonzero feasible point has the same quotient `2*b/r`, and the upper
  endpoint is strictly positive when `B, Delta > 0`. No unattained limit
  is substituted for an endpoint maximum.
- Collapsed feasible intervals, `q=0`, scalar blocks, commuting blocks,
  and positive or negative semidefinite endpoint blocks are covered.
  Reflection of a negative block has the correct inequality direction.
- The projection comparison uses the ordinary matrix numerator
  `Delta^2 [p + (1-p)s^2]`; it does not identify this with the BMV measure's
  second moment or confuse ordinary and canonical quantum variance.
- At fixed saturated half-width `a=Delta/2>0`, every block in the final
  compact rectangle is nonzero. Strict denominator positivity and
  continuity therefore justify attainment there, including its corners.
  This is attainment by an exceptional block; normalized states still
  approach the value through dilution.

The registry correctly leaves the full frontier and saturation chain as
written proofs. Optimizer/KKT derivation, the remaining matrix optimization
interfaces, the specialized cubic Hessian/varentropy connection, the BMV
measure construction, and the varying-dimension dilution limit must not be
presented as consequences of the new isolated Lean interfaces alone.
