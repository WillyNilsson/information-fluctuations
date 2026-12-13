# Formalization and certXiv release: channels, cost distributions and the frontier

14 December 2026. Research direction: Willy Nilsson. Mathematical
development, formalization, implementation, writing and internal review:
ChatGPT.

This release extends the public research release
`4cb0616db9d500020841ab89451e22ef26654725`. It closes the actual-channel
sharpness results, the complete classical cost-distribution refinement,
the diagonal quantum embedding, the normalized-state/exceptional-block
variational equivalence and the zero-background state frontier in Lean.
Two manuscripts are prepared for certXiv with a dedicated public repository.
The full two-dimensional optimization argument retains the explicit
formalization boundary below.

## The connected result

Average information alone does not determine how uneven or extreme its
event-by-event behavior can be. The common argument reweights events by
their nonnegative contribution to relative entropy, then identifies the
resource that constrains the resulting law. In classical channels that
resource comes from capacity optimality and alphabet size. In quantum
channels it comes from dimension. For faithful quantum states it comes
from both the background spectrum and the contrast between preparations.

The three manuscripts preserve this chain:

- [Information budgets](publication/Information_Budgets.pdf) develops the
  common argument and the actual family connecting the physical and
  capacity results.
- [Fixed-capacity Rényi envelopes](publication/Fixed_Capacity_Renyi_Envelopes.pdf)
  proves the channel bounds, constructions and matching limits.
- [Physical information resources](publication/Physical_Information_Resources.pdf)
  proves the physical bounds, exact local and large-background regimes,
  finite-copy consequences and the written variational frontier reduction.

## What is newly complete in Lean

| Result | Precise conclusion |
|---|---|
| Actual local channel bound | All faithful normalized rows and all normalized nonnegative priors satisfy a dimension-independent bound for the full joint information variance. |
| Sharp local channel and capacity coefficient | For every positive background width, actual capacity-achieving binary qubits approach `B/tanh(B/2)`; every strictly larger coefficient works uniformly on a positive contrast neighborhood. |
| Large-background channel growth | At every fixed positive allowed contrast, the uniform upper and capacity-achieving lower coefficients have leading growth `B`. Lower witnesses may use less than the allowed contrast. |
| Classical cost-distribution refinement | The complete sharper finite envelope is proved at every global optimizer for `0<t<=1`, including zero priors, unused outputs and the removable center. |
| Quantum supercritical construction | Exact diagonal embedding preserves actual information, trace-power moments and optimizer status; unbounded moments occur in fixed dimension `d` at `0<C<log(d-1)` for `t>1`. |
| Normalized-state/block equivalence | Actual matrix dilution, positivity, normalization, centered variance, closed boundaries and reindexing establish equality of all strict thresholds. |
| Zero-background state frontier | For every positive contrast allowance, exactly the thresholds below `kappa(Delta)` are achievable; every finite positive-information pair stays strictly below the coefficient. |

The local channel upper proof avoids BMV. The matching family uses actual
faithful quantum states and an input distribution proved globally optimal.
At exactly zero background width, all channel rows coincide and both
information and variance vanish. That degenerate channel class is different
from the zero-background state-pair problem.

The frontier equivalence permits increasing dimension and imposes the
background bound on the first state only. It is an equality of suprema,
without a claim that one finite normalized pair attains the optimum.
The remaining two-eigenvalue background reduction still uses Lieb concavity
in the written proof.

## The written frontier is now a two-variable maximum

For positive background and contrast allowances, the all-dimension
variance/relative-entropy frontier equals an attained maximum over two
bounded real parameters of an exceptional qubit block. The new
[saturation proof](FRONTIER_SATURATION.md) shows that the block can always
use the full allowed internal contrast. The remaining two variables
specify the interval position and its orientation relative to the
background.

Attainment is for the exceptional block. Normalized state pairs approach
its value through dilution into a shared background. The zero-background
case has a separate scalar formula; zero contrast admits no distinct
normalized pair. The two-variable maximizer has not been reduced to a
closed elementary expression.

## Verification and the remaining formal boundary

The [verification ledger](VERIFICATION.md), [claim registry](claims.json),
[local receipt](evidence/lean-local-receipt.json) and
[hosted receipt](evidence/hosted-ci-receipt.json) identify the exact proof
inputs, compiled declarations, accepted standard axioms, fresh-kernel
replay and checked GitHub commit. The registry contains 46 claim groups:
41 formal groups and five written-proof groups. These groups, and the
supporting theorem count, are not counts of independent discoveries.

The independent [hosted verification run](https://github.com/WillyNilsson/information-fluctuations/actions/runs/49175295929)
passed for source commit `c12e44d469301191c494d3b801f0a79e4e64e7d0`.
It checks **807 public theorem declarations in 54 modules**, including
**141 additions in ten new modules**, against **89 hashed proof inputs**.
The strict build, recursive axiom audit, claim validation, fresh-kernel
replay and final input-hash recheck all passed. Every archived input hash
matches the local frozen source. The complete local repeat also passed,
using a two-thread limit after a concurrent build exceeded the local memory
budget. Its compiled statement catalogue matches the hosted catalogue exactly.
Both receipts now describe this release. All three hosted numerical outputs
match the tracked results byte for byte, with no tolerated differences needed.

The [extension review](reviews/CERTXIV_EXTENSION_REVIEW.md) records the
cross-agent examination of the actual channel, classical refinement,
quantum embedding and dilution statements. This is internal AI review.
The historical reviews remain available for the earlier frontier argument
and the mathematical document-conversion check.

The remaining full-frontier interfaces include optimizer stationarity
and spectral restrictions, simultaneous irreducible decomposition,
Lieb concavity, the specialized cubic trace-exponential/divided-difference
calculation and the log-concave varentropy theorem. The final saturation
step also needs the actual BMV representing measure. The sharp finite-
contrast canonical bound remains a written proof. Actual channel
sharpness, the full state/block equivalence and the diagonal quantum
embedding no longer depend on a written-only bridge.

These distinctions are retained in the abstracts and verification tables.
The dedicated repository includes matching complete TeX sources, PDFs,
BibTeX references and a root certXiv replay configuration. Preparing these
files does not publish an article or establish a venue's verification tier;
publication receipts and replay outcomes are recorded separately.
GitHub publication and internal AI review do not establish priority,
independent human peer review or scientific acceptance.
