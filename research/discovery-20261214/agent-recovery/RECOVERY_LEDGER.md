# Recovery and scientific boundary ledger

14 December 2026. Recovered from source `82c81a5ae7fff7dee0ab80725f712930a6995d0c` in an isolated checkout. No previous manuscript, proof file or other branch was modified in this work.

## 1. What was already established

The source contains two substantial manuscripts, an information-budget companion note and a separate frontier exploration chain. The main scientific content is:

| Area | Exact recovered content |
|---|---|
| Physical variance | Faithful quantum states satisfy `V <= min{[kappa(Delta)D-D^2]/c(B), kappa(B+Delta)D-D^2}`, with `B=osc(log rho)`, `Delta=osc(log rho-log sigma)`, `kappa(x)=x^2/(x-1+exp(-x))` and `c(B)=2 tanh(B/2)/B`. |
| Necessity of background | A faithful qubit family has fixed contrast, `D` tending to zero, ordinary variance tending to a positive constant, canonical variance tending to zero, and divergent positive Petz moments. |
| Sharp regimes | The local optimal coefficient is `B coth(B/2)`, with value two at `B=0`. At fixed positive contrast the all-dimension frontier divided by `B` tends to one as `B` tends to infinity. Actual capacity-achieving channel versions are also established. |
| Observations | The same qubits have a finite-copy testing comparison with error at most `n exp(-B)` relative to a pure-state formula, yielding a nontrivial testing limit at `n/B^2` fixed. |
| Classical capacity | At capacity `C`, the likelihood moments for `0<t<=1` obey the strict finite alphabet envelope. Its large-alphabet scale is `C d^t/log d`, with matching examples. |
| Quantum capacity | The corresponding scale is `C^(1-t)d^t/(log d)^(1-t)`. Pure Fourier ensembles have exact capacity `H(q)` and profile `sum q^(1-t)`. Order two has exact maximum `d` at every positive feasible capacity. |
| Vanishing capacity | At fixed dimension, the sharp quantum excess is `(d-1)^t[C/log(1/C)]^(1-t)` for `0<t<=1`. Faithful noisy Fourier examples link this boundary to the physical spectral resource. |
| Supercritical moments | The source constructs unbounded moments for `t>1` at fixed `d,C` when `0<C<log(d-1)`. It did not classify the equality endpoint or finite side. The continuation note now does. |
| Frontier | The all-dimension normalized-state ratio equals an unnormalized exceptional-block quotient. Two-level backgrounds suffice by Lieb concavity. A stationary algebra/dimension argument reduces to dimension three; a cubic trace-exponential Hessian and log-concave varentropy reduce to dimension two; a projection BMV comparison saturates internal contrast. This yields an exact maximum over two bounded scalar variables. |

The information-budget note identifies a common proof mechanism: the relative-entropy cost `phi(r)=r log r-r+1` defines a probability law `nu=q phi(r)/D`. Physical resources bound likelihood support; classical capacity stationarity bounds `E_nu R`; quantum dimension bounds `E_P R`. The different probability law carrying the resource is mathematically essential.

## 2. What the 807-declaration evidence actually verifies

The archived catalogue contains exactly **807 public theorem declarations in 54 modules**. This includes supporting lemmas, so it is not a count of scientific discoveries. The source pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The hosted receipt identifies checked commit `c12e44d469301191c494d3b801f0a79e4e64e7d0` and successful workflow run `49175295929`. The later `82c81a5` snapshot packages the evidence and manuscripts. During this continuation all **89 proof-input hashes** and all **seven local evidence hashes** were independently recomputed against the archived receipt; every hash matched. The actual catalogue uses only `Classical.choice`, `Quot.sound` and `propext`.

This turn did not recompile Lean or replay the kernel. The source receipt records a strict build, recursive dependency audit and fresh imported-environment kernel replay. The successful hash check establishes that we recovered the exact recorded bytes; it does not turn the new analytic deductions in this continuation into Lean theorems.

The complete finite-contrast BMV inequality and full frontier dimension/saturation chain remain written proofs. Formalization covers the direct spectral-resource branch, the actual matrix and ensemble constructions, the local/large-background sharp coefficients, capacity and testing results, exact normalized-state/block equivalence and several actual-matrix dimension and Hessian ingredients. In particular, proving the isolated dimension bound or planar boundary-minimum lemma is not the same as formalizing the complete reduction.

Machine-readable independent recovery details are in `recovery-status.json`.

## 3. Failed shortcuts and distinctions to preserve

**Contrast alone cannot bound the ordinary variance-to-information ratio.** The source qubits already disprove this, even in dimension two. The canonical variance obeys a different inequality.

**Two eigenvalues of the background do not imply simultaneous qubit blocks.** A dense rank-one projection and a diagonal perturbation with distinct entries generate an irreducible pair in every dimension. The frontier reduction is an optimization theorem, not a decomposition of every pair. A shortcut using Jordan's two-projection lemma before reducing the perturbation spectrum is invalid.

**Normalized qubits are not the exceptional-block problem.** A block can have a nonzero scalar logarithm shift and need not be a normalized pair. The source's exact dilution construction is essential. The new immediate corollary `V/D + D <= F(B,Delta)` shows that every finite normalized positive-information pair is strictly below the frontier. Approaching the frontier necessarily sends `D` to zero.

**The local coefficient is not the finite-contrast optimum.** The existing numerical example `B=4, Delta=2` has a normalized-qubit ratio around 5.26, above the local value around 4.15. Those numerical values are illustrations; the exact local theorem itself concerns the small-contrast limit.

**An alphabet bound is not a pointwise likelihood cap.** The already formalized binary channel has a likelihood ratio `5/2` despite both alphabet sizes being two. The correct classical resource is a cost-weighted average.

**Classical and quantum budgets are under different measures.** Replacing the quantum `E_P R<=d` by the classical `E_nu R<=d` is an unsupported strengthening and would erase the demonstrated separation.

**Higher Petz moments are modular moments.** The Nussbaum–Szkola law has the same first and second information moments as the operator `log rho-log sigma`; higher moments are generally not moments of a projective measurement of that operator.

**Purity and bounded spectral width are different limits.** Fixed positive noise and bounded output spectral width force moments back to one as capacity vanishes. Pure ensembles reach a singular spectral boundary and can retain the exact order-two maximum `d` at every positive capacity.

**Information profiles are not coding exponents or circuit costs.** The manuscripts deliberately distinguish Petz moments from optimized Renyi capacity and fixed-error coding variance. The new mechanism note supplies an explicit computational counterexample rather than assuming a complexity law.

## 4. Useful public sibling connections

The public `thermal-information-fluctuations` project proves a canonical actual-mutual-information bound under an interaction-width constraint, and an ordinary-variance result under exact energy conservation. Its separable two-qubit obstruction allows every fixed-order absolute nested commutator norm and every fixed-window imaginary-time perturbation norm to vanish while `V_ord/I` diverges and `V_can/I` tends to two. Both absolute variances vanish. This supports the distinction between absolute commutator control, normalized frequency control and bounded local background energy. It does not duplicate or refute the new Falk–Bruch-based square-root bound.

The public `quantum-cut-fluctuations` source at `bb18a463b29b2e9b8408572396c0cd09fcc661f4` studies universally valid affine entropy inequalities. Near equality, their pulled-back centered information observables have variance of order `F log(1/F)`, with a sharp sign-sensitive leading coefficient. Several independent inequalities compress covariance directions, and a two-helper network has exact leading constant `1/4`. These are different state-domain and observable assumptions. They do not contradict the present general-pair relative-entropy counterexample. No permanent seven-site unrestricted capacity gap follows from these fluctuation results.

Only public sibling mathematical statements are used in this ledger.

## 5. What the new venue reviews revealed

The physical and capacity certXiv reviews were read from the publication records added after the source snapshot. They are AI reviews and not independent human peer review.

The physical review found no concrete gap in the core frontier derivation, but pointed out that its own block identity immediately proves strict nonattainment for every finite positive-information state pair. It also notes support qualifications for classical exponential normalization, the `C=0` endpoint before dividing channel inequalities by capacity, and the distinction between dispersions at different capacity-achieving priors.

The capacity review suggested closing the supercritical finiteness threshold and proving a positive fixed-parameter classical gap by compactness. This continuation followed the threshold suggestion further and derived the complete exact quantum supercritical envelope and a new fixed-dimension asymptotic separation. Attribution to that initiating review is preserved in `SUPERCRITICAL_PHASE_DIAGRAM.md`.

For `d>=3`, an exact-capacity classical construction on the finite side additionally has moment asymptotic to `[log(d-1)]^t delta^(1-t)/[log(1/delta)]^t`, where `delta=C-log(d-1)` tends to zero from above. Thus both classical and quantum envelopes diverge from that side. The classical lower construction does not match the available upper bound `d(1-exp(-delta))^(1-t)`; the logarithmic correction remains unresolved. Direct channel and equal-row-divergence diagnostics are recorded for `d=3,5,8` at `delta=10^-3,10^-6`.

Both reviews had incomplete visibility into the archived proof manifests and later declarations. Our source hash recovery resolves the factual identity of the 89 recorded proof inputs with the specified source snapshot; it does not substitute for the venue or an external reviewer reading every theorem statement.

## 6. Independent internal review of the new mechanism note

The new `agent-mechanism/MECHANISM_CONNECTIONS.md` was independently checked for the modular-frequency formulas, Jensen inequalities, double-commutator sign and constants, local Gibbs norm estimate, reduced-state eigenvalue floor and fixed-support linear corollary. No concrete mathematical gap was found in those steps under positive inverse temperature. The explicit `beta>0` assumption should be retained; `beta=0` is a trivial identical-state case.

The reduced-state floor uses scalar Jensen in product vectors and monotonicity of the **trace** exponential. It does not assume operator monotonicity of the exponential. The local variance lower bound follows from the reduced eigenvalue floor and the two extreme eigenvalues of the local information operator. The sibling thermal obstruction does not meet the bounded-local-background hypothesis because its local fields grow.

The finite-gate counting example was also checked: it gives an existential computational distinction for simultaneously permutation-conjugate commuting state pairs. Its claim depends on including classical postprocessing in the gate budget and does not provide efficiently preparable explicit hard states. These limitations are stated in the note.

## 7. Immediate remaining research questions

The most useful targets after this continuation are now narrower:

- Determine the exact finite classical envelope on the supercritical finite side, and the sharp classical critical asymptotic. The new quantum answer is exact; its comparison lower bound does not determine the classical optimum.
- Determine the sharp small-information tradeoff with fixed contrast and double-commutator resource. The new square-root law is sharp when the contrast shrinks, while its full fixed-positive-contrast optimal coefficient is not settled.
- Determine which frontier extremizers remain accessible under locality, fixed finite support and bounded local energy, and which scalar optimizer transitions have physical meaning.

Further theorem counting or rechecking unchanged proof inputs is not needed to formulate those questions. Important new analytic claims should receive independent scrutiny before publication claims are strengthened.
