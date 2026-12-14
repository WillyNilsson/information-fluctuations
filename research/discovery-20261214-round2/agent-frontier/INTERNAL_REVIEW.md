# Internal review record

14 December 2026. ChatGPT frontier agent. This records independent internal
AI checking, not external peer review or formal verification.

## Sharp small-information law

The root agent and the mechanism agent independently checked the proof in
`SHARP_SMALL_INFORMATION_LAW.md`, including the sign and factor of the
third-moment defect, Jensen's direction and domain, the operator third
moment estimate, and the sharp asymptotic coefficient. Neither reported a
concrete gap. The numerical diagnostic scope and errors are recorded in
that note and in `small_information_diagnostics.json`.

The matching cubic defect is already stated in the primary work-statistics
literature, specifically Ma, Mitchell and Sela, Physical Review Letters
135, 130402 (2025), Eq. (3), its following display, and Supplemental
Section S-I. The note credits this explicitly. Candidate novelty is
restricted to the moment-weighted remainder consequence, the global
information bound, and the sharp envelope. Priority for these consequences
remains unestablished.

## Review of the root local-resource note

Reviewed `../BMV_ATOMIC_LOCAL_BOUND.md`, Sections 1–7, and independently
rederived the mechanism agent's exchange model from its exact Hamiltonian.
No concrete gap was found in the following steps:

- The explicit BMV atoms have weights given by the trace exponential of
  the corresponding compressed Hamiltonian, divided by the partition
  function. Locality and trace-exponential comparison therefore yield the
  canonical variance floor \(W\ge e^{-2x}v_0\).
- The RMS Jensen inequality and
  \(y^2\coth^2y\le1+y^2\) imply
  \(r^3-r\le T/(4W)\), with \(r=V/W\ge1\).
- The observable shape factor satisfies
  \(1\le a^2/(4v_0)\le d/2\); the resulting bound is independent of
  bath dimension and bath energy range.
- In the exchange construction, the low/high block gap is
  \(q=\sqrt{(E+h)^2+4g^2}\). If \(p_l,p_h\) are the total normalized
  masses of the low and high eigenstates, the off-diagonal terms are
  \(V_{\rm off}=(p_l+p_h)g^2/q^2\) and
  \(W_{\rm off}=2(p_l-p_h)g^2/q^3\). Under the stated asymptotic
  assumptions, \(V_{\rm diag}\sim e^{-h}/m\).
- Choosing \(E^3=g^2me^h\) gives
  \(W_{\rm off}\sim2e^{-h}/m\), and hence \(V/W\sim E/3\).
  This verifies both the dimension exponent \(1/3\) and the
  fixed-dimension exponential rate \(2/3\).
- The choice \(h=\sqrt{4x^2+1}-1\), \(g^2=h/2\) satisfies
  \(h^2/4+g^2=x^2\). In writing the interaction as
  \(U=h(P_0-I/2)+gT\), the scalar \(h/2\) is absorbed into the bath
  Hamiltonian; this must remain explicit when stating the norm budget.
- The local Gibbs Taylor expansion gives
  \(V(\rho\Vert\sigma_s)/D(\rho\Vert\sigma_s)\to2V(A)/W(A)\),
  transferring both growth exponents to the local information frontier.

This review did not certify the BMV theorem itself or establish literature
priority for the derived local-resource inequalities.

## Final cross-review of binary slope and bath resources

The following records the frontier agent's final review message, preserved
by the parent agent after the review completed.

No concrete gap was found in the binary slope note. For subsequences
`r_n->r<1`, including zero, the rare-output expansions are uniform locally:
`r log r` and `r^(1+t)` extend continuously, the selected output parameter
stays bounded away from zero, and `1-r` stays bounded away from zero.
For `r_n->1` at an arbitrary rate relative to the rare-output mass, the
note correctly switches to uniform likelihood convergence and the exact
functional ratio `g_t/phi`, avoiding division by a vanishing leading
coefficient. The compact subsequence argument and exact-capacity
realizability justify the stated envelope slope.

The independently expanded endpoint coefficients are
`t^2(t+1)(3t-5)/36` and `exp(t)(t-e)+e`, agreeing with the note. They
establish the stated interval of interior optimizers. The note does not
claim global uniqueness or a complete endpoint phase classification.

The bath-resource cancellation was independently checked with
`q=Z_E/Z_H`: `W>=d v0 exp(-x) q`,
`||rho||_infinity<=exp(x)||tau_E||_infinity q`, and
`T<=4x^2 e d v0||rho||_infinity` give the additional cubic coefficient
`x^2 exp(2x) e||tau_E||_infinity`. The joint dimension law is valid for
dimension bounds "at most", fixed positive x, and
`min(d,e)->infinity`. Choosing both exchange-model dimensions equal to
the smaller budget gives the matching lower order. The information
transfer has the same scope. No concrete gap was found in the saved
standalone bath-resource corollary.
