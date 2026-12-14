# The supercritical capacity frontier: an exact quantum solution and a rank threshold

14 December 2026. Research directed by Willy Nilsson; derivation and checks by ChatGPT.

This is a research note, not a new paper or a claim of independent verification. Its arguments are written proofs. No new Lean certification is claimed. The source program is pinned at `82c81a5ae7fff7dee0ab80725f712930a6995d0c`.

The initial observation that the finiteness question has a threshold, including its equality endpoint, was suggested by the public certXiv capacity review `rev-7b82d9c464d2` of 13 December 2026. The exact quantum maximizer, equality analysis, critical asymptotic and fixed-dimension separation below were developed during this continuation. They use standard finite-dimensional optimization and the source program's already established Fourier-channel realization. Scalar entropy extremization has substantial prior literature; the novelty of this application has not been established.

## 1. Definitions and complete statement

All logarithms are natural. Retain the source manuscript's definitions. For a finite classical channel with at most `d` input and `d` output letters, let

\[
 M_t(p,W)=\sum_{x,y}p_x W_{xy}^{1+t}q_y^{-t},\qquad q=pW,
\]

at a capacity-achieving prior `p`, and let `A_t(d,C)` be the supremum at exactly Shannon capacity `C`. Unused columns contribute zero.

For a finite quantum ensemble with output dimension at most `d`, let

\[
 M_t^q=\sum_xp_x\operatorname{Tr}\rho_x^{1+t}\sigma^{-t},
 \qquad \sigma=\sum_xp_x\rho_x,
\]

at a Holevo-capacity-achieving prior, and let `Q_t(d,C)` be its supremum at exactly capacity `C`. The number of quantum input letters is unrestricted. Inverses act on the support of the average. Output states may be pure. The order of the associated Petz divergence is `alpha=1+t`, so the supercritical regime is `t>1`, not `t>2`.

**Theorem.** Fix an integer `d>=2` and a real `t>1`.

1. At `C=0`, both envelopes equal one.
2. At `0<C<=log(d-1)`, both envelopes are infinite. This interval is empty for `d=2`.
3. At `log(d-1)<C<=log d`, both envelopes are finite. Define the unique `epsilon` in `(0,1/d]` by

   \[
   h(\epsilon)+(1-\epsilon)\log(d-1)=C,
   \qquad h(u)=-u\log u-(1-u)\log(1-u).
   \tag{1}
   \]

   Then the **quantum envelope is exactly**

   \[
   \boxed{
   Q_t(d,C)=\epsilon^{1-t}+(d-1)^t(1-\epsilon)^{1-t}.}
   \tag{2}
   \]

   It is attained by a pure Fourier ensemble with `d` input letters and average spectrum

   \[
   \left(\epsilon,\frac{1-\epsilon}{d-1},\ldots,
               \frac{1-\epsilon}{d-1}\right).
   \tag{3}
   \]

4. In the open finite regime `log(d-1)<C<log d`, the classical supremum is attained and is **strictly below** (2). At `C=log d`, both values are `d^t`.

The exact finite classical value remains open here. The theorem solves the quantum optimization for every `t>1`, including the entire positive-capacity range for qubits.

## 2. Why rank creates the threshold

For every ensemble, the actual information obeys

\[
 C=S(\sigma)-\sum_xp_xS(\rho_x)\le S(\sigma).
 \tag{4}
\]

A state of rank at most `d-1` has entropy at most `log(d-1)`. Consequently a capacity strictly above this threshold prevents the average output from approaching the rank-deficient boundary.

More explicitly, if `lambda` is its least eigenvalue, entropy is largest, at fixed `lambda`, when the other `d-1` eigenvalues are equal. Hence

\[
 C\le S(\sigma)\le h(\lambda)+(1-\lambda)\log(d-1).
 \tag{5}
\]

The right side increases strictly on `[0,1/d]`, from `log(d-1)` to `log d`. Therefore `lambda>=epsilon`, where `epsilon` solves (1). The feasible spectra form a compact subset of the strictly positive probability simplex. The same conclusion applies to classical output laws.

Above the threshold the entropy constraint protects inverse moments. At and below the threshold, one eigenvalue can tend to zero while the remaining `d-1` modes still carry the required entropy. This is a geometry-of-support statement, independent of any asymptotic limit in system dimension.

## 3. Reduction of the quantum envelope to a scalar entropy problem

Every density matrix has eigenvalues in `[0,1]`. Functional calculus therefore gives

\[
 \rho_x^{1+t}\le\rho_x \qquad(t>0).
\]

Multiplication by the positive matrix `sigma^{-t}` inside the trace preserves the scalar inequality, even though the factors need not commute. Summing gives

\[
 M_t^q\le\sum_xp_x\operatorname{Tr}\rho_x\sigma^{-t}
       =\operatorname{Tr}\sigma^{1-t}.
 \tag{6}
\]

Thus in the finite regime

\[
 Q_t(d,C)\le
 \max\left\{\sum_{i=1}^dq_i^{1-t}:
       q_i>0,\ \sum_iq_i=1,\ H(q)\ge C\right\}.
 \tag{7}
\]

Lower-dimensional output spaces are automatically excluded by `C>log(d-1)`. The maximization in (7) exists by (5).

The already verified Fourier construction realizes every strictly positive spectrum `q` as the average of `d` pure states, with globally attained capacity `H(q)` and exact moment `sum_i q_i^{1-t}`. Concretely, with `zeta=exp(2*pi*i/d)`, take

\[
 |\psi_x\rangle=\sum_{j=0}^{d-1}\sqrt{q_j}\zeta^{xj}|j\rangle,
 \qquad p_x=1/d.
\]

Phase averaging yields `sigma=diag(q)`. Every row has relative entropy `H(q)` to `sigma`; the relative-entropy radius identity proves global capacity optimality. This is a source theorem, not an additional assumption about the optimizer.

It therefore suffices to solve the scalar problem (7) and show that its optimizer has entropy exactly `C`.

## 4. Scalar extremizer: one small eigenvalue and a flat complement

Put `s=t-1>0` and maximize

\[
 J(q)=\sum_iq_i^{-s}
\]

on the compact set in (7). The endpoint `C=log d` is uniform, giving `J=d^t`. Assume henceforth `log(d-1)<C<log d`.

### The entropy constraint is active

The uniform law is not a maximizer: a sufficiently small nonuniform perturbation remains above entropy `C`, while strict convexity of `u^{-s}` increases `J`.

If a nonuniform maximizing law had `H(q)>C`, moving a small amount of mass from a smaller coordinate to a larger coordinate would increase `J`, decrease entropy continuously, and retain `H(q)>=C`. This is a contradiction. Thus `H(q)=C`.

### At most two distinct coordinates

At a nonuniform positive law, the gradients of `sum_i q_i` and `H(q)` are linearly independent. Lagrange multipliers apply to the smooth entropy level set. For some real `alpha,beta`, each coordinate satisfies

\[
 -s q_i^{-s-1}+\beta(\log q_i+1)=\alpha.
 \tag{8}
\]

For fixed `beta`, the derivative of the left side as a function of `u` is

\[
 u^{-1}\bigl(s(s+1)u^{-s-1}+\beta\bigr).
 \tag{9}
\]

Its bracket is strictly decreasing. If `beta>=0`, (8) has one root and the law is uniform, already excluded. If `beta<0`, the left side first increases and then decreases, so any horizontal line has at most two intersections. Hence the maximizer has precisely two values, `a<b`.

### The smaller value has multiplicity one

Subtracting (8) at `a,b` gives

\[
 \beta=-s\frac{a^{-s-1}-b^{-s-1}}{\log(b/a)}.
 \tag{10}
\]

The Hessian of the Lagrangian `J-beta H-alpha sum_i q_i` at a coordinate equal to `a` is

\[
 \begin{aligned}
 s(s+1)a^{-s-2}+\frac\beta a
 &=s a^{-s-2}\left[(s+1)-
       \frac{1-e^{-(s+1)u}}u\right]>0,\\
 u&=\log(b/a)>0.
 \end{aligned}
 \tag{11}
\]

The strict sign is the elementary inequality `1-e^{-v}<v` for `v>0`.

If two coordinates had the smaller value, their difference vector `e_i-e_j` would be tangent to both equality constraints: its coordinates sum to zero and the entropy derivatives at those two coordinates agree. The constrained second variation along that vector would be twice the positive number in (11), contradicting the second-order necessary condition at a maximum. Constraint regularity guarantees that this tangent vector is realized by a smooth curve in the entropy level set. For `d=2`, two smaller coordinates would mean a uniform law, so this case is already excluded; no positive-dimensional tangent-space argument is needed there.

The maximizer therefore has one coordinate `a` and `d-1` coordinates `b=(1-a)/(d-1)`. The entropy equation uniquely fixes `a=epsilon` from (1). This proves (2) by (6) and the Fourier attainment construction. It also proves uniqueness of the maximizing spectrum up to permutation.

## 5. Equality, classical strictness, and faithfulness

In the finite regime the average `sigma` is strictly positive. Equality in (6) forces

\[
 \operatorname{Tr}\bigl(\rho_x-\rho_x^{1+t}\bigr)\sigma^{-t}=0
\]

for every active `x`. The first matrix is positive semidefinite and the second positive definite, so `rho_x=rho_x^{1+t}`. With trace one, this means `rho_x` is a rank-one projector. Every maximizing quantum ensemble thus consists of pure active outputs and has average spectrum (3).

When `C<log d`, capacity optimality additionally forces each active pure vector to have squared overlap `epsilon` with the one-dimensional small-eigenvalue space. Indeed its divergence to the average is

\[
 -\log b+|\langle 0|\psi_x\rangle|^2\log(b/\epsilon),
\]

which equals `C=-epsilon log epsilon-(1-epsilon)log b` exactly when that squared overlap is `epsilon`. The Fourier ensemble is one realization of this geometry. At `C=log d` the average is uniform, there is no distinguished small eigenspace, and this overlap characterization does not apply.

For a classical channel, equality in the analogue of (6) requires every active row to be deterministic. In the high-capacity regime, `C>log(d-1)` requires all `d` output letters and all `d` input letters to be active. A deterministic channel with `d` active output letters has capacity `log d`, contradicting `C<log d`. Thus every classical channel in the open finite regime has a moment strictly below (2).

Pointwise strictness is enough here to obtain a strict supremum gap. Pad smaller channels to `d` by `d`. The set of stochastic matrices and priors for which capacity equals `C` and the prior is globally maximizing is compact. This follows from continuity of finite-alphabet entropy and of the maximum over the compact prior simplex. Equation (5) uniformly bounds every output probability below by `epsilon`; hence the moment is continuous on that compact set. The classical supremum is attained and cannot equal (2).

All active output states in a quantum maximizer are pure, so no ensemble of faithful output states attains (2) for `d>=2`. The same value is nevertheless the supremum over faithful ensembles if `C<log d`: depolarize the Fourier outputs slightly and adjust their spectral parameter to restore the exact capacity. To make the existence argument precise, choose parameters strictly on either side of `epsilon`, still in `(0,1/d)`. Their pure capacities lie on opposite sides of `C`; this remains true for sufficiently small positive noise by continuity. The noisy Fourier capacity is continuous and strictly increasing between these parameters, so it has a unique exact-capacity solution. Shrinking the bracketing interval shows that the adjusted parameters converge to `epsilon`, and the moments converge to (2). This does not impose a uniform finite bound on the output log-spectral width.

## 6. Unboundedness at and below the threshold

### A short quantum construction

Assume `d>=3`, write `m=d-1`, and let `0<C<=log m`. For small `epsilon>0`, put

\[
 c_\epsilon=\frac{C-h(\epsilon)}{1-\epsilon}.
\]

For all sufficiently small `epsilon`, `0<c_epsilon<log m`, including at `C=log m`. Choose a strictly positive `m`-point law `r_epsilon` with entropy `c_epsilon`, and define

\[
 q_\epsilon=(\epsilon,(1-\epsilon)r_\epsilon).
\]

Then `H(q_epsilon)=C` exactly, while

\[
 \sum_jq_{\epsilon,j}^{1-t}\ge\epsilon^{1-t}\longrightarrow\infty.
\]

The Fourier construction converts these spectra into actual globally capacity-achieving channels, using `d` pure outputs.

### Classical unboundedness, including the equality endpoint

The source construction extends to equality without change in its mechanism. Set `eta=e^{-k}`, with `k>C`, and choose `e` in `(0,1)` so that

\[
 (1-e)\log\frac{1-e}{1-\eta e}-e\log\eta=C.
 \tag{12}
\]

Existence follows from continuity and the endpoint values zero and `k`. The first term is nonpositive, so `e>=C/k`.

Put `c_0=C+log(1-eta e)`. As `k` tends to infinity, `c_0` tends to `C` from below. Therefore `0<c_0<log m` for large `k`, even when `C=log m`. Take an `m`-letter symmetric channel of capacity `c_0`, with uniform optimal output, append an unused output, and add one row with success probability `e` on the new output and common mass `1-e` uniformly on the old outputs. Assign prior `eta` to the new row and `(1-eta)/m` to each old row.

The old-row divergences to the actual output equal `c_0-log(1-eta e)=C`; the new-row divergence equals `C` by (12). The information-radius identity certifies exact global capacity `C`. The single new-row/new-output cell contributes

\[
 e\eta^{1-t}\ge\frac Ck e^{(t-1)k}\longrightarrow\infty.
 \tag{13}
\]

Both classical alphabets have exactly `d` letters throughout. Every input prior and output probability is strictly positive, although the old rows have zero transition probability to the new output. This proves classical unboundedness on the entire claimed interval.

## 7. A new fixed-dimension classical/quantum separation

The exact quantum result reveals another asymptotic regime. Fix `d>=2`, let

\[
 C=\log(d-1)+\delta,\qquad\delta\downarrow0,
\]

through the finite regime. Equation (1) gives

\[
 \delta=\epsilon\log(1/\epsilon)
    +[1-\log(d-1)]\epsilon+O(\epsilon^2),
\]

and therefore

\[
 \epsilon\sim\frac\delta{\log(1/\delta)},\qquad
 \boxed{Q_t(d,C)\sim
       \left(\frac{\log(1/\delta)}\delta\right)^{t-1}.}
 \tag{14}
\]

Classical capacity optimality imposes an additional constraint on **input** probabilities, stronger than the output spectral entropy floor. Let `p_x` be any input weight in a capacity-optimal classical system with at most `d` inputs. All `d` inputs must be active in the high-capacity regime. Delete `x`, renormalize the remaining prior, and let its output be `q_-` and its mutual information `I_-`. The active-row equal-divergence condition and Donald's identity give

\[
 I_-=C-D(q_-\Vert q)\le\log(d-1).
\]

Since `q=(1-p_x)q_-+p_xW_x`, entrywise domination gives

\[
 \delta\le D(q_-\Vert q)\le-\log(1-p_x),
 \qquad p_x\ge1-e^{-\delta}.
 \tag{15}
\]

Every likelihood ratio satisfies `R=W_xy/q_y<=1/p_x`; hence

\[
 M_t=\mathbb E_P R^t
 \le(1-e^{-\delta})^{1-t}\mathbb E_P R
 \le d(1-e^{-\delta})^{1-t}.
 \tag{16}
\]

The final inequality is the ordinary finite-dimension order-two bound. Consequently

\[
 \boxed{
 \liminf_{\delta\downarrow0}
 \frac{Q_t(d,\log(d-1)+\delta)}
      {A_t(d,\log(d-1)+\delta)\,[\log(1/\delta)]^{t-1}}
 \ge\frac1d.}
 \tag{17}
\]

Thus the quantum/classical ratio diverges at fixed dimension when approaching the rank threshold from above. Both envelopes are finite at each capacity in this limit. Equation (17) is a lower bound on the separation, not a matching asymptotic for the classical envelope. It holds for `d=2` as well, where the threshold is zero; the true binary classical upper behavior can be considerably smaller than (16).

The capacity constraint therefore produces two different protections. Quantum entropy forces a least average eigenvalue of order `delta/log(1/delta)`. Classical stationarity with a bounded input alphabet forces every input probability to be at least order `delta`. Both arise from removing one mode, but the constraint is imposed on different probability laws.

### A nonmatching classical lower bound above the threshold

For `d>=3`, both envelopes diverge when the threshold is approached from above. This is stronger than the ratio divergence alone, and follows from a compact exact-capacity classical construction. Write `m=d-1`, `C_*=log m>0`, and set

\[
 z=1-e^{-\delta},\qquad C=C_*+\delta.
\]

Choose the unique `e` in `(z,1)` satisfying

\[
 D\bigl(\operatorname{Bern}(e)\Vert\operatorname{Bern}(z)\bigr)=C.
 \tag{17a}
\]

For `0<delta<log(d/(d-1))`, the binary divergence is zero at `e=z`, strictly increasing thereafter, and equals `log(1/z)>log d>C` at `e=1`, proving existence and uniqueness. Use `m` noiseless old rows on the first `m` outputs and one new row with common mass `(1-e)/m` on each old output and mass `e` on the last output. Give the new row prior `eta=z/e` and each old row prior `(1-eta)/m`. The average output is `((1-z)/m,...,(1-z)/m,z)`.

Each old-row divergence is `log m-log(1-z)=C`; the new-row divergence is exactly (17a). The equal-divergence identity therefore certifies global capacity `C`, with exactly `d` input and `d` output letters. Its moment is

\[
 M_t=\left(1-\frac ze\right)\left(\frac m{1-z}\right)^t
     +\frac ze\frac{(1-e)^{1+t}}{(1-z)^t}
     +e^t z^{1-t}.
 \tag{17b}
\]

Equation (17a) rearranges to `e[log(1/z)-delta]-h(e)=C_*`. Since `h(e)<=log 2`, it first implies `e->0`, and then `e log(1/z)->C_*`. Thus `e~C_*/log(1/delta)` and `z~delta`. The last term of (17b) diverges and dominates the bounded first term and vanishing second term. Consequently this witness gives

\[
 M_t\sim
 \frac{[\log(d-1)]^t}{[\log(1/\delta)]^t}\,
       \delta^{1-t},\qquad
 A_t(d,\log(d-1)+\delta)\ge M_t.
 \tag{17c}
\]

This is a **nonmatching lower bound**: (16) gives an upper bound asymptotic to `d delta^(1-t)`, leaving a logarithmic factor of order `[log(1/delta)]^t` between these classical bounds. It establishes divergence from the finite side for every `d>=3`, while leaving the exact classical critical behavior open. The construction uses `C_*>0` and makes no corresponding binary claim.

## 8. Behavior at maximal capacity

For completeness, write `eta=log d-C` and let `eta` tend to zero from above. Expanding (1) about `epsilon=1/d` gives

\[
 Q_t(d,C)=d^t\left[1+t(t-1)\eta+O(\eta^{3/2})\right].
 \tag{18}
\]

The expansion assumes fixed `d,t`. At `C=log d`, a noiseless classical channel attains `d^t`, matching the quantum formula.

## 9. Literature comparison and verification boundary

D. W. Berry and B. C. Sanders, *Bounds on general entropy measures*, Journal of Physics A 36 (2003), 12255–12265, arXiv:quant-ph/0305059, is especially close prior work. Its Theorem 1 obtains the one-small-plus-flat family when `f'` expressed as a function of `g'` is strictly concave. For the present functions `f(u)=u^(1-t)` and `g(u)=-u log u`, this composition is `-(t-1) exp(t(g'+1))`, which is strictly concave. Their printed hypotheses require a finite function on `[0,1]` with `f(0)=0`, so the negative-power objective does not directly satisfy the statement at zero. Our high-entropy domain has a strictly positive spectral floor, and the self-contained argument in Section 4 supplies the corresponding interior adaptation. The spectral shape and the extremization mechanism are established mathematical patterns; they should not be advertised as new here.

The source program already cites Y. Sakai and K.-I. Iwata, *Extremal Relations Between Shannon Entropy and l_alpha-Norm*, arXiv:1601.07678. Its displayed Theorem 1 and Corollary 1 concern positive orders `alpha>0`. Its preliminary Lemma 3 also mentions negative orders, but the complete theorem inspected in the PDF is not stated for the negative exponent `1-t<0` used here. The one-small-plus-flat spectrum is their familiar `w_d` family in the highest-entropy interval. That relationship must be credited; absence of the exact negative-order theorem from the inspected statements does not establish priority.

P. Harremoes, *Joint Range of Renyi Entropies*, Kybernetika 45 (2009), 901–911, arXiv:0904.2477, is another directly relevant scalar entropy-diagram reference. The primary paper was inspected: page 903 explicitly restricts the detailed development to nonnegative orders; Theorems 2 and 3 assume `alpha_1>alpha_2>0`. It proves the familiar mixtures-of-uniform-laws geometry in that domain. Thus neither this paper nor the inspected Sakai–Iwata theorem can simply be cited as if it directly supplied the negative-power maximization here. Their methods and extremal families are clear predecessors. The scalar Lagrange argument above is included in full so the channel result does not depend on an unstated extension of a positive-order theorem.

The review-suggested finiteness threshold is a correction/closure of an existing discussion, not a new law. The scientifically stronger candidate is the exact operationally constrained quantum envelope, its optimizer geometry and the new fixed-dimension separation (17). Its ingredients are established, and independent mathematical review and a broader literature search remain necessary before making a priority claim.

Primary/source links:

- Source definitions and previous unboundedness proof: https://github.com/WillyNilsson/information-fluctuations/blob/82c81a5ae7fff7dee0ab80725f712930a6995d0c/research/information-unification/RENYI_RESOURCE_ENVELOPE.md
- Existing actual Fourier capacity and moment development: https://github.com/WillyNilsson/information-fluctuations/blob/82c81a5ae7fff7dee0ab80725f712930a6995d0c/research/information-unification/lean/InformationUnification/QuantumFourier.lean
- Public venue review that identified the threshold and endpoint: https://github.com/WillyNilsson/information-fluctuations/blob/aa820a64142e3d80ebd78b2cdcfc0de102afa67a/research/information-unification/publication/certxiv/capacity-ai-review-v1.json
- Berry–Sanders primary PDF, especially hypotheses on page 3 and Theorem 1 on page 5: https://arxiv.org/pdf/quant-ph/0305059
- Sakai–Iwata primary PDF, especially Theorem 1 and Lemma 3: https://arxiv.org/pdf/1601.07678
- Harremoes primary paper: https://www.kybernetika.cz/content/2009/6/901/paper.pdf

`verify_supercritical.py` supplies independent numerical diagnostics of the spectrum optimization, actual Fourier matrices, the equality-endpoint and upper-side classical constructions, and the critical asymptotics. Such calculations detect mistakes in examples and formulas; they do not prove the universal optimization statements.

The recorded run checked all 126 two-value stationary multiplicity candidates in 36 resource/order cases. It attempted 180 full-simplex SLSQP searches; 104 reported optimizer success, while 76 failures are retained explicitly. Approximate candidates were normalized and, when needed, moved toward the uniform law to restore the entropy constraint before comparison. The largest relative excess over the claimed maximum was `1.7e-14`, consistent with floating-point rounding; the stationary-branch comparison excess was below `1.8e-13`. Actual Fourier matrices in dimensions two, three and five reproduced nine moment formulas to relative error below `4.5e-16`. The classical equality-threshold construction at `d=3, C=log 2` was checked with 110 decimal digits at `k=10,30,100`; its row-divergence residuals were below `1.6e-110`, while its order-three moment grew to approximately `10^41.27`. These diagnostics are reproducible and are not global optimization certificates.

The upper-side classical construction (17a)–(17c) was additionally checked at `d=3,5,8`, `delta=10^-3,10^-6`, and `t=1.25,2,4`. Both the largest row-divergence residual and the largest relative disagreement between direct and closed-form moments were below `3.4e-111`. For example, at `d=3,t=2` the exact-capacity witness moment increases from approximately `31.3083` at `delta=10^-3` to `4653.8689` at `delta=10^-6`. The records retain its full channel, prior and output law, direct row divergences, direct moments, the closed expression (17b), and comparison to the asymptotic expression. The finite-`delta` asymptotic comparison is only a convergence diagnostic, not an asserted finite-parameter lower inequality.
