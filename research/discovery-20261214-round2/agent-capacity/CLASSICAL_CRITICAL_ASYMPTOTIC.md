# The classical critical envelope: closing the logarithmic gap

14 December 2026. Research directed by Willy Nilsson; written derivation and diagnostics by ChatGPT. This is a research continuation note, not a new paper, publication, or Lean certificate. The recovered source is `82c81a5ae7fff7dee0ab80725f712930a6995d0c`; this continuation starts from `da2cf4f5294d46948ff0f97b85774cf6db5e8913`. Earlier notes are unchanged.

## 1. Result

All logarithms are natural. Retain the source program's definition of `A_t(d,C)` as the supremum of

\[
 M_t(p,W)=\sum_{x,y}p_xW_{xy}(W_{xy}/q_y)^t,\qquad q=pW,
\]

over channels with at most `d` input and `d` output letters, at a globally capacity-achieving prior `p`, and at exact capacity `C`. Unused columns contribute zero. Fix `d>=3`, `t>1`, and write `c_*=log(d-1)`, `C=c_*+delta`.

**Critical asymptotic.** As `delta` tends to zero from above,

\[
 \boxed{A_t(d,c_*+\delta)\sim
 c_*^t\frac{\delta^{1-t}}{[\log(1/\delta)]^t}.}
 \tag{1}
\]

The previous rare-row witness is therefore asymptotically optimal, including its leading constant. Combining (1) with the exact quantum answer from the first continuation gives

\[
 \boxed{\frac{Q_t(d,c_*+\delta)}{A_t(d,c_*+\delta)}
 \sim\frac{[\log(1/\delta)]^{2t-1}}{[\log(d-1)]^t}.}
 \tag{2}
\]

The upper proof uses only the input-alphabet bound. Thus (1) remains true with at most `d` inputs and any finite number of outputs: the matching construction already uses `d` outputs.

Two sharp scalar comparisons produce the previously missing logarithms. Capacity lost by deleting an input forces a prior of order `delta log(1/delta)`, rather than merely order `delta`. The relative-entropy cost of a rare high-likelihood event reduces its moment contribution by another logarithm. At this threshold, only one input can have a vanishing prior.

## 2. Functional comparison lemma

Suppose `f(1)=g(1)=f'(1)=g'(1)=0`, `g''>0`, and `f''/g''` increases. Then `f/g`, continuously extended at one by `f''(1)/g''(1)`, increases. To see this above one, `f'/g'` is the weighted mean of `f''/g''` on `[1,r]` with weights `g''`, and therefore increases with the upper limit. Apply the same observation to `f/g`. Below one the weighted means run over `[r,1]`; increasing the lower endpoint removes smaller values, so the two ratios again increase. The limits at one agree. Strict derivative-ratio increase gives strictness. This is standard functional domination for `f`-divergences.

We use `phi(r)=r log r-r+1`, with `phi(0)=1`.

## 3. Sharp comparison between a mixture's two divergences

For probability laws `u,v`, `0<p<1`, and `q=(1-p)u+pv`,

\[
 \boxed{D(u\Vert q)\le K(p)D(v\Vert q),\qquad
 K(p)=\frac p{\log(1/p)-1+p}.}
 \tag{3}
\]

The constant is optimal for each `p`, and the inequality is strict if `u!=v`.

Put `r=v/q` on the support of `q`. Then `0<=r<=1/p`, `u/q=(1-pr)/(1-p)`, and both divergences are expectations of their corresponding `phi` functions. For `f_p(r)=phi((1-pr)/(1-p))`,

\[
 \frac{f_p''(r)}{\phi''(r)}
 =\frac{p^2r}{(1-p)(1-pr)}
\]

is strictly increasing on `(0,1/p)`. Section 2 bounds `f_p/phi` by its endpoint value at `r=1/p`, which is `K(p)`.

Equality can occur pointwise only at `r=1` or `r=1/p`. A nontrivial probability law supported on those values cannot satisfy `E_q r=1`, proving strictness. For sharpness take `u=(1,0)`, `v=(1-a,a)`, and let `a` decrease to zero. Then `D(u||q)~pa`, while `D(v||q)~a[log(1/p)-1+p]`. The sharp constant is approached, rather than attained by a distinct finite pair.

## 4. A stronger prior floor from deletion of one input

At a capacity-achieving prior every active row satisfies `D(W_x||q)=C`. Since `C>log(d-1)`, all `d` input letters must be active. Delete input `x`, renormalize the other priors, and call their average output `q_-` and mutual information `I_-`. The relative-entropy decomposition gives

\[
 C=I_-+D(q_-\Vert q),\qquad I_-\le c_*.
\]

Apply (3) to `q=(1-p_x)q_-+p_xW_x`. It follows that

\[
 \delta\le D(q_-\Vert q)<K(p_x)C.
 \tag{4}
\]

Using `C=c_*+delta` and rearranging gives `c_*p_x>=delta[log(1/p_x)-1]`. Let `W_0` denote the principal real Lambert function. Since `K` increases, every active prior satisfies

\[
 \boxed{p_x\ge\lambda_\delta:=
 \frac\delta{c_*}W_0\!\left(\frac{c_*}{e\delta}\right)
 \sim\frac{\delta\log(1/\delta)}{c_*}.}
 \tag{5}
\]

Here `log(1/lambda_delta)=1+c_* lambda_delta/delta` defines the scalar floor. Actual positive-capacity channels have strict inequality. The witness below approaches this floor asymptotically. The older bound `p_x>=1-exp(-delta)` discarded the rare row's own KL constraint and missed a logarithm.

## 5. Sharp row moment versus row information cost

For `t>0`, put `g_t(r)=r^(1+t)-(1+t)r+t`. Its second-derivative ratio to `phi` is `t(1+t)r^t`, which increases. A row of prior `p` has likelihood `r=W_x/q<=1/p`. Section 2 therefore gives

\[
 \mathbb E_{W_x}r^t-1=\mathbb E_q g_t(r)
 \le C\chi_t(p),\qquad
 \chi_t(p)=\frac{p^{-t}-(1+t)+tp}{\log(1/p)-1+p}.
 \tag{6}
\]

Sum with the input prior to obtain the finite-parameter inequality

\[
 \boxed{M_t\le1+C\sum_xp_x\chi_t(p_x).}
 \tag{7}
\]

As `p` decreases to zero,

\[
 p\chi_t(p)\sim\frac{p^{1-t}}{\log(1/p)}.
 \tag{8}
\]

This is the second logarithm: the row KL constraint limits the mass that can occupy the largest likelihood ratio.

## 6. Only one prior can vanish: the sharp upper constant

Take any sequence of capacity-achieving channels with `delta_n` decreasing to zero, and extract a subsequence of their priors converging to `p_*`. Continuity of input entropy and `H(p_n)>=C_n` give `H(p_*)>=log(d-1)`.

If two components of `p_*` vanished, this entropy would be at most `log(d-2)`, a contradiction. Thus either all limiting weights are positive, or exactly one vanishes. In the latter case the others must all equal `1/(d-1)`, since their entropy reaches the maximum possible value on that support.

When every limiting weight is positive, all likelihood ratios are uniformly bounded. The moments remain bounded and are negligible compared with the diverging expression in (1).

Otherwise label the sole vanishing weight `p_n`. Every other term in (7) remains bounded. For sufficiently small `p`, the function `f_t(p)=p^(1-t)/log(1/p)` decreases: its derivative has the sign of `(1-t)log(1/p)+1`. Equations (5), (7) and (8) give

\[
 M_t\le(1+o(1))C_nf_t(p_n)+O(1)
 \le(1+o(1))C_nf_t(\lambda_{\delta_n})+O(1).
 \tag{9}
\]

The last upper expression is asymptotic to `c_*^t delta_n^(1-t)/[log(1/delta_n)]^t`. Hence the normalized `limsup` is at most one. The argument applies to every sequence and to approximate maximizers of the finite envelope, proving the sharp upper bound in (1). No convergence of channel matrices or output-alphabet restriction is needed.

## 7. Matching witness at exact capacity

This channel family is already the **generalized Z-channel** of Shulman and Feder (2004), Section IV, equations (15)–(16). They give its capacity and optimal prior and explain that its exceptional prior can vanish in the nonbinary case. The first continuation independently used the same family. Its construction is therefore established prior work; the statement proved here is its sharp high-order asymptotic extremality under the capacity constraint.

Let `m=d-1`, `z=1-exp(-delta)`, and choose `a` in `(z,1)` so that

\[
 D(\operatorname{Bern}(a)\Vert\operatorname{Bern}(z))
 =c_*+\delta.
 \tag{10}
\]

For `0<delta<log(d/(d-1))`, the left side increases from zero to `log(1/z)>log d`, so the solution exists and is unique.

Use `m` deterministic old rows, one on each of `m` old outputs. A new row assigns `(1-a)/m` to each old output and `a` to the last output. Give it prior `eta=z/a`, and the old rows equal priors `(1-eta)/m`. The average output is `((1-z)/m,...,(1-z)/m,z)`.

Every old-row divergence equals `log m-log(1-z)=c_*+delta`; the new row has the same divergence by (10). The relative-entropy radius identity certifies exact global capacity. Its exact moment is

\[
 M_t=(1-\eta)\left(\frac m{1-z}\right)^t
 +\eta\frac{(1-a)^{1+t}}{(1-z)^t}
 +a^tz^{1-t}.
 \tag{11}
\]

Equation (10) rearranges to `a[log(1/z)-delta]-h(a)=c_*`. First `h(a)<=log 2` gives `a->0`; substituting this back gives `a log(1/z)->c_*`. Consequently

\[
 a\sim\frac{c_*}{\log(1/\delta)},\qquad z\sim\delta,
 \qquad \eta\sim\frac{\delta\log(1/\delta)}{c_*}
 \sim\lambda_\delta.
\]

The last term in (11) diverges and dominates the bounded first term and vanishing second term. It is asymptotic to the expression in (1), proving the matching lower bound and the theorem.

An equivalent, often more accurate numerical scale is `delta lambda_delta^(-t)`, with `lambda_delta` from (5):

\[
 A_t(d,c_*+\delta)\sim
 \frac{c_*^t\delta^{1-t}}
 {[W_0(c_*/(e\delta))]^t}.
 \tag{11a}
\]

This retains the Lambert logarithmic correction. No uniform error estimate or finite-parameter inequality is asserted by (11a).

## 8. The binary endpoint is different

For a positive-capacity binary-input channel, deleting either input leaves mutual information zero. Thus `D(q_-||q)=C` exactly, and (3) gives `K(p)>1`. Equivalently,

\[
 \boxed{1/e<p<1-1/e.}
 \tag{12}
\]

This is a known classical theorem. Shulman and Feder (2004), extending Majani and Rumsey, prove the general cap `p_x<=1-1/e`; Liang (2004) records the strict positive-capacity form. The binary lower bound follows by complementing the prior. Our deletion argument recovers it as the `c_*=0` endpoint of the same mechanism.

Every binary likelihood ratio is below `e`. Applying Section 5 to the complete joint likelihood law gives, for fixed `t>0`,

\[
 1\le A_t(2,C)
 \le1+\bigl[e^{1+t}-(1+t)e+t\bigr]C.
 \tag{13}
\]

Thus `A_t(2,C)->1` as `C->0`; for `t>1`, the quantum envelope instead diverges like `[log(1/C)/C]^(t-1)`. The coefficient in (13) is not asserted sharp. The binary small-capacity slope has an additional optimization described separately.

## 9. Attribution and verification boundary

Functional domination of `f`-divergences is established methodology. The mixture coefficient (3) is a direct sharp application; a targeted search has not established that this exact form or the capacity-critical application is new. The intended result is the complete asymptotic under operational capacity constraints, not a claim to have invented scalar divergence comparison, the generalized Z-channel, or the binary prior theorem. Shulman–Feder studies the different optimization of loss from using a uniform prior; its Z-channel extremality result for that objective does not establish high-moment extremality.

Primary sources inspected:

- N. Shulman and M. Feder, *The Uniform Distribution as a Universal Prior*, IEEE Transactions on Information Theory 50 (2004), 1356–1362. Author PDF: https://www.eng.tau.ac.il/~meir/articles/47%20The%20Uniform%20Distribution%20as%20a%20Universal%20Prior.pdf . DOI: https://doi.org/10.1109/TIT.2004.828152 .
- X. B. Liang, *On a conjecture of Majani and Rumsey*, ISIT 2004, p. 60. Institutional record with the strict positive-capacity statement: https://repository.lsu.edu/eecs_pubs/841/ .
- I. Sason and S. Verdu, *f-Divergence Inequalities*, IEEE Transactions on Information Theory 62 (2016), 5973–6006, DOI 10.1109/TIT.2016.2603151. Author PDF: https://webee.technion.ac.il/people/sason/f-divergence%20inequalities.pdf . The companion primary paper *f-Divergence Inequalities via Functional Domination* describes the method explicitly: https://webee.technion.ac.il/people/sason/ICSEE16-ISSV-paper.pdf .

The earlier definitions, quantum result and classical witness remain in the unchanged first-round `agent-recovery/SUPERCRITICAL_PHASE_DIAGRAM.md`. No older proof file or manuscript was edited. Numerical diagnostics accompany this note, but the result rests on the written inequalities and compactness argument. Independent mathematical review remains necessary before a publication or novelty claim.

## 10. Recorded diagnostics

Running `verify_capacity_round2.py` produced `capacity-round2-diagnostics.json`. It checked 180 independently sampled mixture pairs against (3), plus 12 sequences approaching its sharp constant. Nine random high-capacity channels in dimensions three, five and eight were optimized by the Blahut–Arimoto iteration and checked against the prior floor and row-moment bound; all nine converged, with active-row divergence spread below `7.6e-14`.

The generalized Z construction was evaluated directly at `d=3,5,8`, `delta=10^-3,10^-6,10^-12,10^-30,10^-80`, and `t=1.25,2,4`, using 170 decimal digits. The maximum row-divergence residual was below `4.2e-171`. The records retain the actual prior, Lambert floor, sharp mixture-ratio comparison, and direct moments relative to the leading asymptotic, Lambert scale and row upper bound. At `d=3,delta=10^-80`, the rare prior is `1.00001093` times its floor and the direct moment is `0.99998901` times the row upper bound for the displayed orders.

Convergence of the uncorrected logarithmic asymptotic is slow: even at `delta=10^-80`, the `d=3,t=2` moment is about `1.07503` times the expression in (1). This is compatible with the logarithmic corrections and does not invalidate the limit. The diagnostics are not a numerical proof of universal extremality.
