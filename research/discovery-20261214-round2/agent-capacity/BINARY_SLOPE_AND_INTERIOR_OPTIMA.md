# Binary channels at vanishing capacity: a scalar slope and interior optimizers

14 December 2026. A written research derivation, with numerical diagnostics but no new formal certificate. The definition of `A_t(2,C)` retains **both** the two-input and two-output bounds of the source. The stronger alphabet-free-output assertion in the nonbinary critical note does not automatically transfer to this exact binary slope calculation.

## 1. Exact reduction of the small-capacity slope

Fix `t>0`. For `0<r<1`, define

\[
 w(r)=\exp\!\left(-1-\frac{r\log r}{1-r}\right),\qquad
 p(r)=\frac{w(r)-r}{1-r},\qquad
 c(r)=-\log w(r)-1+w(r).
 \tag{1}
\]

The number `w(r)` is the identric mean of `1` and `r`; only its displayed formula is needed. Put

\[
 B_t(r)=\frac{p(r)+(1-p(r))r^{1+t}-w(r)^{1+t}}
                  {w(r)^t c(r)},
 \tag{2}
\]

and extend continuously by

\[
 B_t(0)=e^t-1,\qquad B_t(1)=t(t+1).
 \tag{3}
\]

Then the exact slope is the compact scalar maximum

\[
 \boxed{
 A_t(2,C)=1+\beta_t C+o(C),\qquad
 \beta_t=\max_{0\le r\le1}B_t(r).}
 \tag{4}
\]

This characterizes the sharp first-order correction; a closed formula for the maximizer of (2) is not proved here.

### Derivation for rare outputs

Take rows `Bern(s)` and `Bern(sr)` with `s` tending to zero, and let `p_s` be the optimal prior of the first row. Write the output probability as `q_s=s w_s`, with `w_s=p_s+(1-p_s)r`. The known prior interval `(1/e,1-1/e)` keeps these quantities in a compact nondegenerate range when `r<1` is fixed.

The two active row divergences have leading coefficients

\[
 \begin{aligned}
 D(\operatorname{Bern}(s)\Vert\operatorname{Bern}(s w_s))
 &=s[-\log w_s-1+w_s]+O(s^2),\\
 D(\operatorname{Bern}(sr)\Vert\operatorname{Bern}(s w_s))
 &=s[r\log(r/w_s)-r+w_s]+O(s^2).
 \end{aligned}
\]

Their equality forces `w_s->w(r)` and `p_s->p(r)` from (1). Thus `C_s=s c(r)+O(s^2)`. The common-output contribution to the moment equals `1-s w(r)+O(s^2)`, whereas the rare-output contribution equals

\[
 s\frac{p(r)+(1-p(r))r^{1+t}}{w(r)^t}+O(s^2).
\]

Dividing their excess above one by `C_s` gives exactly (2). For every fixed `r<1`, `c(r)>0`; the capacity is continuous with positive derivative at `s=0`, so sufficiently small prescribed capacities are realized exactly. The endpoint `r=0` is the small-success Z-channel and has slope `e^t-1`.

### Why no other binary scaling yields a larger slope

Consider any sequence of positive-capacity two-by-two channels with capacity tending to zero. Write the rows as `Bern(a_n)`, `Bern(b_n)` with `a_n>b_n`, and pass to subsequences. Capacity row balance and vanishing row KL divergences imply `a_n-b_n->0`.

If the common limiting output probability lies strictly between zero and one, every joint likelihood ratio tends uniformly to one. For `phi(r)=r log r-r+1` and `g_t(r)=r^(1+t)-(1+t)r+t`, the ratio `g_t(r)/phi(r)` then tends uniformly to `t(t+1)`. Since the total `phi` expectation is the actual capacity, `(M_t-1)/C` tends to `t(t+1)`.

If the common output tends to a boundary, relabel outputs so that `a_n->0`. Extract a limit of `r_n=b_n/a_n` in `[0,1]`. When the limit `r<1`, the rare-output expansions above apply uniformly on a neighborhood of that limit and give `B_t(r)`. When `r_n->1`, all rare and common likelihood ratios again tend uniformly to one, so the slope is `t(t+1)`. A weakly distinguishable binary symmetric channel attains this latter slope at arbitrarily small exact capacity.

Every subsequential slope is therefore bounded by the maximum in (4), and every point of that maximum's compact domain is asymptotically realizable. Taking approximate maximizers with moment error `o(C)` proves (4). This argument does not assert a global phase classification of the scalar maximum.

## 2. A more symmetric interpretation of the scalar problem

Let `u=1/w(r)>1` and `v=r/w(r)<1`. The optimality equation is

\[
 \phi(u)=\phi(v)=k,\qquad 0\le k\le1.
\]

The prior is `p=(1-v)/(u-v)`, so its mean likelihood is one. The slope can equally be written as

\[
 B_t=\frac{p u^{1+t}+(1-p)v^{1+t}-1}{k}.
 \tag{5}
\]

Thus capacity balance forces the two rare-event likelihoods onto the same KL-cost level. At one endpoint both likelihoods approach one; at the other they reach `e` and zero. Intermediate moment orders can favor an interior equal-cost pair.

The classical mixture comparison in the companion note explains why the upper likelihood endpoint is `e`: it is the binary prior threshold. The optimization here is finer because that coarse endpoint cap discards the simultaneous row-cost balance.

## 3. Rigorous interior-optimum interval

Both endpoint expansions can be calculated explicitly. Set `z=(1-r)/(1+r)`. Taylor expansion at `z=0` gives

\[
 B_t\!\left(\frac{1-z}{1+z}\right)
 =t(t+1)+\frac{t^2(t+1)(3t-5)}{36}z^2+O(z^4).
 \tag{6}
\]

Hence `r=1` cannot maximize the slope when `t>5/3`.

At the opposite endpoint, for fixed `t>0`,

\[
 \begin{aligned}
 B_t(r)=e^t-1
 &+\bigl[e^t(t-e)+e\bigr]r\log r\\
 &-(e-1)e^t r+o(r).
 \end{aligned}
 \tag{7}
\]

Let

\[
 t_{\rm Z}=e+W_0(-e^{1-e})
 =2.4937535303760876\ldots .
 \tag{8}
\]

This is the unique positive zero of `e^t(t-e)+e`. That expression is negative on `(0,t_Z)`. Since `r log r<0`, (7) proves that `r=0` cannot maximize the slope when `0<t<t_Z`.

Consequently:

\[
 \boxed{5/3<t<t_{\rm Z}
 \quad\Longrightarrow\quad
 \text{every global maximizer of }B_t\text{ lies in }(0,1).}
 \tag{9}
\]

This is a rigorous statement of an interior optimal regime. It does **not** prove that the endpoints are global maximizers outside this interval, nor that an interior maximizer is unique. The numbers `5/3` and `t_Z` are endpoint local-stability thresholds; promoting them to a complete global phase diagram would require an additional argument.

At `t=2`, the improvement over the Z-channel is not merely numerical. The coefficient of `r log r` is `e[1+2e-e^2]<0`, so small positive `r` gives a slope strictly above `e^2-1`; and `e^2-1>6=t(t+1)`. Numerical optimization suggests `r≈0.005036` and slope `6.39884797`, compared with the Z-channel's `6.38905610` and the symmetric limit's `6`. The strict superiority follows from the expansions; the decimal maximizing location is only a numerical diagnostic.

## 4. Prior work and remaining question

The binary prior interval and Z-channel small-capacity geometry are established prior work, described in Shulman–Feder (2004) and earlier work by Majani–Rumsey and Golomb. The generalized Z-channel also predates this continuation. Their primary paper optimizes mutual-information loss under a uniform prior, which is a different objective from the high-order moment studied here. Its Z-channel extremality cannot be transferred to (4), as (9) demonstrates.

Primary source: N. Shulman and M. Feder, *The Uniform Distribution as a Universal Prior*, IEEE Transactions on Information Theory 50 (2004), 1356–1362, https://www.eng.tau.ac.il/~meir/articles/47%20The%20Uniform%20Distribution%20as%20a%20Universal%20Prior.pdf . The related functional-domination sources and novelty qualifications are listed in `CLASSICAL_CRITICAL_ASYMPTOTIC.md`.

The remaining scalar question is to characterize all global maximizers of (2), establish or refute the apparent three-regime picture, and determine whether an equally explicit description survives with more than two output letters. Neither a broad novelty claim nor a global phase classification is asserted in this note.

## 5. Diagnostics

The shared script `verify_capacity_round2.py` and output `capacity-round2-diagnostics.json` include 12 actual binary channels at exact target capacities `10^-4,10^-10,10^-30`, for rare-output ratios `0,0.005,0.25,0.9`. Their direct moments at `t=1.25,2,4` converge to (2); row-divergence residuals were below `1.7e-171` at 170-digit working precision. The script separately checks both endpoint expansions.

The scalar exploration uses a grid augmented by local optimization. All five invoked local optimizations reported success. It found interior candidates at `t=1.7,1.8,2,2.25,2.4`, including the value quoted above at `t=2`. At `t=2.4` the apparent improvement above the Z endpoint is only about `1.13e-11`; this illustrates why a coarse grid can miss an interior optimizer. Endpoint maxima suggested by the grid outside the rigorously established interval remain numerical observations. No search result is treated as a global certificate.
