# The cost of approaching the finite-resource frontier

14 December 2026. Research direction: Willy Nilsson. Mathematical development,
implementation and internal review: ChatGPT.

This is a research continuation of source snapshot
`82c81a5ae7fff7dee0ab80725f712930a6995d0c`. These are written arguments, not new
Lean certificates. They use the source's exact state/block equivalence,
dimension-independent local coefficient, and attained exceptional-block
maximum. The latter still depends on the written dimension reduction. No
literature priority or external review is claimed.

## 1. Statement

Fix finite `B >= 0` and `Delta > 0`. Let `F=F(B,Delta)` denote the supremum of
`V(rho||sigma)/D(rho||sigma)` over all faithful normalized finite-dimensional
pairs with

\[
\operatorname{osc}(\log\rho)\le B,\qquad
\operatorname{osc}(L)\le\Delta,\qquad L=\log\rho-\log\sigma,
\qquad D>0.
\]

Let `F_d` be the same supremum in dimension exactly `d >= 2`, and set

\[
K_0(B)=\begin{cases}2,&B=0,\\ B\coth(B/2),&B>0.\end{cases}
\]

**Written result.** For every such fixed pair of resource bounds:

1. `F > K_0(B)`.
2. Every admissible normalized pair satisfies the sharpened envelope
   \(V\le FD-D^2\), and hence \(V/D<F\).
3. There exist constants `c_-,c_+ > 0` and an integer `d_0`, depending only
   on `(B,Delta)`, such that for every `d >= d_0`,
   \[
   \boxed{\frac{c_-}{d}\le F-F_d\le\frac{c_+}{d}.}
   \]
4. If `V/D >= F-epsilon`, distinguishing the two states with equal priors
   and error at most a fixed `p<1/2` requires at least
   \[
   n\ge\frac{2(1-2p)^2}{\varepsilon}
   \]
   independent copies, even with arbitrary collective measurements. There
   are approaching families for which dimension and sufficient copy count
   are both `O(1/epsilon)`.

Thus a two-level *exceptional block* determines the frontier, while a
normalized realization near the frontier requires a growing Hilbert space.
The dimension cost is `Theta(1/epsilon)`, corresponding to only
`Theta(log(1/epsilon))` qubits. This is a dimension and sample statement;
it is not a circuit-complexity or state-preparation lower bound.

## 2. A strict improvement over the infinitesimal coefficient

For `B=0`, the source proves `F(0,Delta)=kappa(Delta)>2`, where

\[
g(x)=x+e^{-x}-1,\qquad \kappa(x)=x^2/g(x),\quad \kappa(0)=2.
\]

For `B>0`, put `b=B/2`, `r=tanh b`, and choose
`0<a<min(Delta/2,2b)`. In the source's exceptional-qubit parametrization,
take `c=a/(2b)` and initially `t=0`. Then

\[
q=\sqrt{b^2+a^2-2bac}=b,\qquad v=rac=ra^2/(2b)>0.
\]

The quotient is

\[
R(t)=\frac{t^2+a^2+2tv}{t+v+e^{-t}-1}.
\]

Consequently `R(0)=2b/r=K_0(B)` and `R'(0)=2`. A small positive `t` is
admissible, so `F>K_0(B)`. This argument deliberately uses an unsaturated
block as a comparison; the existing saturation theorem then dominates it
with a full-width block if desired.

## 3. Exact nonattainment and the entropy cost

For a normalized pair, its own exceptional-block quotient is

\[
R(\rho,L)
=\frac{\operatorname{Tr}\rho L^2}
{\operatorname{Tr}\rho L+\operatorname{Tr}e^{\log\rho-L}-1}
=\frac{V+D^2}{D}=\frac VD+D.
\]

The exact state/block equivalence bounds this by `F`, yielding

\[
F-\frac VD\ge D>0. \tag{1}
\]

This corollary was also suggested in the archived physical-paper AI review.
It is a consequence of an existing proved equivalence, not an independent
new proof of the dimension reduction. In particular every sequence
approaching the frontier has `D -> 0`.

## 4. A quantitative dimension obstruction

Choose `eta=(F-K_0(B))/2>0`. The source's uniform small-contrast theorem
supplies `delta>0` such that every admissible pair with
`osc(L)<=delta` satisfies

\[
V/D\le K_0(B)+\eta=F-\eta. \tag{2}
\]

We may reduce `delta` to be at most `Delta`. A concrete choice can also be
made using the source's bound `kappa(delta)/c(B)`, whose limit is `K_0(B)`,
or the fully formalized local trace-exponential estimate. No dimension
enters this choice.

Write `m=lambda_min(rho)`. From trace one and the spectral ratio bound,

\[
m\ge\frac1{1+(d-1)e^B}\ge\frac{e^{-B}}d. \tag{3}
\]

Normalization puts zero between the extreme eigenvalues of `L`, so
`lambda_max(L)<=Delta`. Let

\[
f(s)=\operatorname{Tr}\exp(\log\rho-sL).
\]

In an eigenbasis of `log rho-sL`, its second derivative is a sum of
`|L_ij|^2` weighted by logarithmic means of the positive eigenvalues of the
exponential. Each weight is at least `m exp(-s Delta)` by the minimum
eigenvalue bound. Therefore

\[
\begin{split}
D&=\int_0^1(1-s)f''(s)\,ds\\
&\ge m\operatorname{Tr}(L^2)
       \int_0^1(1-s)e^{-s\Delta}\,ds
 =\frac{m\operatorname{Tr}(L^2)}{\kappa(\Delta)}. \tag{4}
\end{split}
\]

This uses scalar spectral bounds and the trace-exponential derivative; it
does not assume operator monotonicity of the exponential. If the width of
`L` is greater than `delta`, its two extreme eigenvalues imply
`Tr L^2 >= delta^2/2`. Combining (1), (3), and (4) gives

\[
F-V/D\ge\frac{e^{-B}\delta^2}{2d\kappa(\Delta)}. \tag{5}
\]

If the width is at most `delta`, (2) instead gives the lower bound `eta`.
Hence for every dimension `d>=2`,

\[
F-F_d\ge\frac1d\min\!\left\{\eta,
\frac{e^{-B}\delta^2}{2\kappa(\Delta)}\right\}. \tag{6}
\]

The displayed constant is conservative. Its purpose is to establish the
rate, not to give the exact finite-dimensional envelope.

## 5. Matching construction, including the closed contrast boundary

The source proves that `F` is attained by an exceptional block
`(omega,L_*)` of size `k<=2` when `B>0`. At `B=0`, use the one-dimensional
block `omega=1,L_*=Delta`. Set

\[
T_\gamma=\operatorname{Tr}e^{\log\omega-\gamma L_*},\quad
\mu_\gamma=\operatorname{Tr}\omega\gamma L_*,\quad
N_\gamma=\operatorname{Tr}\omega(\gamma L_*)^2,\quad
G_\gamma=\mu_\gamma+T_\gamma-1.
\]

For total dimension `d>k`, put `w=k/d`, and use

\[
\rho_d=w\omega\oplus\frac{1-w}{d-k}I_{d-k},\qquad
\sigma_d=w e^{\log\omega-\gamma L_*}
\oplus\frac{1-wT_\gamma}{d-k}I_{d-k}. \tag{7}
\]

The common bulk eigenvalue of `rho_d` is `1/d=w/k`, between its exceptional
extreme eigenvalues; hence the background-width bound is preserved exactly.
The logarithm difference is

\[
\gamma L_*\oplus\ell_d I_{d-k},\qquad
\ell_d=\log\frac{1-w}{1-wT_\gamma}.
\]

For `0<=gamma<=1`, `exp(-Delta)<=T_gamma<=exp(Delta)`. When
`w exp(Delta)<=1/2`, the mean-value theorem gives

\[
|\ell_d|\le 2w|T_\gamma-1|\le2w(e^\Delta-1). \tag{8}
\]

Choose

\[
\gamma=1-\frac{2(e^\Delta-1)}\Delta\,w,
\]

which lies in `(0,1]` for all sufficiently large `d`. The width of the
combined spectrum is at most
`gamma Delta+|ell_d|<=Delta`. Both states are faithful and normalized.

Uniform Taylor expansion as `w->0` (with `gamma=1-O(w)`) yields

\[
D_d=wG_\gamma+O(w^2),\qquad
\operatorname{Tr}\rho_d L_d^2=wN_\gamma+O(w^2).
\]

Here `G_gamma` stays bounded away from zero near `gamma=1`.
Smoothness of the fixed finite-dimensional exceptional quotient gives

\[
\frac{V_d}{D_d}=\frac{N_\gamma}{G_\gamma}+O(w)
=F+O(w)=F+O(1/d). \tag{9}
\]

Since every normalized value is below `F`, (9) is the required matching
one-sided `O(1/d)` approximation. Together with (6) it proves the claimed
`Theta(1/d)` rate.

### A more precise expansion when the exceptional spectrum straddles zero

If the maximizing block has strictly negative and positive eigenvalues,
then `ell_d` is eventually inside its interval and we can take `gamma=1`.
Writing `G=mu+T-1` and `F=N/G`, direct scalar Taylor expansion gives

\[
D_d=wG+\tfrac12w^2(T-1)^2+O(w^3),
\]

\[
\boxed{F-\frac{V_d}{D_d}
=w\left[G+\left(\frac F2-1\right)\frac{(T-1)^2}{G}\right]+O(w^2).}
\tag{10}
\]

This is the coefficient for this particular dilution family. It is not
claimed to be the optimal coefficient in `F-F_d`.

## 6. The matching distinguishability cost

For an `epsilon`-close pair, (1) gives `D<=epsilon`. Quantum Pinsker and
additivity of relative entropy give, for the optimal equal-prior `n`-copy
error,

\[
P_{\rm err}^{(n)}\ge\frac12\left(1-\sqrt{nD/2}\right).
\]

Therefore error at most `p<1/2` requires
`nD>=2(1-2p)^2`, and hence the stated `Omega(1/epsilon)` lower bound.

For (7), write `tau_gamma=exp(log omega-gamma L_*)`. Its square-root
overlap is exactly

\[
q_{1/2}(w)=w\operatorname{Tr}(\sqrt\omega\sqrt{\tau_\gamma})
+\sqrt{(1-w)(1-wT_\gamma)}
=1-wj_*+O(w^2),
\]

where

\[
j_*=\frac{1+T}{2}-\operatorname{Tr}(\sqrt\omega\sqrt\tau)
=\frac12\|\sqrt\omega-\sqrt\tau\|_{\rm HS}^2>0.
\]

The last strict inequality follows from `L_* != 0`. The standard
square-root Chernoff upper bound gives
`P_err^(n)<=q_{1/2}(w)^n/2`, so `n=O(1/w)` suffices for any fixed target
error in `(0,1/2)`. Choosing `d` proportional to `1/epsilon` in (9)
establishes matching orders of dimension and copy count.

## 7. Interpretation and limits

The active two-level block is a finite perturbation carried by probability
`w=Theta(1/d)`. It contributes order `w` to both entropy and ordinary
variance, retaining a finite ratio. The bulk supplies normalization without
increasing background spectral contrast. The local coefficient cannot
reach the full finite-contrast frontier, which forces an approaching
sequence to keep a finite local contrast while making its statistical
weight small. Bounded background ratio turns that small weight into a
dimension cost.

This establishes a resource mechanism rather than a universal law of
computation. A specified exceptional block can be simple to address.
Unitary conjugation preserves the information quantities while changing
the circuit required to address it. Measurement restrictions require their
own resource model.

### Sources

- Source snapshot: `research/information-unification/FRONTIER_EXPLORATION.md`
  (state/block equality and dilution), `FRONTIER_DIMENSION_TWO.md`,
  `FRONTIER_SATURATION.md` (attained exceptional maximum), and
  `LOCAL_ENDPOINT.md` (the dimension-independent local coefficient).
- M. Ohya and D. Petz, *Quantum Entropy and Its Use*, Springer (1993), for
  standard relative-entropy/trace-distance inequalities; the argument only
  uses quantum Pinsker and relative-entropy additivity.
- K. M. R. Audenaert et al., *Discriminating States: The Quantum Chernoff
  Bound*, Physical Review Letters 98, 160501 (2007),
  https://arxiv.org/abs/quant-ph/0610027,
  https://doi.org/10.1103/PhysRevLett.98.160501.
