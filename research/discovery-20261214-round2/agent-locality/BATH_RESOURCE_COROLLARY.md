# The bath resource and the joint dimension law

**Status:** written finite-dimensional corollary, 2026-12-14. This uses the BMV atomic argument and cubic comparison in `../BMV_ATOMIC_LOCAL_BOUND.md`, and the matching explicit family in `BATH_ASSISTED_LOCAL_FLUCTUATIONS.md`. The bath energy range is unrestricted. This is not a new formal certificate or a claim of literature priority.

## 1. A second spectral resource

Let

\[
H=I_S\otimes H_E+U,\qquad
\rho=e^{-\beta H}/Z_H,\qquad
\beta>0,\quad \beta\|U\|\le x,
\]

with \(\dim S=d\), \(\dim E=e\). For a nonconstant local Hermitian observable \(A=A_S\otimes I_E\), use the ordinary variance \(V\), canonical variance \(W\), squared modular commutator \(T\), and uniform local variance \(v_0\) defined in the companion note. Put

\[
r=V/W,\qquad
\chi(A)=\frac{\operatorname{osc}(A_S)^2}{4v_0},\qquad
\tau_E=\frac{e^{-\beta H_E}}{Z_E},\qquad
\eta_E=e\|\tau_E\|_\infty.
\]

Then

\[
\boxed{r^3-r\le\frac{T}{4W}
\le x^2e^{2x}\min\{\chi(A),\eta_E\}.}
\tag{1}
\]

Here \(1\le\eta_E\le e\), and

\[
\log\eta_E=D_{\max}(\tau_E\Vert I_E/e).
\]

Thus \(\eta_E\) measures the largest bare-bath thermal eigenvalue relative to the uniform value. It is defined from the bath Hamiltonian in the chosen resource decomposition, not from the interacting reduced bath state.

## 2. Proof with the shared partition function retained

Set \(q=Z_E/Z_H\). The BMV atom associated with a local eigenspace of \(A_S\) of multiplicity \(m_a\) has weight at least \(m_a e^{-x}q\). Summing those atoms after centering at the actual expectation gives

\[
W\ge d v_0 e^{-x}q.
\tag{2}
\]

Weyl's minimum-eigenvalue comparison gives

\[
\|\rho\|_\infty
\le \frac{e^x e^{-\beta\lambda_{\min}(H_E)}}{Z_H}
=e^x\|\tau_E\|_\infty q.
\tag{3}
\]

Let \(A_0=A-(\operatorname{Tr}_S A_S/d)I\). Because \(A\) commutes with the bare bath Hamiltonian,

\[
\begin{aligned}
T&=\beta^2\operatorname{Tr}\rho[U,A_0]^\dagger[U,A_0]\\
&\le\beta^2\|\rho\|_\infty\|[U,A_0]\|_F^2\\
&\le4x^2\|\rho\|_\infty\operatorname{Tr}A_0^2\\
&=4x^2\|\rho\|_\infty e d v_0.
\end{aligned}
\tag{4}
\]

The middle inequality is the ordinary Frobenius submultiplicativity bound \(\|[U,A_0]\|_F\le2\|U\|\|A_0\|_F\). Dividing (4) by four times (2) and inserting (3) cancels \(q\), producing

\[
\frac{T}{4W}\le x^2 e^{2x}\eta_E.
\]

The companion note supplies \(r^3-r\le T/(4W)\) and the alternate bound \(T/(4W)\le\chi(A)x^2e^{2x}\). Taking their minimum proves (1). In particular,

\[
r\le1+\bigl[x^2e^{2x}\min\{\chi(A),\eta_E\}\bigr]^{1/3}.
\tag{5}
\]

Keeping the same partition-function ratio in (2) and (3) matters: bounding each quantity separately would unnecessarily replace \(e^{2x}\) by \(e^{4x}\).

## 3. Sharp growth under joint dimension budgets

For integer budgets \(d\ge2\), \(e\ge1\), let \(R_{d,e}(x)\) be the supremum of \(V/W\) over all such models with local dimension at most \(d\), bath dimension at most \(e\), and arbitrary finite bath energies. Then, for fixed \(x>0\),

\[
\boxed{R_{d,e}(x)=\Theta_x\!\bigl(\min\{d,e\}^{1/3}\bigr)
\quad\text{as }\min\{d,e\}\to\infty.}
\tag{6}
\]

For the upper bound, use \(\chi(A)\le d/2\) and \(\eta_E\le e\) in (5):

\[
R_{d,e}(x)\le
1+\bigl[x^2e^{2x}\min\{d/2,e\}\bigr]^{1/3}.
\tag{7}
\]

For the lower bound, take the explicit exchange family in the other note with

\[
m+1=\min\{d,e\},\qquad h=0,\qquad g=x,
\qquad E=(x^2m)^{1/3}.
\]

Its actual local and bath dimensions both equal \(m+1\), and its interaction norm is exactly \(x\). Its exact formulas give

\[
V/W\sim\frac13(x^2m)^{1/3},
\]

which proves (6). In that family,

\[
\|\tau_E\|_\infty=\frac1{1+m e^{-E}}\to1,
\qquad \eta_E\sim m+1.
\]

The bath dimension and its thermal nonuniformity both enter the construction. At fixed \(x\), a sequence with \(V/W=\Omega(d^{1/3})\) must have \(\eta_E=\Omega(d)\), hence bath dimension \(\Omega(d)\). The construction attains the necessary order of bath dimension. A fixed bath dimension bounds the ratio uniformly in local dimension; a growing bath whose \(\eta_E\) remains bounded also cannot produce divergence.

## 4. Relative-information consequence

Define \(F_{\mathrm{loc}}(d,e,x,\Delta)\) using the local Gibbs pairs in the companion note, adding the bath dimension budget \(e\). The resource bound applies to the background Hamiltonian, and \(\Delta>0\) bounds the contrast of the local perturbation. For fixed \(x,\Delta>0\),

\[
\boxed{F_{\mathrm{loc}}(d,e,x,\Delta)
=\Theta_{x,\Delta}\!\bigl(\min\{d,e\}^{1/3}\bigr)
\quad\text{as }\min\{d,e\}\to\infty.}
\tag{8}
\]

The upper bound follows by applying (7) to the local information operator and multiplying by the established canonical finite-contrast coefficient \(\kappa(\Delta)\). For the lower bound, each background and local observable admits infinitesimal local Gibbs perturbations for which

\[
\frac{V(\rho\Vert\sigma_t)}{D(\rho\Vert\sigma_t)}
\longrightarrow 2\frac{V_\rho(A)}{W_\rho(A)}.
\]

This changes neither dimension and fits every fixed positive contrast allowance. Thus \(F_{\mathrm{loc}}\ge2R_{d,e}(x)\), proving the lower order. If both Gibbs interactions are required to satisfy the same norm budget, first introduce arbitrarily small strict slack in the background resource and then take the perturbation limit.

These are growth orders for an optimization allowing the bath Hamiltonian to vary with the budgets. They are not statements about a single fixed Hamiltonian or about baths with an independently fixed energy range. Exact coefficients and a complete joint resource frontier remain unresolved.

## 5. Verification scope

The root agent independently checked the shared-partition-function cancellation and the bound above. The accompanying `check_locality.py` evaluates (1) on its small dense-matrix examples, including a nearly uniform bath where the bath factor is smaller than the local observable factor. This is an internal check of the calculations, not external verification or a substitute for the proof.
