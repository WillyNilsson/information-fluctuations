# The sharp small-information law from the third modular moment

14 December 2026. Research direction: Willy Nilsson. Mathematical
derivation, implementation and internal checking: ChatGPT.

## Status and contribution

This note resolves the fixed-contrast, bounded-double-commutator question
left in the first continuation's `MECHANISM_CONNECTIONS.md`.
It is a complete written derivation in finite dimension, not a new Lean
certificate or an external verification claim. It does **not** rely on
the source's dimensional reduction, its BMV interface, or the Falk–Bruch
inequality. It uses a standard spectral likelihood representation and
scalar Jensen's inequality.

The identity connecting the third spectral likelihood moment to a double
commutator is established quantum-work mathematics. An explicit matching
formula appears in Ma, Mitchell and Sela (2025), equation (3) and
Supplemental Section S-I. The new candidate contribution here is its use
in a moment-weighted exponential-remainder inequality, yielding the global
bound and the sharp small-information frontier below. Literature priority
for those consequences has not been established.

## 1. Statement

Let \(\rho,\sigma>0\) be normalized matrices in any finite dimension.
Use natural logarithms and write

\[
L=\log\rho-\log\sigma,\qquad
D=\operatorname{Tr}\rho L>0,\qquad
N=\operatorname{Tr}\rho L^2=V+D^2,
\]

\[
V=\operatorname{Tr}\rho(L-DI)^2,\qquad
M=\lambda_{\max}(L),\qquad
J=\operatorname{Tr}\rho[L,[-\log\rho,L]].
\tag{1}
\]

The scalar shifts used to center \(L\) do not change \(J\).
Normalization implies \(M>0\), and the spectral formula below gives
\(J\ge0\).

Put

\[
g(x)=x+e^{-x}-1,\qquad
h(x)=\int_0^1(1-s)e^{-sx}\,ds,
\qquad \kappa(x)=1/h(x).
\tag{2}
\]

Thus \(g(x)=x^2h(x)\), \(\kappa(x)=x^2/g(x)\) for \(x\ne0\), and
\(\kappa(0)=2\).

**Theorem 1 (global bound).** Every pair in (1) satisfies

\[
\boxed{N\le D\,\kappa\!\left(M+\frac{J}{2N}\right).}
\tag{3}
\]

In particular,

\[
\boxed{N^2\le(M+2)DN+\frac12JD,}
\tag{4}
\]

and therefore

\[
\boxed{
V\le
\frac{(M+2)D+\sqrt{(M+2)^2D^2+2JD}}{2}-D^2.
}
\tag{5}
\]

One may replace \(M\) by a contrast bound \(\Delta\), since normalization
puts zero between the extreme eigenvalues of \(L\), giving
\(M\le\operatorname{osc}(L)\le\Delta\).

For fixed \(\Delta>0\) and \(j\ge0\), define

\[
\mathcal S_{\Delta,j}(\varepsilon)
=\sup\left\{\frac V{\sqrt D}:
0<D\le\varepsilon,\quad
\operatorname{osc}(L)\le\Delta,\quad J\le j\right\},
\tag{6}
\]

where the supremum permits arbitrary finite dimension.

**Theorem 2 (sharp leading coefficient).**

\[
\boxed{\lim_{\varepsilon\downarrow0}
\mathcal S_{\Delta,j}(\varepsilon)=\sqrt{j/2}.}
\tag{7}
\]

For \(j>0\), two-dimensional states already approach this value when the
contrast is bounded above by \(\Delta\). The same limit holds if the
constraint is strengthened to \(\operatorname{osc}(L)=\Delta\) exactly;
three-dimensional states suffice for that statement.

Thus a fixed positive contrast does not increase the sharp leading
coefficient beyond the shrinking-contrast value. It affects finite-
information corrections, but not the coefficient of \(\sqrt D\).

## 2. A scalar moment-weighted remainder lemma

Let \(X\) have any finite-support probability law satisfying
\(\mathbb E e^{-X}=1\). Set

\[
d=\mathbb EX>0,\qquad n=\mathbb EX^2>0,\qquad m_3=\mathbb EX^3.
\]

Define the probability law \(d\nu=X^2dP/n\). Values with \(X=0\) have
zero mass under \(\nu\). The integral in (2) gives

\[
h'(x)=-\int_0^1s(1-s)e^{-sx}\,ds<0,
\qquad
h''(x)=\int_0^1s^2(1-s)e^{-sx}\,ds>0.
\]

So \(h\) is positive, decreasing and strictly convex on the entire real
line. Exponential normalization gives \(\mathbb Eg(X)=d\); therefore
Jensen's inequality gives

\[
\frac dn=\mathbb E_\nu h(X)
\ge h(\mathbb E_\nu X)=h(m_3/n).
\]

Equivalently,

\[
\boxed{n\le d\,\kappa(m_3/n).}
\tag{8}
\]

There is no sign assumption on \(m_3\). Monotonicity of \(\kappa\) holds
on the full real line because \(h\) is decreasing.

For later use, \(\kappa(z)\le z+2\) for \(z\ge0\). Multiplying by
\(g(z)>0\), this reduces to
\(z-2+(z+2)e^{-z}\ge0\); its value at zero is zero and its derivative is
\(1-(z+1)e^{-z}\ge0\). The case \(z=0\) follows by continuity.

One must not apply \(\kappa(z)\le z+2\) to arbitrary negative \(z\).
The proof below first replaces its argument by an explicitly nonnegative
upper bound.

## 3. The exact third-moment defect

Write spectral decompositions

\[
\rho=\sum_i p_i|i\rangle\langle i|,
\qquad \sigma=\sum_j q_j|j'\rangle\langle j'|.
\]

The standard Nussbaum–Szkoła law is

\[
P_{ij}=p_i|\langle i|j'\rangle|^2,
\qquad X_{ij}=\log p_i-\log q_j.
\tag{9}
\]

Its elementary identities are

\[
\mathbb E_Pe^{-X}=1,\qquad
\mathbb E_PX=D,\qquad \mathbb E_PX^2=N.
\tag{10}
\]

The third moment is not generally \(\operatorname{Tr}\rho L^3\).
Let \(H=\log\rho\) and \(K=\log\sigma\). Spectral expansion gives

\[
\mathbb E_PX^3
=\operatorname{Tr}\rho(H^3-3H^2K+3HK^2-K^3).
\]

Because \(\rho\) commutes with \(H\), cyclicity of trace gives

\[
\operatorname{Tr}\rho(H-K)^3
=\operatorname{Tr}\rho(H^3-3H^2K+2HK^2+KHK-K^3).
\]

Subtracting yields

\[
\mathbb E_PX^3-\operatorname{Tr}\rho L^3
=\operatorname{Tr}\rho(HK^2-KHK).
\tag{11}
\]

On the other hand, expanding the double commutator gives

\[
\begin{split}
J&=2\operatorname{Tr}\rho(HL^2-LHL)\\
 &=2\operatorname{Tr}\rho(HK^2-KHK).
\end{split}
\]

Thus the precise identity is

\[
\boxed{\mathbb E_PX^3=\operatorname{Tr}\rho L^3+J/2.}
\tag{12}
\]

Centering both quantities by their common mean \(D\) leaves the same
third-moment defect. Positivity is visible from

\[
J=\sum_{i,k}(p_i-p_k)(\log p_i-\log p_k)|L_{ik}|^2\ge0.
\tag{13}
\]

The factor \(1/2\) in (12), and the minus sign in \(-\log\rho\) in
(1), are essential.

## 4. Proof of the global bound and the sharp upper limit

Apply (8) to (9). Since \(L\le MI\), scalar functional calculus gives
\(L^3\le ML^2\); this remains valid on negative eigenvalues. Hence

\[
\frac{\mathbb E_PX^3}{N}
=\frac{\operatorname{Tr}\rho L^3}{N}+\frac{J}{2N}
\le M+\frac{J}{2N}.
\]

Monotonicity of \(\kappa\) proves (3). Its argument is nonnegative, so
the last assertion of Section 2 yields (4). Solving its quadratic inequality
for the positive number \(N\) proves (5).

If \(J=0\), the stronger bound (3) gives
\(V\le\kappa(M)D-D^2\), recovering the scalar finite-contrast coefficient.
The spectral formula (13) also shows that \(J=0\) forces
\([\rho,L]=0\) and hence \([\rho,\sigma]=0\).

Under \(M\le\Delta\), \(J\le j\), divide (5) by \(\sqrt D\):

\[
\frac V{\sqrt D}\le
\frac{(\Delta+2)\sqrt D+
\sqrt{(\Delta+2)^2D+2j}}2-D^{3/2}.
\tag{14}
\]

Dropping the last, nonpositive term and using \(D\le\varepsilon\) proves
the uniform bound

\[
\mathcal S_{\Delta,j}(\varepsilon)
\le\frac{(\Delta+2)\sqrt\varepsilon+
\sqrt{(\Delta+2)^2\varepsilon+2j}}2.
\tag{15}
\]

Its limit is \(\sqrt{j/2}\), including zero when \(j=0\).
This argument is uniform in finite dimension and does not assume any
bound on \(\operatorname{osc}(\log\rho)\).

## 5. Matching faithful states

### 5.1 Contrast bounded by a fixed positive allowance

For \(j>0\), use the source's isospectral qubit family. Let

\[
r_B=\tanh(B/2),\quad
a_B^2=\frac{j}{2B},\quad s_B=a_B/B,
\quad c_B=\sqrt{1-s_B^2},
\]

\[
\rho_B^{\pm}=\frac12[I+r_B(c_BZ\pm s_BX)].
\tag{16}
\]

For large \(B\), both states are faithful, and exactly

\[
L_B=a_BX,\quad
D_B=\frac{r_Ba_B^2}{B},\quad V_B=a_B^2-D_B^2,
\]

\[
J_B=2Br_Ba_B^2(1-a_B^2/B^2)<j.
\tag{17}
\]

Also \(\operatorname{osc}(L_B)=2a_B\to0\), so the contrast lies below
every fixed \(\Delta>0\) eventually. Since

\[
D_B\sim\frac{j}{2B^2},\qquad V_B\sim\frac{j}{2B},
\qquad V_B/\sqrt{D_B}\to\sqrt{j/2},
\]

this proves the lower limit in (7). For \(j=0\), the upper limit is zero
and nonnegative ratios already give the matching lower limit.

### 5.2 Exact positive contrast, still in fixed dimension

The preceding family has shrinking contrast. To impose the exact width
\(\Delta\), add one scalar level of negligible weight. For sufficiently
large \(B\), let

\[
\ell_B=\Delta-a_B>a_B,\qquad
w_B=D_B^2,\qquad
T_B=1-w_B+w_Be^{-\ell_B}.
\]

Define the normalized three-dimensional states

\[
\widehat\rho_B=(1-w_B)\rho_B^+\oplus w_B,
\]

\[
\widehat\sigma_B=
\frac{(1-w_B)\rho_B^-\oplus w_Be^{-\ell_B}}{T_B}.
\tag{18}
\]

They are faithful. Their logarithm difference is
\(L_B\oplus\ell_B+\log T_B I\), whose width is exactly
\(\ell_B-(-a_B)=\Delta\). The common scalar normalization shift does not
change either the variance or \(J\). Direct block calculations give

\[
\widehat D_B=(1-w_B)D_B+w_B\ell_B+\log T_B
=D_B+O(w_B),
\]

\[
\widehat V_B=(1-w_B)V_B
+w_B(1-w_B)(\ell_B-D_B)^2=V_B+O(w_B),
\]

\[
\widehat J_B=(1-w_B)J_B<j.
\tag{19}
\]

Because \(w_B=D_B^2=o(D_B)\), the same ratio limit holds. Thus even
requiring exact fixed positive contrast does not increase or decrease the
sharp coefficient.

At \(j=0\), use a commuting two-point law with probabilities \(p,1-p\)
and log-likelihood values \(\Delta-\delta_p,-\delta_p\), where
\(\delta_p=-\log(1-p+pe^{-\Delta})\). Exponential normalization holds
exactly, so it defines faithful commuting states with contrast \(\Delta\).
Then \(D=p\Delta-\delta_p\sim p g(\Delta)>0\) and
\(V=p(1-p)\Delta^2\), giving \(V/\sqrt D\to0\) as \(p\downarrow0\).
Thus the exact-contrast statement also includes this endpoint.

## 6. Quantum-work interpretation and established antecedents

Take a sudden change from \(H_0\) to \(H_1\), with initial Gibbs state
\(\rho=e^{-\beta H_0}/Z_0\) and comparison Gibbs state
\(\sigma=e^{-\beta H_1}/Z_1\). The two-projective-energy-measurement
law has outcomes \(W=E_j^1-E_i^0\) with probabilities
\(p_i|\langle i|j'\rangle|^2\). Since

\[
X=\beta(W-\Delta F),\qquad
L=\beta(H_1-H_0-\Delta F I),\qquad
\Delta F=-\beta^{-1}\log(Z_1/Z_0),
\]

this is exactly the law in (9). Exponential normalization is the Jarzynski
identity. The first two moments agree with the corresponding operator
moments, but their third moments differ by

\[
\frac{J}{2}
=\frac{\beta^3}{2}
\left\langle[H_1-H_0,[H_0,H_1-H_0]]\right\rangle_\rho.
\tag{20}
\]

Talkner, Lutz and Hänggi (2007), equations (3), (5) and (10), give the
work characteristic function, exponential identity and two-measurement
law. Ma, Mitchell and Sela (2025), equation (3) and the displayed third
correction immediately below it, state exactly this cubic commutator
correction for a sudden perturbation \(H_1-H_0=A N_S\). Their Supplemental
Section S-I gives its Zassenhaus derivation. Suomela et al. (2014) also
analyze commutator corrections at third and higher work moments in a
driven open-system setting.

The mathematical lesson here is specific: the resource controlling the
sharp small-information law is precisely the first mismatch between
ordinary operator moments and spectral likelihood moments. A scalar
inequality that uses that third moment supplies a sharper conclusion than
separately combining the canonical information bound and Falk–Bruch.

This is not a new fluctuation theorem, and the known third-moment identity
is not claimed as new. The sharp envelope (7) and its finite-information
precursors (3)–(5) are the candidate results requiring wider priority
review.

## 7. Failed and superseded routes

1. **Multiply two individually sharp comparisons.** Combining
   \(W\le\kappa(\Delta)D-D^2\) with Falk–Bruch gives the larger
   coefficient \(\sqrt{j\kappa(\Delta)}/2\). The two separate extremal
   mechanisms need not be simultaneously realizable. This was the gap
   left by the first continuation, now closed by (12) and (8).
2. **Optimize only exceptional qubits.** Large-background qubits and their
   diluted versions suggested \(\sqrt{j/2}\), but an extra commutator
   constraint does not inherit the source's dimension-reduction theorem.
   Qubit searches alone could not establish the universal result.
3. **Filter a trial state in the Gibbs variational principle.** A tangent
   metric computation suggested the same constant, but controlling the
   nonlinear entropy remainder uniformly without a spectral floor was
   unresolved. The direct moment argument makes that route unnecessary.
4. **Replace all modular moments by operator moments.** This would erase
   exactly the \(J/2\) term that resolves the problem. The equality at
   orders one and two must not be extended to order three.

## 8. Sources and verification record

- M. Nussbaum and A. Szkoła, *The Chernoff lower bound for symmetric quantum
  hypothesis testing*, Annals of Statistics **37**, 1040–1057 (2009),
  https://arxiv.org/abs/quant-ph/0607216,
  https://doi.org/10.1214/08-AOS593.
- P. Talkner, E. Lutz and P. Hänggi, *Fluctuation theorems: Work is not an
  observable*, Physical Review E **75**, 050102(R) (2007),
  https://doi.org/10.1103/PhysRevE.75.050102,
  author PDF https://www.physik.uni-augsburg.de/theo1/hanggi/Papers/460.pdf.
- Z. Ma, A. K. Mitchell and E. Sela, *Quantum Work Statistics across a
  Critical Point: Full Crossover from Sudden Quench to the Adiabatic Limit*,
  Physical Review Letters **135**, 130402 (2025),
  https://doi.org/10.1103/vn83-mt2v,
  primary preprint https://arxiv.org/pdf/2502.01601v2.
  Equation (3), its following display, and Supplemental Section S-I were
  inspected for the exact third-moment correction.
- S. Suomela, P. Solinas, J. P. Pekola, J. Ankerhold and T. Ala-Nissila,
  *Moments of work in the two-point measurement protocol for a driven open
  quantum system*, Physical Review B **90**, 094304 (2014),
  https://doi.org/10.1103/PhysRevB.90.094304,
  primary preprint https://arxiv.org/pdf/1404.0610.
- Source qubit formulas: source snapshot
  `82c81a5ae7fff7dee0ab80725f712930a6995d0c`,
  `research/information-unification/MAIN_RESULT.md`, and first-continuation
  `agent-mechanism/MECHANISM_CONNECTIONS.md`, Section 2.

The root and mechanism agents independently rederived the cubic identity,
checked the Jensen step on the entire real line, and verified the
eigenvalue inequality used in (3). They reported no concrete mathematical
gap. This is internal AI review.

`check_small_information_law.py` performs 90-digit diagnostics, with its
output in `small_information_diagnostics.json`. All 96 direct matrix cases
in dimensions 2, 3, 4 and 6 passed, including 16 commuting cases and nine
cases with a negative spectral likelihood third moment. The maximum
scaled error in the first three moment identities was less than
\(4.7\times10^{-89}\); the independent double-commutator formulas agreed
within \(2.1\times10^{-91}\). The Jensen, implicit and quadratic
inequalities passed in every case. A further 18 parameter choices checked
the qubit witnesses and their exact-contrast three-dimensional extensions.
These are reproducible finite diagnostics, not a universal proof
certificate or an external verification claim.
