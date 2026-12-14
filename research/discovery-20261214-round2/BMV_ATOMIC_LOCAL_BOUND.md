# Local susceptibility floors and the cubic resource law

14 December 2026. Research direction: Willy Nilsson. Mathematical
development, computations, internal review and writing: ChatGPT.

This continues `da2cf4f5294d46948ff0f97b85774cf6db5e8913` in
`WillyNilsson/information-fluctuations`. These are written arguments, not
new Lean certificates. The BMV representation and its atomic component
are established results of Stahl. The RMS covariance comparison was
derived in the preceding continuation. Their combination below, together
with the explicit examples in `agent-locality/`, gives sharp growth orders
for a precisely specified local-resource optimization. Literature priority
has not been established.

## 1. Resource model and result

Let S and E be finite-dimensional systems, with `dim S=d`. Let

\[
H=I_S\otimes H_E+U,\qquad \beta>0,\qquad \beta\|U\|\le x,
\qquad \rho=e^{-\beta H}/Z_H.
\]

The operator U includes all fields and interactions touching S. The
environment Hamiltonian and its dimension are otherwise unrestricted.
For a nonconstant Hermitian local observable `A=A_S tensor I_E`, define

\[
\begin{split}
a&=\operatorname{osc}(A_S),\quad
v_0=\frac1d\operatorname{Tr}_S(A_S-\operatorname{Tr}_S(A_S)I_S/d)^2,\\
V&=\operatorname{Tr}\rho(A-\langle A\rangle)^2,\\
W&=\int_0^1\operatorname{Tr}\rho^s(A-\langle A\rangle)
                 \rho^{1-s}(A-\langle A\rangle)\,ds,\\
T&=\operatorname{Tr}\rho[\log\rho,A]^*[\log\rho,A],\qquad r=V/W.
\end{split}
\]

Here W is the canonical covariance, equivalently the Hessian of the
log-partition function in the A direction. All these quantities are
unchanged by adding a scalar to A, except its irrelevant mean.

**Theorem.** In this model,

\[
\boxed{W\ge e^{-2x}v_0,\qquad T\le x^2a^2,}
\tag{1}
\]

and

\[
\boxed{r^3-r\le\frac{T}{4W}
 \le \chi(A)x^2e^{2x},\qquad
 \chi(A)=\frac{a^2}{4v_0}.}
\tag{2}
\]

The spectral shape factor satisfies `1<=chi(A)<=d/2`. If R(k) is the
unique real root at least one of `R^3-R=k`, then

\[
\boxed{\frac VW\le R(\chi(A)x^2e^{2x})
 \le 1+[\chi(A)x^2e^{2x}]^{1/3}
 \le1+[(d/2)x^2e^{2x}]^{1/3}.}
\tag{3}
\]

The coefficient is independent of the bath dimension and of its energy
range. It improves the previous bound obtained by first lower-bounding
ordinary variance and then estimating RMS frequency. Keeping the canonical
variance floor until the final comparison changes the square-root
dimension dependence to a cube root.

## 2. The atomic component of the BMV measure

Stahl's Theorem 2 gives the BMV measure for
`Tr exp(C-tB)` as a positive density plus positive atoms. In a basis where
B is diagonal and C is diagonal within each degenerate eigenspace of B,
the atoms are `exp(C_jj)` at the corresponding eigenvalues of B.
Consequently, for the distinct spectral projections `P_a` of a general
Hermitian A, the normalized measure representing

\[
\frac{\operatorname{Tr}e^{-\beta H+tA}}{Z_H}
 =\int e^{tu}\,d\nu(u)
\tag{4}
\]

has an atom at each eigenvalue a of mass

\[
\nu(\{a\})=
\frac{\operatorname{Tr}_{P_a\mathcal H}
       e^{-\beta(P_aHP_a)|_{P_a\mathcal H}}}{Z_H}.
\tag{5}
\]

For the inequalities below, an atomic lower bound would suffice. The
equality follows from the explicit measure formula, with the remaining
part absolutely continuous. To apply the usual positive-semidefinite-B
statement to arbitrary A, replace B by `lambda_max(A)I-A` and shift the
representing variable; the compact support also permits evaluation and
differentiation for every real t.

The total mass of nu is one. Differentiating (4) at zero gives

\[
\mathbb E_\nu u=\langle A\rangle_\rho,
\qquad \operatorname{Var}_\nu(u)=W.
\tag{6}
\]

The second identity follows by the trace-exponential derivative. It is
canonical variance, not ordinary projective variance.

## 3. Locality protects those atoms

Write `P_a=P_a^S tensor I_E`, and let `m_a=rank P_a^S`. On its range,

\[
P_aHP_a=I_{P_a^S}\otimes H_E+P_aUP_a,
\qquad \|P_aUP_a\|\le\|U\|.
\]

Eigenvalue comparison, or monotonicity of the **trace** exponential, gives

\[
\operatorname{Tr}_{P_a\mathcal H}e^{-\beta P_aHP_a}
\ge e^{-x}m_a Z_E,
\qquad Z_H\le e^x d Z_E.
\]

Thus (5) implies

\[
\boxed{\nu(\{a\})\ge e^{-2x}\frac{m_a}{d}.}
\tag{7}
\]

No operator monotonicity of the exponential is used. Combining the
positive atomic component with (6), and writing `mu=<A>_rho`, proves

\[
W\ge e^{-2x}\sum_a\frac{m_a}{d}(a-\mu)^2
 =e^{-2x}[v_0+(\operatorname{Tr}_S A_S/d-\mu)^2]
 \ge e^{-2x}v_0.
\tag{8}
\]

This proof supplies a susceptibility floor even when the ordinary Gibbs
matrix has arbitrarily small eigenvalues caused by remote bath energies.

## 4. The cubic comparison

Since A commutes with the bath Hamiltonian,

\[
[\log\rho,A]=-\beta[U,A].
\]

Subtracting the midpoint of the spectral interval of A gives
`||A-midpoint(A)I||=a/2`. Therefore

\[
\|[\log\rho,A]\|\le\beta\|U\|a\le xa,
\qquad T\le x^2a^2.
\tag{9}
\]

The preceding round's spectral Jensen argument states

\[
W\ge c(\sqrt{T/V})V,
\qquad c(z)=\frac{2\tanh(z/2)}z.
\tag{10}
\]

For `y>=0`, `sinh y>=y` implies

\[
y^2\coth^2y=y^2+y^2/\sinh^2y\le1+y^2.
\]

Hence `1/c(z)<=sqrt(1+z^2/4)`. From (10),

\[
r^2\le1+\frac{T}{4V}
 =1+\frac{T}{4rW},
\]

which proves `r^3-r<=T/(4W)`. Equations (8) and (9) give (2).
The map `r->r^3-r` is strictly increasing on `[1,infinity)`, and
`(1+k^(1/3))^3-(1+k^(1/3))>=k`, proving (3).

Finally, the uniform spectral variance is at most `a^2/4` by the elementary
bounded-variable variance inequality. It is at least `a^2/(2d)`, since
the two extreme eigenvalues alone have squared deviations from any center
summing to at least `a^2/2`. This proves the claimed range of chi.

## 5. Spectral rarity, rather than dimension alone

The shape factor provides useful distinctions:

| Observable spectrum | chi(A) |
|---|---:|
| Equal multiplicities at +1 and -1 | 1 |
| Rank-k projection in dimension d | d^2/[4k(d-k)] |
| Rank-one projection, d large | asymptotic to d/4 |
| One +1, one -1, all other eigenvalues zero | d/2 |

Thus a balanced local Pauli observable has a coefficient independent of
the size of its local Hilbert space, provided the total interaction
touching its support stays bounded. A rare spectral outcome can cost a
factor of order `d^(1/3)`. This is a more precise statement than an
undifferentiated dimension penalty.

The phrase "local" refers to the tensor-factor model in Section 1. A
many-site Pauli operator can have large support, and controlling every
interaction touching that support is a substantive assumption.

### A second bottleneck: the environment's thermal concentration

Retaining the common partition-function ratio in the same proof gives a
further bound. If `e=dim E` and `tau_E=exp(-beta H_E)/Z_E`, define
`eta_E=e ||tau_E||_infinity`, between one and e. Then

\[
\boxed{r^3-r\le x^2e^{2x}\min\{\chi(A),\eta_E\}.}
\tag{10a}
\]

For completeness, put `q=Z_E/Z_H`. The atomic argument before its last
partition estimate gives `W>=d v_0 e^(-x) q`. Weyl's eigenvalue bound gives
`||rho||_infinity<=e^x ||tau_E||_infinity q`. The Hilbert-Schmidt
commutator estimate, centered at the uniform local mean, is

\[
T\le4x^2\|A-\operatorname{Tr}_S(A_S)I/d\|_{\rm HS}^2
          \|\rho\|_\infty
 =4x^2 e d v_0\|\rho\|_\infty.
\]

The ratio `T/(4W)` cancels q and yields the eta_E term in (10a).
The other term is (2). Thus a fixed bath dimension bounds the ratio
independently of local dimension. A maximally mixed uncoupled bath also
has `eta_E=1`, irrespective of its dimension.

The explicit exchange family uses both local and bath dimensions of the
same order and a thermally concentrated bath. With local and bath
dimension bounds d and e, respectively, the matching joint law is

\[
R_{d,e}(x)=\Theta_x(\min\{d,e\}^{1/3})
\quad\text{as }\min\{d,e\}\to\infty.
\tag{10b}
\]

Both dimension bounds are "at most", allowing the lower construction to
use the smaller dimension on both sides. The same joint dimension law
holds for the local information frontier at fixed positive contrast.
See `agent-locality/BATH_RESOURCE_COROLLARY.md` for the separate statement,
interpretation, and checks.

## 6. Matching growth laws

Define `R_d(x)` as the supremum of `V/W` in Section 1 over local dimensions
at most d, all finite baths, all admissible Hamiltonians and nonconstant
local observables. The explicit bath constructions in
`agent-locality/` imply the following sharp growth orders.

### Fixed interaction budget, growing local dimension

For every fixed `x>0`,

\[
\boxed{R_d(x)=\Theta_x(d^{1/3})\quad(d\to\infty).}
\tag{11}
\]

The upper bound follows from (3). For the lower bound, take local and bath
dimensions `m+1`, inverse temperature one, coupling norm `g=x`, a local
rank-one projection, and a bath gap `E=(g^2m)^(1/3)`. The explicitly
diagonalized exchange construction gives

\[
\frac VW\sim\frac13(g^2m)^{1/3}.
\tag{12}
\]

Its normalized low-energy population supplies a canonical variance of
order `1/m`, while virtual transitions supply ordinary variance of order
`m^(-2/3)`. This proves necessity of the dimension exponent; it does not
claim the exact optimal coefficient.

### Fixed local dimension, increasing interaction budget

For every fixed `d>=2`,

\[
\boxed{\lim_{x\to\infty}\frac{\log R_d(x)}x=\frac23.}
\tag{13}
\]

The upper bound in (3) has that exponential rate. A local qubit and one
bath qubit already give

\[
\frac VW\sim\frac{e^{-1/3}}3
x^{1/3}e^{2x/3}.
\tag{14}
\]

In that construction the local diagonal gap h and exchange amplitude g
obey `h=sqrt(4x^2+1)-1`, `g^2=h/2`, and the bath gap is
`E=(g^2 exp h)^(1/3)`. The interaction norm is exactly x. The upper bound
has a factor `x^(2/3)`, so the polynomial prefactor remains unresolved.

The optimization permits the bath Hamiltonian to vary with x. Equation
(13) is not an assertion that a single fixed Hamiltonian has exponential
growth of V/W when cooled. Likewise, (11) allows the bath gap and bath
dimension to vary with d. Uniform restrictions on all bath energy scales,
interaction geometry or interaction body size would define different
resource problems.

## 7. Transfer to the original information frontier

Let `F_loc(d,x,Delta)` be the supremum of the ordinary information ratio
`V(rho||sigma)/D(rho||sigma)` over the same backgrounds, local dimension
at most d, and Gibbs pairs

\[
\rho=e^{-\beta H}/Z_H,\qquad
\sigma=e^{-\beta(H+P_S\otimes I_E)}/Z_{H+P},
\quad \beta\operatorname{osc}(P_S)\le\Delta,
\]

with `D>0`. There is no global background spectral-width constraint.
The resource x controls the original H; the perturbed Hamiltonian is not
additionally required to have its touching-interaction norm bounded by x.

The information operator `L=beta P+scalar` is local. Applying (3) to L
and the source's canonical finite-contrast information bound gives

\[
V(\rho\Vert\sigma)
\le R((d/2)x^2e^{2x})
    [\kappa(\Delta)D-D^2],
\qquad
F_{\rm loc}\le\kappa(\Delta)R((d/2)x^2e^{2x}).
\tag{15}
\]

For the matching lower orders, fix any local observable A in a background
and set `sigma_s=exp(-beta H-sA)/Z_s`. Standard trace-exponential Taylor
expansion gives

\[
D(\rho\Vert\sigma_s)=\tfrac12s^2W(A)+O(s^3),
\qquad
V(\rho\Vert\sigma_s)=s^2V(A).
\]

Consequently `V(rho||sigma_s)/D(rho||sigma_s)->2V(A)/W(A)` as s tends to
zero. Every fixed positive contrast bound admits these small local
perturbations, so `F_loc>=2R_d(x)`. In particular, for fixed `x,Delta>0`,

\[
\boxed{F_{\rm loc}(d,x,\Delta)=\Theta_{x,\Delta}(d^{1/3}),}
\tag{16}
\]

and for fixed `d>=2,Delta>0`,

\[
\boxed{\lim_{x\to\infty}
 \frac{\log F_{\rm loc}(d,x,\Delta)}x=\frac23.}
\tag{17}
\]

The limits concern the resource envelope, not every admissible state pair.
These are sharp growth exponents. The exact finite-resource local
frontier, optimal prefactors, and the answer with additional restrictions
on the bath remain open.

## 8. Sources and review boundary

- H. R. Stahl, *Proof of the BMV conjecture*, Acta Mathematica 211 (2013),
  255-290, DOI 10.1007/s11511-013-0104-z;
  https://arxiv.org/abs/1107.4875 . Theorem 2, Eq. (1.12), gives the
  positive atomic component. Lemma 1 handles degeneracies explicitly.
- A. Eremenko, *Herbert Stahl's proof of the BMV conjecture* (2014),
  https://www.math.purdue.edu/~eremenko/dvi/bmv2.pdf . Proposition 1 and
  the positivity proof give a useful independent exposition.
- The preceding continuation's `agent-mechanism/MECHANISM_CONNECTIONS.md`
  derives the RMS comparison used in (10), and the source manuscript
  supplies the canonical information envelope used in (15).
- The explicit lower constructions and exact finite two-qubit
  counterexample are derived in this continuation's `agent-locality/`.

The local susceptibility floor is a short consequence of established BMV
structure. Strong-convexity and local covariance bounds also occur in
quantum Hamiltonian-learning literature. No claim is made to have
introduced that general research direction. The proposed contribution
here is the resource-sensitive cubic comparison and its matching
dimension/exponential growth orders in the stated arbitrary-bath model.
The primary-source search is bounded and does not establish priority.
