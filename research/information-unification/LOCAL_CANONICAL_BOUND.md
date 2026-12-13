# A BMV-free proof of the exact local physical coefficient

13 December 2026. Research direction: Willy Nilsson. Mathematical work,
implementation and internal review: ChatGPT research agents.

## Result and formal status

Let $\rho,\sigma$ be faithful, normalized density matrices of any finite
size. Define

$$
L=\log\rho-\log\sigma,\qquad
D=\operatorname{Tr}\rho L,\qquad
V=\operatorname{Tr}\rho L^2-D^2,
$$

and the actual canonical quadratic form and centered variance

$$
\mathcal K_\rho(A)=\int_0^1
\operatorname{Tr}\rho^{1-s}A\rho^sA\,ds,
\qquad W=\mathcal K_\rho(L-DI).
$$

Assume

$$
\operatorname{osc}(\log\rho)\le B,\qquad
\operatorname{osc}(L)\le\delta,
\qquad B,\delta\ge0,
$$

and put

$$
q(B,\delta)=\delta e^{B+\delta},\qquad
c(B)=\begin{cases}2\tanh(B/2)/B,&B>0,\\1,&B=0.\end{cases}
$$

**Theorem 1.** If $q(B,\delta)<1$, then

$$
\boxed{(1-q(B,\delta))(W+D^2)\le2D,}
\tag{1}
$$

and consequently

$$
\boxed{c(B)(1-q(B,\delta))V\le2D.}
\tag{2}
$$

Every hypothesis and the full actual-matrix conclusion in (1) and (2) are
Lean formalized in `LocalCanonical.lean`. The proof uses the Euclidean
operator norm; its constants have no dependence on matrix dimension.
It does not assume a BMV representation, any derivative identity equating
canonical and ordinary variance, or a target-equivalent matrix inequality.

The explicit finite-$\delta$ estimate is deliberately coarse. Its purpose
is to establish the exact limit at a fixed background width $B$.

**Theorem 2.** For every $B>0$, the optimal uniform local coefficient is

$$
\boxed{\frac{2}{c(B)}=\frac{B}{\tanh(B/2)}.}
\tag{3}
$$

The precise quantified statement is as follows. Every number strictly
above (3) bounds $V/D$ for all faithful normalized pairs in all finite
dimensions on some positive contrast neighborhood. Conversely, every
coefficient that works on any positive contrast neighborhood is at least
(3). The second assertion uses the previously verified actual complex
qubit witnesses. This complete two-sided statement is the theorem
`LocalCanonical.exact_local_coefficient`.

The upper estimate and its limiting value $2$ also hold at $B=0$.
The named two-sided sharpness theorem in this module is stated for $B>0$.

## 1. The actual derivative and curvature

For arbitrary complex matrices $H,E$, the verified Duhamel formula is

$$
\frac{d}{dt}e^{H+tE}
=\int_0^1 e^{(1-s)(H+tE)}E e^{s(H+tE)}\,ds.
\tag{4}
$$

The proof starts from the exact difference identity

$$
e^K-e^H=\int_0^1 e^{(1-s)H}(K-H)e^{sK}\,ds,
\tag{5}
$$

obtained by differentiating $e^{(1-s)H}e^{sK}$. A continuous extension
of the factored difference quotient proves (4), without a commutation
assumption. Cyclicity of trace gives, for $f(t)=\operatorname{Tr}e^{H+tE}$,

$$
f'(t)=\operatorname{Tr}e^{H+tE}E.
\tag{6}
$$

For Hermitian $H,E$, differentiating (6) and identifying matrix real powers
with exponentials of the logarithm gives

$$
f''(t)=\mathcal K_{e^{H+tE}}(E).
\tag{7}
$$

This is the canonical quadratic form. It is not replaced by
$\operatorname{Tr}e^{H+tE}E^2$ in the noncommuting case. The verified
centering identity for normalized states is

$$
\mathcal K_\rho(L)=W+D^2.
\tag{8}
$$

A direct fundamental-theorem-of-calculus calculation, applied to
$(1-t)f'(t)+f(t)$, yields the actual second-order remainder

$$
f(1)-f(0)-f'(0)=\int_0^1(1-t)\mathcal K_{e^{H+tE}}(E)\,dt.
\tag{9}
$$

## 2. Monotonicity in the positive matrix argument

For positive definite $A\le B$ and Hermitian $E$,

$$
\mathcal K_A(E)\le\mathcal K_B(E).
\tag{10}
$$

For $s\in[0,1]$, operator monotonicity of fractional powers gives both
$A^s\le B^s$ and $A^{1-s}\le B^{1-s}$. The trace sandwich
$\operatorname{Tr}X E Y E$ is increasing in either positive matrix factor:
for example $EYE$ is positive semidefinite, so increasing $X$ increases
its trace product with $EYE$. Increase the two factors separately and
integrate. This step does not multiply two Loewner inequalities.

The same actual matrix integral is homogeneous:

$$
\mathcal K_{e^{H+aI}}(E)=e^a\mathcal K_{e^H}(E).
\tag{11}
$$

In Lean, (10) uses Mathlib's verified `CFC.rpow_le_rpow`, together with
an independently proved actual trace-product positivity calculation.
Equation (11) follows from scalar shifts of the matrix exponential and
its integral representation.

## 3. An operator-norm neighborhood preserves curvature

Suppose $H,K$ are Hermitian, $H,K\le MI$, and
$\|K-H\|_{\mathrm{op}}\le\delta$. By (5),

$$
\begin{aligned}
\|e^K-e^H\|_{\mathrm{op}}
&\le\int_0^1
\|e^{(1-s)H}\|_{\mathrm{op}}\,
\|K-H\|_{\mathrm{op}}\,
\|e^{sK}\|_{\mathrm{op}}\,ds\\
&\le\delta e^M.
\end{aligned}
\tag{12}
$$

The estimate $\|e^{sH}\|_{\mathrm{op}}\le e^{sM}$ follows from the
actual spectral functional calculus for the single Hermitian matrix $H$.
It does not use operator monotonicity of the exponential.

Now assume $0\le H\le BI$, $E=E^*$, and
$\|E\|_{\mathrm{op}}\le\delta$. For $t\in[0,1]$, the matrices $H$ and
$H+tE$ have the common upper bound $(B+\delta)I$. Hence

$$
\|e^{H+tE}-e^H\|_{\mathrm{op}}\le q(B,\delta).
\tag{13}
$$

Since $e^H\ge I$, the selfadjoint norm-to-order bound implies

$$
e^{H+tE}\ge e^H-qI\ge(1-q)e^H.
\tag{14}
$$

For $q<1$, combine (10), (11), and (14):

$$
\mathcal K_{e^{H+tE}}(E)\ge
(1-q)\mathcal K_{e^H}(E).
\tag{15}
$$

Integrating (15) in (9) gives

$$
f(1)-f(0)-f'(0)\ge
\frac{1-q}{2}\mathcal K_{e^H}(E).
\tag{16}
$$

## 4. Normalization and sharpness

Choose a scalar $a$ with
$aI\le\log\rho\le(a+B)I$, and set

$$
H=\log\rho-aI,\qquad E=\log\sigma-\log\rho=-L.
$$

Normalization of the two states implies that any spectral interval
containing $L$ also contains zero. Therefore its width bound gives
$\|L\|_{\mathrm{op}}\le\delta$. This uses the already verified
`Oscillation.log_contrast_interval_contains_zero`, which follows from
actual quantum relative-entropy nonnegativity and state expectations.

The endpoint traces in (9) are equal:

$$
f(1)=f(0)=e^{-a},\qquad f'(0)=-e^{-a}D.
$$

Furthermore, by (8) and (11),

$$
\mathcal K_{e^H}(E)=e^{-a}(W+D^2).
$$

The common factor $e^{-a}>0$ cancels in (16), proving (1). The previously
verified exact coherence comparison $c(B)V\le W$, and the nonnegativity
of $(1-q)D^2$, prove (2).

Thus an explicit valid uniform coefficient is

$$
K_{\mathrm{local}}(B,\delta)=
\frac{2}{c(B)(1-\delta e^{B+\delta})},
\qquad \delta e^{B+\delta}<1.
\tag{17}
$$

At fixed $B$, this tends to $2/c(B)$ as $\delta\to0$. The verified
continuity argument makes the neighborhood quantifier uniform over every
matrix size. The existing complex qubit family has the limiting ratio
$B/\tanh(B/2)$ and is admissible in arbitrarily small positive contrast
neighborhoods. Together these prove Theorem 2.

## 5. What this closes and what remains

| Statement | Status |
|---|---|
| Actual matrix Duhamel derivative and canonical second derivative | Lean verified in `TraceExponential.lean` |
| Actual canonical centering identity | Lean verified in `TraceExponential.lean` |
| Positive-matrix monotonicity and homogeneity of the canonical form | Lean verified in `LocalCanonical.lean` |
| Operator-norm exponential perturbation estimate | Lean verified in `LocalCanonical.lean` |
| Actual normalized-state inequalities (1) and (2) | Lean verified in `LocalCanonical.lean` |
| Exact uniform local coefficient for $B>0$ | Lean verified in `LocalCanonical.lean`, using the prior actual-state lower witnesses |
| Sharp finite-contrast canonical bound $W\le\kappa(\delta)D-D^2$ | Existing written proof uses BMV; its full matrix chain remains unformalized |

The new local proof does not establish the last row. In particular, its
factor $\delta e^{B+\delta}$ depends on the background width. That is
sufficient for the fixed-$B$ local limit, but does not replace the sharper
finite-contrast BMV coefficient.

The BMV-free proof is a new route within this research package, built from
standard matrix calculus, Loewner--Heinz monotonicity and the package's
verified coherence comparison. No claim is made here that the generic
calculus or monotonicity results are new in the literature.

## Sources and internal review

The formal operator-monotonicity input is Mathlib's
[`ContinuousFunctionalCalculus/Rpow/Order.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Order.lean).
The executable dependency is the exact Mathlib revision in this
repository's `lake-manifest.json`, not an unpinned remote version.
The Duhamel identity, trace identities, norm estimates, normalization
bridge and local coefficient theorem are proved in the two new modules.

For the separate finite-contrast positive-measure route, see H. R. Stahl,
*Proof of the BMV conjecture*, Acta Mathematica **211** (2013), 255--290,
[DOI](https://doi.org/10.1007/s11511-013-0104-z),
[author preprint](https://arxiv.org/abs/1107.4875).

A different ChatGPT research agent independently checked the argument's
order, norm, normalization and centering steps, and inspected the actual
state theorem statements and proofs. This was an internal mathematical
review, not external human review or a second compilation audit.
