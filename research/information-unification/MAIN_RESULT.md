# Physical contrast, quantum fluctuations, and the missing spectral resource

13 December 2026. Research directed by Willy Nilsson. Mathematical development and internal checking by ChatGPT. This is a research note with complete written proofs of the statements below. It is not a claim of independent human review or established priority. Any accompanying Lean certificate has only its explicitly stated scope.

## 1. Main statement

Let $\rho,\sigma>0$ be density matrices on the same finite-dimensional Hilbert space. All logarithms are natural. Put

$$
 L=\log\rho-\log\sigma,\qquad d=\operatorname{Tr}\rho L,
 \qquad V=\operatorname{Tr}\rho(L-dI)^2.
$$

Here $d=D(\rho\Vert\sigma)$ and $V=V(\rho\Vert\sigma)$ are relative entropy and its ordinary quantum information variance. Define the two different spectral resources

$$
 \Delta=\operatorname{osc}(L),\qquad
 B=\operatorname{osc}(\log\rho)
   =\log\frac{\lambda_{\max}(\rho)}{\lambda_{\min}(\rho)}.
$$

The first is the contrast between the hypotheses. The second measures the spectral imbalance of the first state $\rho$, in whose expectation the variance is computed. For Gibbs states $\rho=e^{-\beta H}/Z_H$, $\sigma=e^{-\beta K}/Z_K$, these are $|\beta|\operatorname{osc}(H-K)$ and $|\beta|\operatorname{osc}(H)$, respectively. A bounded perturbation does not bound the background Hamiltonian.

For $t>0$, set

$$
 \kappa(t)=\frac{t^2}{t-1+e^{-t}},\qquad
 c(t)=\frac{2\tanh(t/2)}{t},
 \qquad \kappa(0)=2,\quad c(0)=1.
$$

**Theorem 1 (variance bound with the background spectrum).** Every such pair satisfies

$$
 \boxed{\quad
 V\ \le\ \min\left\{
 \frac{\kappa(\Delta)d-d^2}{c(B)},\quad
 \kappa(B+\Delta)d-d^2\right\}.
 \quad}
 \tag{1}
$$

In both terms one can replace $\Delta$ by the smaller number
$M=\lambda_{\max}(L)\ge0$. If the states commute, one can replace $c(B)$ by one. The bound is dimension independent. It is not asserted to be the exact finite-$(B,\Delta,d)$ feasible boundary.

An exact refinement identifies what enters when the states do not commute. With $A=L-dI$, define the canonical, or Kubo–Mori, variance

$$
 W=\int_0^1\operatorname{Tr}(\rho^t A\rho^{1-t}A)\,dt
$$

and the averaged skew information

$$
 Q=V-W=\int_0^1
 \bigl(\operatorname{Tr}\rho A^2-
       \operatorname{Tr}\rho^t A\rho^{1-t}A\bigr)\,dt\ge0.
$$

Then

$$
 \boxed{\quad c(B)V\le W\le\kappa(M)d-d^2,
 \qquad V\le\kappa(M)d-d^2+Q.\quad}
 \tag{2}
$$

The canonical variance and its skew-information deficit are established quantities. The proposed contribution is the explicit finite-contrast information bound, its background-spectrum repair, and the exact family below showing why that extra resource is needed. The spectral representation and covariance machinery used to prove it are prior mathematics.

## 2. Why a contrast-only replacement fails

**Theorem 2 (bounded-contrast qubit family).** Fix $a>0$. For every $b>a$, let

$$
 s_b=a/b,\quad c_b=\sqrt{1-s_b^2},\quad r_b=\tanh(b/2),
 \qquad
 \rho_b^{\pm}=\tfrac12\bigl(I+r_b(c_b Z\pm s_b X)\bigr),
 \tag{3}
$$

where $X,Z$ are Pauli matrices. These are faithful two-level Gibbs states. They obey exactly

$$
 \log\rho_b^+-\log\rho_b^-=aX,
 \qquad \Delta=2a,\qquad B=b,
 \tag{4}
$$

$$
 d_b=\frac{r_b a^2}{b},\qquad
 V_b=a^2-d_b^2,
 \tag{5}
$$

$$
 W_b=a^2\left[(1-r_b^2)s_b^2+
                    \frac{2r_b}{b}c_b^2\right],
 \tag{6}
$$

and, for every $u\in[0,1]$,

$$
 \operatorname{Tr}( (\rho_b^+)^u(\rho_b^-)^{1-u})
 =1-\frac{a^2}{b^2}\left(1-
       \frac{\cosh((2u-1)b/2)}{\cosh(b/2)}\right).
 \tag{7}
$$

Consequently their quantum Chernoff coefficient is

$$
 q_b=1-\frac{a^2}{b^2}(1-\operatorname{sech}(b/2)).
 \tag{8}
$$

With $a$ held fixed and $b\to\infty$,

$$
 d_b\sim a^2/b\to0,\quad V_b\to a^2,
 \quad W_b\sim2a^2/b\to0,
 \quad -\log q_b\sim a^2/b^2.
 \tag{9}
$$

There is therefore no finite function $K(\Delta)$ such that
$V(\rho\Vert\sigma)\le K(\Delta)D(\rho\Vert\sigma)$
for every faithful pair with bounded $\operatorname{osc}(\log\rho-\log\sigma)$. In fact, for every fixed positive contrast the ordinary variance approaches its maximum possible value $\Delta^2/4$ while relative entropy tends to zero. The same statement is false for classical distributions.

The Hamiltonians can be chosen at inverse temperature one as

$$
 H_b^{\pm}=-\frac b2(c_b Z\pm s_bX).
$$

They have $\operatorname{osc}(H_b^+-H_b^-)=2a$, while each background Hamiltonian has width $b$. Their difference is fixed in norm. Their common field grows. This is the resource distinction in operational form.

## 3. Complete scalar argument

**Lemma 3 (normalized bounded likelihood).** Suppose a real random variable $U$ satisfies
$\mathbb E e^{-U}=1$, $\mathbb E U=d$, and $U\le M$ almost surely for some $M\ge0$. Then

$$
 \mathbb E U^2\le\kappa(M)d,
 \qquad \operatorname{Var}(U)\le\kappa(M)d-d^2.
 \tag{10}
$$

Finite support suffices for the classical applications; bounded support suffices for the BMV application. If $M=0$, the normalization and $U\le0$ force $U=0$ almost surely, so the claim is immediate.

For $M>0$, Taylor's formula with integral remainder gives, for every real $u$,

$$
 e^{-u}-1+u=u^2\int_0^1(1-t)e^{-tu}\,dt.
 \tag{11}
$$

If $u\le M$, the integral is at least

$$
 \int_0^1(1-t)e^{-tM}\,dt
 =\frac{M-1+e^{-M}}{M^2}=\frac1{\kappa(M)}.
$$

Taking expectations and using the normalization proves (10). The same integral shows that $\kappa$ is increasing. For a classical likelihood $U=\log(P/Q)$, the normalization is automatic. If its range has width at most $\Delta$, normalization puts zero between its extrema, so $U\le\Delta$, yielding the commuting version of (1).

**Sharpness of the classical linear coefficient.** For fixed $\Delta>0$, take a two-point likelihood law under $P$ with masses $1-p,p$ and values

$$
 m_p=\log(1-p+pe^{-\Delta}),\qquad m_p+\Delta.
$$

It has exact width $\Delta$, and $\mathbb E_P e^{-U}=1$. Defining $Q(i)=P(i)e^{-U(i)}$ gives positive normalized distributions. As $p\downarrow0$,

$$
 d_p=p(\Delta-1+e^{-\Delta})+O(p^2),\quad
 \mathbb E_P U^2=p\Delta^2+O(p^2),
$$

so both $\mathbb E U^2/d$ and $\operatorname{Var}(U)/d$ tend to $\kappa(\Delta)$. Hence no smaller universal linear coefficient works. This is a standard scalar functional-domination argument; no priority is claimed for Lemma 3 or the general technique.

## 4. Proof of the quantum bound

### 4.1 Classicalizing the canonical variance

Stahl's theorem supplies a positive measure $\mu$ supported on
$[m,M]=[\lambda_{\min}L,\lambda_{\max}L]$ such that

$$
 Z(t)=\operatorname{Tr}\exp(\log\sigma+tL)
      =\int e^{tu}\,d\mu(u),\qquad t\ge0.
 \tag{12}
$$

To see the support conversion explicitly, write $K=MI-L\ge0$, use the BMV representation for $\operatorname{Tr}e^{\log\sigma-tK}$ supported on $[0,M-m]$, multiply by $e^{tM}$, and send the integration variable $v$ to $u=M-v$. This is the same prior representation used in the existing Chernoff manuscript and in Rey-Bellet's Lemma 4.7.

The endpoint identities are $Z(0)=Z(1)=1$. Thus
$dP(u)=e^u d\mu(u)$ is a probability law and
$\mathbb E_Pe^{-U}=1$. Its mean is

$$
 \mathbb E_PU=Z'(1)=\operatorname{Tr}\rho L=d.
$$

The Duhamel derivative formula gives

$$
 Z''(1)=\int_0^1\operatorname{Tr}(\rho^t L\rho^{1-t}L)\,dt,
$$

so its variance is exactly $W=Z''(1)-d^2$. Apply Lemma 3 to obtain
$W\le\kappa(M)d-d^2$.

For completeness, normalization of the two states implies $m\le0\le M$. If $m>0$, monotonicity of the trace exponential in the Loewner order would give
$\operatorname{Tr}e^{\log\sigma+L}>\operatorname{Tr}e^{\log\sigma}$, contradicting both traces being one. The case $M<0$ is analogous. Thus $M\le\Delta$.

### 4.2 Comparing ordinary and canonical variance

Diagonalize $\rho=\sum_i p_i|i\rangle\langle i|$, and keep $A=L-dI$. Then

$$
 V=\sum_{ij}\frac{p_i+p_j}{2}|A_{ij}|^2,
 \quad W=\sum_{ij}\ell(p_i,p_j)|A_{ij}|^2,
 \tag{13}
$$

where $\ell(x,y)=(x-y)/(\log x-\log y)$, with $\ell(x,x)=x$, is the logarithmic mean. For $z=|\log(x/y)|/2$,

$$
 \frac{\ell(x,y)}{(x+y)/2}=\frac{\tanh z}{z}.
 \tag{14}
$$

The right side is decreasing for $z\ge0$: its derivative has the sign of
$z\operatorname{sech}^2z-\tanh z$, which is negative for $z>0$ because
$\sinh z\cosh z>z$. Since $|\log(p_i/p_j)|\le B$, every term in (13) obeys

$$
 c(B)\frac{p_i+p_j}{2}\le\ell(p_i,p_j)\le\frac{p_i+p_j}{2}.
$$

Therefore $c(B)V\le W\le V$. Combining with Section 4.1 proves the first bound of (1) and all of (2); Section 6.1 proves the second bound of (1). If the states commute, $A$ is diagonal in the same basis as $\rho$, and $W=V$.

The factor $c(B)$ in the covariance comparison itself is best possible: take a state with spectral log range $B$ and an observable supported only on an off-diagonal matrix entry connecting its largest and smallest eigenvalues. All nonzero terms then have equality in the lower comparison.

### 4.3 Local sharpness and the necessary cost of background imbalance

As $\Delta\downarrow0$, $\kappa(\Delta)=2+O(\Delta)$, so the linear coefficient in (1) approaches

$$
 \frac{2}{c(B)}=B\coth(B/2).
 \tag{15}
$$

This coefficient is locally sharp at each fixed $B=b>0$. In the qubit family (3), take $a\downarrow0$, keeping $b$ fixed. By (5),

$$
 \frac{V_b}{d_b}
 =\frac b{r_b}-\frac{r_ba^2}{b}
 \longrightarrow b\coth(b/2).
$$

Thus a uniform coefficient smaller than (15) cannot hold in an arbitrarily small-contrast neighbourhood for states with the specified background spectrum. At fixed positive $a$ and $b\to\infty$, the same family has $V_b/d_b\sim b$, showing that at least linear dependence on background spectral width is unavoidable. These are the precise sharpness claims; joint global sharpness of (1) is not claimed.

More formally, for every fixed $B>0$,

$$
 \lim_{\delta\downarrow0}\ \sup\left\{
 \frac{V(\rho\Vert\sigma)}{D(\rho\Vert\sigma)}:
 \begin{gathered}
 D(\rho\Vert\sigma)>0,\quad
 \operatorname{osc}(\log\rho)\le B,\\
 \operatorname{osc}(\log\rho-\log\sigma)\le\delta
 \end{gathered}
 \right\}=B\coth(B/2).
 \tag{15a}
$$

The supremum permits arbitrary finite dimension. The upper bound follows from (1), the monotonicity of $1/c(B)$, and $\kappa(\delta)\to2$. The qubit construction with $b=B$ and $a=\delta/2$ proves the matching lower limit. At $B=0$, the result has limiting value two: $\rho$ is maximally mixed, every pair commutes, and an arbitrarily small diagonal perturbation of a two-level $\sigma$ supplies the lower limit.

There is now a separate, fully formalized proof of (15a) for $B>0$ that
avoids BMV. For $\delta e^{B+\delta}<1$, the actual matrix trace-exponential
remainder and canonical comparison give

$$
\bigl(1-\delta e^{B+\delta}\bigr)(W+D^2)\le2D,
\qquad
V\le\frac{2D}{c(B)(1-\delta e^{B+\delta})}.
$$

This estimate is weaker than (1) at finite contrast, but its coefficient
has the same limit. `LocalCanonical.exact_local_coefficient` combines
this uniform upper bound with the actual qubit lower witnesses. The
[complete direct proof](LOCAL_CANONICAL_BOUND.md) identifies every matrix
derivative and uses the Euclidean operator norm, so its neighborhood is
uniform over all dimensions. `LocalEndpoint.exact_local_coefficient_nonnegative`
also closes the two-sided $B=0$ endpoint with actual maximally mixed
qubits. The [endpoint proof](LOCAL_ENDPOINT.md) uses
$\log\cosh a\le a^2/2$ and verifies the piecewise closed form of the
optimal coefficient for every $B\ge0$.

There is a second exact regime. Write $F(B,\delta)$ for the supremum in (15a), before taking its limit. For every fixed $\delta>0$,

$$
 \boxed{\quad\lim_{B\to\infty}\frac{F(B,\delta)}B=1.\quad}
 \tag{15b}
$$

For the upper bound, the second term of (1), proved in Section 6.1, gives
$F(B,\delta)\le\kappa(B+\delta)$, and
$\kappa(B+\delta)/B\to1$. For the lower bound take $b=B$ and
$a=\delta/2$ in (3). Its exact ratio is
$B/\tanh(B/2)-\tanh(B/2)\delta^2/(4B)$, whose ratio to $B$ tends to one.
Thus (15a) and (15b) give the exact optimal growth in both the small-contrast and large-background regimes. They do not determine the full finite-parameter frontier.

## 5. Proof of the explicit family

Every unit vector $n$ satisfies $(n\cdot\boldsymbol\sigma)^2=I$. For the Bloch radius $r_b=\tanh(b/2)$, its density matrix has eigenvalues
$1-\varepsilon_b,\varepsilon_b$, where
$\varepsilon_b=(1+e^b)^{-1}$, and logarithm

$$
 \log\rho_b^\pm=\alpha_b I+\tfrac b2(c_bZ\pm s_bX)
$$

for a common scalar $\alpha_b$. Subtraction gives (4). Since
$\operatorname{Tr}\rho_b^+X=r_bs_b$ and $X^2=I$, the mean and variance are (5).

Relative to the eigenbasis of $\rho_b^+$, the component of $aX$ parallel to its Bloch axis has amplitude $as_b$, while the perpendicular component has amplitude $ac_b$. The diagonal variance is $a^2s_b^2(1-r_b^2)$. The off-diagonal part of the canonical variance is the ordinary off-diagonal contribution $a^2c_b^2$ multiplied by $c(b)=2r_b/b$. This proves (6).

The squared overlaps between matching eigenvectors of the two states equal $c_b^2$, and between opposite eigenvectors equal $s_b^2$. Expanding the trace powers in their eigenbases gives

$$
 Q_u=c_b^2+s_b^2\left[(1-\varepsilon_b)^u\varepsilon_b^{1-u}
                      +\varepsilon_b^u(1-\varepsilon_b)^{1-u}\right],
$$

which is (7). The hyperbolic cosine is minimized at $u=1/2$, proving (8). Elementary limits give (9).

The associated Nussbaum–Szkoła log-likelihood law under the first hypothesis has values $0,+b,-b$, with probabilities

$$
 1-a^2/b^2,\quad (a^2/b^2)(1-\varepsilon_b),\quad
 (a^2/b^2)\varepsilon_b.
 \tag{16}
$$

Its support grows even though the spectrum of the matrix logarithm difference stays fixed at $\{-a,+a\}$. Its mean is $d$ and its variance is $V$; its raw second moment is $V+d^2=\operatorname{Tr}\rho L^2$. Higher raw moments of (16) are **modular/Petz likelihood moments**, not generally $\operatorname{Tr}\rho L^k$. The raw-moment identities hold at orders one and two and need not at higher orders.

## 6. Channel-capacity consequence

Use the two states (3) as the outputs of a binary classical-to-quantum channel. They have equal entropy and are exchanged by conjugation by $Z$. The unique capacity-achieving input distribution is uniform: for prior $p$, the average Bloch length is

$$
 r_b\sqrt{c_b^2+(2p-1)^2s_b^2},
$$

which is uniquely minimized at $p=1/2$; the qubit entropy strictly decreases with that length. With

$$
 \delta_b=\frac{1-r_bc_b}{2},\qquad
 z_b=\tfrac12\log\frac{1-\delta_b}{\delta_b},
$$

its Holevo capacity and capacity information variance are exactly

$$
 C_b=h(\delta_b)-h(\varepsilon_b),
 \tag{17}
$$

$$
 V_b^{\rm ch}=(1-r_b^2)(b/2-z_bc_b)^2+z_b^2s_b^2,
 \tag{18}
$$

where $h(t)=-t\log t-(1-t)\log(1-t)$. The capacity here is the ordinary asymptotic classical capacity of this memoryless classical-to-quantum channel, allowing collective output measurements. The information variance is the standard second-order channel quantity at its unique optimal input. No uniform second-order coding theorem over the varying parameter $b$ is asserted.

For fixed $a>0$,

$$
 \delta_b\sim\frac{a^2}{4b^2},\qquad
 z_b=\log(2b/a)+o(1),
$$

$$
 C_b\sim\frac{a^2}{2b^2}\log b,\qquad
 V_b^{\rm ch}\sim\frac{a^2}{b^2}(\log b)^2,\qquad
 \frac{V_b^{\rm ch}}{C_b}\sim2\log b\longrightarrow\infty.
 \tag{19}
$$

This happens with two input symbols, a two-dimensional quantum output, and a fixed pairwise Hamiltonian contrast $2a$.

For a classical channel whose strictly positive rows satisfy
$\operatorname{osc}\log(W_x/W_y)\le\Delta$ for every pair, normalization yields
$W_x(z)\le e^\Delta W_y(z)$ for every outcome. Therefore for every prior $p$ and output $q=\sum_xp_xW_x$, the joint information density
$i(x,z)=\log(W_x(z)/q(z))$ is at most $\Delta$. It obeys
$\mathbb E_{pW}e^{-i}=1$. Applying Lemma 3 proves

$$
 \operatorname{Var}_{pW}(i)\le\kappa(\Delta) I(p,W)-I(p,W)^2.
 \tag{20}
$$

At capacity, this gives $V_{\rm ch}/C\le\kappa(\Delta)-C$. Thus (19) is a qualitative separation under the **same pairwise logarithmic contrast definition**, rather than a comparison involving a growing alphabet. It is not a claim that the quantum channel transmits more information: both its capacity and absolute channel variance tend to zero.

There is also a direct ensemble version of the repaired bound. For an ensemble $p_x,\rho_x>0$, set $q=\sum_xp_x\rho_x$, $L_x=\log\rho_x-\log q$, and $I=\sum_xp_xD(\rho_x\Vert q)$. Suppose every $\operatorname{osc}(\log\rho_x)\le B$ and every $\lambda_{\max}(L_x)\le M$. For
$V_{\rm cq}=\sum_xp_x\operatorname{Tr}\rho_x(L_x-I)^2$,

$$
 V_{\rm cq}\le\min\left\{
 \frac{\kappa(M)I-I^2}{c(B)},\quad
 \kappa(B+M)I-I^2\right\}.
 \tag{21}
$$

For the first bound, mix the BMV endpoint laws of the individual rows. Their common exponential normalization gives a law of mean $I$, with canonical variance equal to the averaged within-row canonical variance plus the ordinary between-row variance of the row means. Lemma 3 bounds this total canonical variance. The within-row covariance comparisons use $c(B)$; the between-row variance is unchanged and also dominates $c(B)$ times itself. The second bound follows by mixing the row Nussbaum–Szkoła laws, as in Section 6.1.

**Corollary 4 (two-resource channel bound).** Suppose every output state has background width at most $B$ and every pair has contrast at most $\Delta$:

$$
 \operatorname{osc}(\log\rho_x)\le B,\qquad
 \operatorname{osc}(\log\rho_x-\log\rho_y)\le\Delta.
$$

Then every prior satisfies

$$
 \boxed{\quad V_{\rm cq}\le\min\left\{
 \frac{\kappa(\Delta)I-I^2}{c(B)},\quad
 \kappa(B+\Delta)I-I^2\right\}.\quad}
 \tag{22}
$$

In particular, at every capacity-achieving prior, the same minimum applies with
$I=C$ and $V_{\rm cq}=V_{\rm ch}$.

The essential bridge is operator concavity of the logarithm, not operator monotonicity of the exponential. Each normalized pair has zero between the extreme eigenvalues of its logarithm difference, so
$\log\rho_x-\log\rho_y\le\Delta I$. Operator concavity yields

$$
 \log q\ge\sum_y p_y\log\rho_y,
 \qquad
 L_x\le\sum_y p_y(\log\rho_x-\log\rho_y)
       \le(1-p_x)\Delta I\le\Delta I.
$$

Thus (21) applies with $M=\Delta$. One also obtains a row-dependent refinement from $M_x=(1-p_x)\Delta$ by applying Lemma 3 before averaging. A bound on the full spectral width of $L_x$ has not been used or asserted.

The local coefficient of (22) is also exact for channels. At any fixed $B>0$, take the supremum of $V_{\rm ch}/C$ over positive-capacity finite classical-to-quantum channels with the two resources bounded by $B$ and $\delta$. As $\delta\downarrow0$, that supremum tends to $B\coth(B/2)$. The upper bound is (22). For the binary qubit family, keep $b=B$ fixed and send $a\downarrow0$. Direct expansion of (17)–(18) gives

$$
 C_b=\frac{r_b a^2}{4b}+O(a^4),\qquad
 V_b^{\rm ch}=\frac{a^2}{4}+O(a^4),
$$

and hence $V_b^{\rm ch}/C_b\to b/r_b$. All channels in this matching family have the same finite background resource. At exactly $B=0$, every output is maximally mixed on the shared space and the capacity is zero, so the positive-capacity channel supremum is empty; the statement about channels is for $B>0$, with coefficient tending to two as $B\downarrow0$.

For completeness, the positive-capacity channel supremum has the same large-background limit as (15b): for fixed allowed contrast $\Delta>0$, its ratio to $B$ tends to one. The second bound of (22) gives the upper limit. For each fixed $B>0$, the weak-contrast binary qubit channels above lie within the allowed contrast bound and approach ratio $B\coth(B/2)$, giving the matching lower limit as $B\to\infty$. This statement permits contrast **at most** $\Delta$; it does not assert an extremum at contrast exactly $\Delta$.

These channel sharpness statements now have complete Lean proofs in
`LocalChannel`, `LocalChannelQubit` and `ChannelLimits`. The actual-channel
upper proof uses a separate BMV-free finite-neighborhood estimate; its
coefficient tends to $B/\tanh(B/2)$. The lower proof identifies the actual
qubit averages, matrix logarithms, ordinary variances and globally optimal
priors. The same formal witnesses establish the large-background lower
bound, and the zero-background degeneracy is proved separately. The
[channel formalization note](CHANNEL_FORMAL_COMPLETION.md) gives the exact
finite-neighborhood hypothesis and quantified endpoints. This does not
change the written-only status of the sharper finite-contrast BMV branch.

### 6.1 A common resource also controls all positive Petz likelihood moments

The same distinction extends beyond variance. For $R>0$ and $t>0$, define

$$
 A_t(R)=t+\frac{e^{tR}-1-tR}{R-1+e^{-R}},\qquad
 A_t(0)=t+t^2.
$$

If a normalized likelihood law has $U\le R$, its exponential moment satisfies

$$
 \mathbb E e^{tU}\le1+A_t(R)\mathbb E U.
 \tag{23}
$$

Indeed, Taylor's integral formula gives

$$
 \frac{e^{tu}-1-tu}{e^{-u}-1+u}
 =t^2\frac{\int_0^1(1-s)e^{tsu}\,ds}
            {\int_0^1(1-s)e^{-su}\,ds}
 \le\frac{e^{tR}-1-tR}{e^{-R}-1+R}
$$

for every $u\le R$, with the quotient at zero interpreted by continuity. The numerator integral increases with $u$, and the denominator decreases. Integrate and use $\mathbb E e^{-U}=1$. The rare two-point laws in Section 3 show that the coefficient of $\mathbb E U$ in (23) is sharp as that mean tends to zero.

For a faithful quantum pair, diagonalize $\rho$ and $\sigma$ with eigenvalues $p_i,q_j$. The Nussbaum–Szkoła pair has probabilities
$P_{ij}=p_i|\langle i,j\rangle|^2$ and
$Q_{ij}=q_j|\langle i,j\rangle|^2$. On nonzero overlap atoms let $U_{ij}=\log(p_i/q_j)$. It has $\mathbb E_P U=d$, $\mathbb E_Pe^{-U}=1$, and
$\mathbb E_Pe^{tU}=\operatorname{Tr}\rho^{1+t}\sigma^{-t}$.

There is a useful support estimate using exactly the two resources above:

$$
 U_{ij}\le\lambda_{\max}(\log\rho)-\lambda_{\min}(\log\sigma)
 \le B+M.
$$

The last step follows from $\log\sigma=\log\rho-L\ge
(\lambda_{\min}(\log\rho)-M)I$. Hence, with $R=B+M$,

$$
 \boxed{\quad
 \operatorname{Tr}\rho^{1+t}\sigma^{-t}
 \le1+A_t(B+M)D(\rho\Vert\sigma),\qquad t>0.
 \quad}
 \tag{24}
$$

Applying Lemma 3 directly to the same law also gives
$V\le\kappa(B+M)d-d^2$. This may improve (1) at finite contrast; (1) has the sharper small-contrast coefficient. No comparison between the two bounds is asserted uniformly in all parameters.

For an ensemble with the pairwise contrast and background bounds of Corollary 4, every row has $M_x\le\Delta$. Applying (23) to the joint classicalized law yields

$$
 \sum_xp_x\operatorname{Tr}\rho_x^{1+t}q^{-t}
 \le1+A_t(B+\Delta)I,\qquad t>0.
 \tag{25}
$$

These are Petz moments. For $t>1$ their logarithms do not in general define divergences obeying data processing, and no operational coding interpretation is asserted for those orders.

By contrast, for the fixed-contrast family (3), (16) gives exactly

$$
 \operatorname{Tr}(\rho_b^+)^{1+t}(\rho_b^-)^{-t}
 =1-\frac{a^2}{b^2}+\frac{a^2}{b^2}
    \bigl[(1-\varepsilon_b)e^{tb}+\varepsilon_be^{-tb}\bigr]
 \sim\frac{a^2e^{tb}}{b^2}\longrightarrow\infty.
 \tag{26}
$$

Thus $D(\rho_b^+\Vert\rho_b^-)\to0$, while for **every fixed order** $\alpha=1+t>1$, the Petz Rényi divergence diverges as

$$
 D_{1+t}(\rho_b^+\Vert\rho_b^-)
 =b-\frac2t\log b+\frac1t\log(a^2)+o(1).
 \tag{27}
$$

A bounded matrix-log contrast therefore controls neither variance relative to the mean nor the higher positive likelihood moments without a background spectral resource. This is compatible with the earlier all-orders Chernoff result, which concerns orders in $[0,1]$. The moment functions in (26) use orders above one.

## 7. Numerical diagnostics

`diagnostics/physical_resources.py` independently reconstructs random positive matrices, their matrix logarithms, the canonical variance from eigenbasis logarithmic means, and the resulting inequalities. Its deterministic run checked 560 pairs in dimensions 2 through 8, including the Petz bound at five orders above one, and 80 three-signal ensembles in dimensions 2, 3, 4 and 8. The smallest checked slack in each of the canonical bound, covariance comparison, both combined bounds, and the channel bound was positive. It also checked the exact qubit formulas, direct trace-power overlaps at seven orders, and the channel formulas against reconstructed matrices. The maximum relative residual in the qubit scalar/matrix identities was about $1.09\times10^{-9}$.

For the near-boundary family, direct matrix reconstruction is restricted to $b\le20$, where double precision resolves the small eigenvalue. The larger-$b$ table uses the explicit scalar formulas, and extremely small exponential terms can round to zero. Those entries illustrate proved limits; they are not positivity certificates. Numerical checks do not prove the inequalities or establish novelty.

For contrast $\Delta=2$, the classical coefficient is $\kappa(2)\approx3.5231883$. The quantum binary channel already has $V_{\rm ch}/C\approx5.1961$ at $b=10$, and about $9.6826$ at $b=100$. The pair's ordinary information variance approaches one while its mean falls as $1/b$.

## 8. Literature relationship and remaining scientific claim

The following are primary sources, not claims that no others exist:

1. H. R. Stahl, *Proof of the BMV conjecture*, Acta Mathematica 211 (2013), 255–290, [arXiv:1107.4875](https://arxiv.org/abs/1107.4875). Its positive representing measure and support theorem supply (12). This note does not prove Stahl's theorem anew.
2. L. Rey-Bellet, *Quantum Robustness via Sandwiched Rényi Divergences*, [arXiv:2611.12738](https://arxiv.org/abs/2611.12738). The inspected 55-page primary PDF has the BMV representation in Lemma 4.7, canonical variance identification in Corollary 5.3, and kernel ordering in Theorem 5.3. Proposition 6.4 and Corollary 6.1 provide expectation-shift and Bernstein–Pinsker bounds using canonical variance. Those directions and observables differ from (1), but the same toolbox is already explicit there. This is especially close prior work and must accompany any novelty discussion.
3. I. Sason and S. Verdú, *f-Divergence Inequalities*, IEEE Transactions on Information Theory 62 (2016), [arXiv:1508.00335](https://arxiv.org/abs/1508.00335). The scalar proof is in the established functional-domination tradition. Lemma 3's elementary derivation is included for a self-contained argument, not as evidence of priority.
4. M. Scandi, H. J. D. Miller, J. Anders and M. Perarnau-Llobet, *Quantum work statistics close to equilibrium*, Physical Review Research 2, 023377 (2020), [arXiv:1911.04306](https://arxiv.org/abs/1911.04306). Coherence corrections to fluctuation–dissipation relations, averaged skew information, and non-Gaussian work cumulants are already established. The existence of those phenomena is not a new claim here.
5. K. Li, *Second-order asymptotics for quantum hypothesis testing*, Annals of Statistics 42 (2014), [arXiv:1208.1400](https://arxiv.org/abs/1208.1400), Lemma 3. This identifies the mean and variance of the Nussbaum–Szkoła law with relative entropy and quantum information variance. The distinction between that law and a projective measurement of $L$ is not new.
6. M. Tomamichel and V. Y. F. Tan, *Second-Order Asymptotics for the Classical Capacity of Image-Additive Quantum Channels*, Communications in Mathematical Physics 338 (2015), [arXiv:1308.6503](https://arxiv.org/abs/1308.6503). This provides the established operational role of the capacity dispersion in Section 6.
7. L. Schmitt, *Relative entropy representations via tracial joint spectral measures*, [arXiv:2609.12547](https://arxiv.org/abs/2609.12547), Proposition 6.5. Its tracial-joint variance is another classicalized variance below the ordinary quantum variance. Its measure is different from the BMV exponential-family law used here. That paper was checked as adjacent 2026 work; [the detailed comparison](PRIOR_ART_UPDATE.md) records its exact propositions and the direction of the variance inequality.
8. N. LaRacuente and G. Smith, *Information Fragility or Robustness Under Quantum Channels*, Communications in Mathematical Physics 407, 237 (2026), [DOI:10.1007/s00220-026-05754-7](https://doi.org/10.1007/s00220-026-05754-7). Theorem 1.2 gives unbounded mutual-information loss ratios under arbitrarily weak noise. This is adjacent information-fragility work: its ratio compares information before and after a noise channel, whereas the ratio here is ordinary relative-entropy variance divided by relative entropy under a fixed log-contrast constraint. Broad claims that quantum information can be extremely fragile therefore belong to established work.
9. J. Lambert and E. S. Sørensen, *From Classical to Quantum Information Geometry: A Guide for Physicists*, New Journal of Physics 25, 081201 (2023), [arXiv:2302.13515v3](https://arxiv.org/abs/2302.13515v3), [DOI:10.1088/1367-2630/aceb14](https://doi.org/10.1088/1367-2630/aceb14), Appendix B.1, equations (B2)/(B4). The local hyperbolic-tangent factor follows from their established qubit variance formulas; its verification here is not a priority claim.

The targeted literature search did not locate the exact combination of (1), the contrast-preserving family (3), and the channel consequence (19)–(20). This is not a priority determination. The construction uses familiar qubit geometry; the repair follows from established scalar and quantum methods. The defensible research candidate is the precise two-resource formulation, the finite-contrast inequality with locally sharp spectral penalty, and the explicit failure of a contrast-only information-fluctuation principle. Assessing publication significance requires a more complete prior-art review and expert reading.

The theorem does not establish a new fundamental law of nature, a new operational capacity definition, or a uniform finite-blocklength coding result. It gives a concrete testable boundary for a proposed unification: ordinary information variance cannot be controlled by mean information and perturbation size alone in the quantum setting. Canonical variance obeys the classical normalization rule; the ordinary variance additionally depends on coherence and background spectral imbalance.
