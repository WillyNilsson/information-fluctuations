# Finite-copy testing in the bounded-contrast qubit family

13 December 2026. Mathematical development and writing by ChatGPT under Willy
Nilsson's direction. The finite-copy testing comparison and its observation-scale
limit are now formalized in `TensorTesting.lean` and `FiniteSample.lean` for
actual complex tensor-product states and the infimum over all binary quantum
effects. The proof constructs the optimal pure-state effect and proves the
mixed-state comparison. The additional moment, Poisson and asymptotic-Chernoff
interpretations below retain their separately stated written-proof scope.

## The question this calculation resolves

A relative-entropy variance can remain large while the relative entropy tends
to zero. Does this merely reflect an unhelpful definition, or does the same
family have an identifiable statistical scale? We calculate its optimal
equal-prior testing error. This gives an operational interpretation of the
family without treating a fixed-state asymptotic approximation as uniform over
changing states.

The pure-state discrimination formula and its local asymptotic limit are
established results. The contribution proposed here is their explicit
connection with a family having fixed Hamiltonian contrast, diverging
background spectral spread, and a nonvanishing relative-entropy variance.
Priority for this combination has not been established.

## 1. States and exact finite-copy error bounds

Fix a positive real number a. For B>a put

$$
 s_B=a/B,\quad c_B=\sqrt{1-s_B^2},\quad
 \epsilon_B=\frac{1}{1+e^B},\quad r_B=1-2\epsilon_B.
$$

Let X and Z be the usual Pauli matrices, and define the two faithful qubit
states

$$
 \rho_{B,\pm}=\frac{I+r_B(c_B Z\pm s_B X)}2.
$$

Their large-eigenvalue projectors are

$$
 P_{B,\pm}=\frac{I+c_B Z\pm s_B X}{2},
 \qquad \rho_{B,\pm}=(1-\epsilon_B)P_{B,\pm}
                         +\epsilon_B(I-P_{B,\pm}).
$$

The squared overlap is

$$
 \operatorname{Tr}(P_{B,+}P_{B,-})=c_B^2=1-a^2/B^2.
$$

For n independent copies of one of these two preparations, let

$$
 e_{n,B}=\frac12-\frac14
 \|\rho_{B,+}^{\otimes n}-\rho_{B,-}^{\otimes n}\|_1
$$

be the minimum average error with equal prior probabilities, allowing a joint
measurement of all copies. Put

$$
 e^{\rm pure}_{n,B}
 =\frac{1-\sqrt{1-(1-a^2/B^2)^n}}2,
 \qquad \delta_{n,B}=1-(1-\epsilon_B)^n.
$$

**Proposition 1.** For every integer n≥1 and B>a,

$$
 0\le e_{n,B}-e^{\rm pure}_{n,B}
       \le\delta_{n,B}\le n\epsilon_B\le n e^{-B}.
 \tag{1}
$$

**Proof.** The formula for the two pure states is the Helstrom formula: the
trace norm of the difference of two rank-one projectors is twice the square
root of one minus their squared overlap. Tensoring raises that overlap to n.
The depolarizing map $A\mapsto r_B A+(1-r_B)\operatorname{Tr}(A)I/2$
takes each projector to the corresponding mixed state. Trace-norm
contractivity of this same map, applied independently to every copy, gives
the lower inequality. In the spectral decomposition of
$\rho_{B,\pm}^{\otimes n}$, the pure tensor projector has weight
$(1-\epsilon_B)^n$; all other terms have orthogonal support. Consequently

$$
 \|\rho_{B,\pm}^{\otimes n}-P_{B,\pm}^{\otimes n}\|_1
       =2\delta_{n,B}.
$$

The triangle inequality in the Helstrom expression bounds the error
difference by $(2\delta_{n,B}+2\delta_{n,B})/4$. The final two
inequalities follow from Bernoulli's inequality and
$\epsilon_B\le e^{-B}$. ∎

## 2. A precise sample scale

**Corollary 2.** Suppose $B\to\infty$ and the integer sample sizes satisfy
$n_B/B^2\to\tau\in[0,\infty)$. Then

$$
 \lim_{B\to\infty}e_{n_B,B}
       =\frac{1-\sqrt{1-e^{-\tau a^2}}}{2}.
 \tag{2}
$$

Indeed $n_Be^{-B}\to0$, and
$(1-a^2/B^2)^{n_B}\to e^{-\tau a^2}$. Equation (1) finishes the
proof. For $\tau=0$ the limit is 1/2. For every finite positive
$\tau$ it is strictly between zero and 1/2. Thus a fixed nontrivial
testing error requires order $B^2/a^2$ copies in this family.

For example, the pure-state threshold for average error at most a fixed
$\eta\in(0,1/2)$ is

$$
 n\ge \frac{\log(4\eta(1-\eta))}{\log(1-a^2/B^2)}.
$$

It is a necessary condition for the mixed states as well. Equation (1)
supplies the explicit additional error of at most $ne^{-B}$.

The exact one-copy Petz Chernoff coefficient of the mixed states is

$$
 Q_B=1-\frac{a^2}{B^2}\bigl(1-\operatorname{sech}(B/2)\bigr).
$$

The standard quantum Chernoff finite-copy bound
$e_{n,B}\le Q_B^n/2$ also proves $e_{n_B,B}\to0$ whenever
$n_B/B^2\to\infty$, without needing $n_Be^{-B}\to0$.

## 3. Why the variance stays large

For this pair the log difference is the bounded operator

$$
 L_B=\log\rho_{B,+}-\log\rho_{B,-}=aX,
 \qquad \operatorname{osc}(L_B)=2a.
$$

Its relative entropy and relative-entropy variance are

$$
 D_B=\frac{a^2}{B}\tanh(B/2),\qquad
 V_B=a^2-D_B^2.
$$

The auxiliary Nussbaum–Szkoła information law has exactly three values:

| Information value | Probability under the first preparation's auxiliary law |
|---|---:|
| $+B$ | $\frac{a^2}{B^2}(1-\epsilon_B)$ |
| $0$ | $1-\frac{a^2}{B^2}$ |
| $-B$ | $\frac{a^2}{B^2}\epsilon_B$ |

This is an auxiliary spectral construction, not the outcome law of a common
measurement that preserves the full quantum statistical experiment. Its
mean is $D_B$ and its variance is $V_B$, with raw second moment
$V_B+D_B^2$; its exponential moments give the Petz
Rényi overlaps. Its support is $\{-B,0,+B\}$, even though the
operator $L_B$ itself has spectrum $\{-a,+a\}$. Confusing those
two spectra would incorrectly predict a classical bounded-likelihood law.

For every positive integer k,

$$
 \mathbb E Z_B^k=
 \begin{cases}
 a^2 B^{k-2},& k\text{ even},\\
 a^2 B^{k-2}\tanh(B/2),& k\text{ odd}.
 \end{cases}
$$

Every fixed raw moment of order k≥3 therefore diverges. The same leading
term holds for each fixed cumulant of order k≥3, since all products of at
least two nonzero raw moments in its cumulant polynomial are lower order
in B. These are cumulants of the auxiliary modular information law, or
equivalently of the Petz generating function. For k≥3 they must not be
identified with $\operatorname{Tr}\rho L_B^k$.

Under n independent copies, the count of positive auxiliary events tends
to $\operatorname{Poisson}(\tau a^2)$ when $n/B^2\to\tau$,
while negative events vanish in probability. The compound law is useful
for understanding the failure of uniform Gaussian approximations. It does
not replace the quantum experiment with a classical Poisson experiment;
the actual optimal error is the coherent pure-state limit in (2).

In particular, at positive finite $\tau$,
$n_BD_B\sim\tau a^2B\to\infty$ while the equal-prior testing
error tends to a strictly positive constant. This is a changing-state
limit and a symmetric testing criterion. It neither contradicts the
fixed-pair quantum Stein lemma nor identifies Stein's asymmetric exponent
with the symmetric error exponent. Even for a fixed pair those are
different operational questions.

## 4. Provenance and relation to existing results

The exact Helstrom formula, Nussbaum–Szkoła construction, quantum Chernoff
bound, and local pure-state testing limit are established ingredients.
Guţă and Kahn's 2006 qubit LAN paper already discusses the corresponding
pure-state local discrimination formula. Our use here is an explicit
finite-n bound tying that known mechanism to the bounded-log-contrast
family in `MAIN_RESULT.md`.

Relevant primary sources:

1. Guţă and Kahn, *Local asymptotic normality for qubit states* (2006),
   https://arxiv.org/abs/quant-ph/0512075.
2. Nussbaum and Szkoła, *The Chernoff lower bound for symmetric quantum
   hypothesis testing* (2009), https://arxiv.org/abs/quant-ph/0607216.
3. Audenaert et al., *Discriminating States: The Quantum Chernoff Bound*
   (2007), https://arxiv.org/abs/quant-ph/0610027.
4. Li, *Second-order asymptotics for quantum hypothesis testing* (2014),
   https://arxiv.org/abs/1208.1400. Its fixed-state scope must be preserved.
5. Fisher, *Gaussian–Poisson Local Asymptotic Equivalence at Quantum
   Rank-Changing Boundaries* (2026),
   https://airr.science/papers/ARR-2026-4APZSDFP5A84N9MG/.
   This is a related AI-screened manuscript, not independently established
   support for any step of the present proof. Its stated scope excludes
   reference spectra depending on sample size.

`diagnostics/finite_copy.py` checks (1) with tensor-product matrices,
checks the moment law independently, and records large-B error intervals.
These are numerical diagnostics, not proof certificates.
