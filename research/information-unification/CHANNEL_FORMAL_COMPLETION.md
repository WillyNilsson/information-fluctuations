# Sharp physical coefficients for actual quantum channels

Research direction: Willy Nilsson. Mathematical development, implementation,
formalization and writing: ChatGPT. Internal review is AI review.

The channel counterparts of the two sharp state limits now have complete
Lean proofs. The reference state is the actual output average, and the
lower witnesses have priors that attain the global Holevo capacity.

## 1. The finite local bound

Let $p_x\ge0$, $\sum_xp_x=1$, and let $\rho_x$ be faithful normalized
states on a common finite-dimensional space. Suppose

\[
\operatorname{osc}(\log\rho_x)\le B,\qquad
\operatorname{osc}(\log\rho_x-\log\rho_y)\le\Delta
\]

for every pair of rows. Set $\bar\rho=\sum_xp_x\rho_x$, and write $I$ and
$V$ for the information and ordinary information variance of the actual
classical-quantum state. In particular, $V$ includes variation in the row
means; it is not just the average of the within-row variances.

Define

\[
q=\Delta e^{B+\Delta},\qquad
\delta'=\Delta+q,\qquad
c(B)=\begin{cases}2\tanh(B/2)/B,&B>0,\\1,&B=0.\end{cases}
\]

Whenever $B,\Delta\ge0$ and $\delta'e^{B+\delta'}<1$, the formal theorem is

\[
V\le
\frac{2I}{c(B)(1-\delta'e^{B+\delta'})}-I^2.
\tag{1}
\]

The proof first derives a multiplicative matrix bound
$\rho_y\le(1+q)\rho_x$. It shifts each reference logarithm into $[0,B]$,
uses the actual noncommutative exponential difference estimate, and then
returns to the normalized matrices. Averaging, operator monotonicity of
the logarithm and the logarithmic Jensen inequality give the row-to-average
contrast interval $[-q,\Delta]$. The local canonical argument bounds each
row's uncentered second moment. Summing those moments and subtracting the
square of the full information gives (1).

This estimate is dimension independent and includes zero input weights.
Its explicit finite neighborhood is coarse; its limiting coefficient is sharp.
It uses no BMV representing-measure hypothesis.

## 2. Matching capacity-achieving qubits

For fixed $B>0$, set $r=\tanh(B/2)$ and use the equiprobable outputs

\[
\rho_\pm=\tfrac12\bigl(I+r(cZ\pm sX)\bigr),\qquad
c^2+s^2=1.
\]

Their individual log widths are exactly $B$, and their pairwise log
contrast width is $2B|s|$. Their actual average is
$\bar\rho=\tfrac12(I+rcZ)$. Lean proves the matrix logarithms, traces,
information and ordinary variance formulas, as well as global optimality
of the uniform input against every competing probability prior.

Put $c=1-h$ and $s=\sqrt{1-c^2}$, with $h\downarrow0$. At zero the two
outputs coincide. The formal derivative calculation gives

\[
I'(0)=\frac{Br}{2},\qquad V'(0)=\frac{B^2}{2},\qquad
\lim_{h\downarrow0}\frac{V(h)}{I(h)}=\frac{B}{\tanh(B/2)}.
\tag{2}
\]

Information is strictly positive for every sufficiently small positive $h$.
Consequently, for every positive contrast allowance and every proposed
coefficient smaller than $B/\tanh(B/2)$, there is an actual admissible
capacity-achieving binary qubit channel that violates that coefficient.
Together with (1), this proves the exact local coefficient both for
arbitrary priors and after restricting to capacity-achieving priors.

The quantified upper statement says that every strictly larger coefficient
works throughout some positive contrast neighborhood. It does not assert
that the limiting coefficient itself works on such a neighborhood.

At **exactly $B=0$**, all rows on the shared space are the same maximally
mixed state, so $I=V=0$. The positive-capacity channel class is empty.
The sharp nontrivial channel theorem therefore assumes $B>0$; its coefficient
tends to two as $B\downarrow0$. This differs from the state-pair endpoint,
where only the reference state is constrained to be maximally mixed.

## 3. Large backgrounds and fixed allowed contrast

For every fixed $\Delta>0$ and every $\varepsilon>0$, sufficiently large
$B$ satisfies both of the following statements:

- Every admissible finite ensemble obeys $V\le(1+\varepsilon)BI$.
- An actual faithful binary qubit channel with a globally optimal prior
  has $I>0$ and $V>(1-\varepsilon)BI$.

The upper statement follows from the actual all-scale channel bound
$V\le\kappa(B+\Delta)I-I^2$ and
$\kappa(x)\le x+2$ in the required range. One explicit sufficient threshold
is $B\ge\max\{2,(\Delta+2)/\varepsilon\}$. The lower statement follows
from (2), since $B/\tanh(B/2)\ge B$.

The resource condition is pairwise contrast **at most** $\Delta$. The
matching lower family may use a much smaller actual contrast. No exact-width
large-background asymptotic is inferred. The same witnesses also prove that
no coefficient depending only on the allowed contrast can bound $V/I$
uniformly over backgrounds, even at actual Holevo capacity.

## 4. Formal endpoints

All declarations have the namespace prefix `InformationUnification`.

| Module | Principal declarations |
| --- | --- |
| `LocalChannel` | `row_mixture_oscillation`, `information_variance_bound`, `local_coefficient_sufficient`, `zero_background_information` |
| `LocalChannelQubit` | `capacity_attained`, `actual_sharp_channel_witness`, `exact_local_channel_coefficient`, `exact_local_capacity_coefficient` |
| `ChannelLimits` | `resource_coefficient_uniform`, `asymptotically_sharp_resource_growth` |

The actual finite-contrast BMV refinement and the complete two-parameter
frontier reduction retain their separately documented formal status.
The hyperbolic factor in (2) is consistent with established qubit
information geometry; formalizing this channel theorem does not establish
priority for that factor. See the main manuscript's primary-source discussion.
