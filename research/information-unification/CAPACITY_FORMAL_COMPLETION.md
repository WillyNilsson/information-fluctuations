# Capacity proof completion: exact scope and verification

This note records the capacity results developed after the release at
`9c85e817994522f61e912f7466e802c373ce39f5`, including the subsequent
`QuantumClassical` and `CapacityJensen` extensions. It describes theorem
statements and their proof coverage; formal verification does not establish
a priority or novelty claim. Willy Nilsson supplied the research direction,
and ChatGPT developed the mathematics and Lean formalization.

The KL-cost weighting and the weak alphabet-count budgets originate in
Willy Nilsson's [Extremal information variance at fixed capacity](https://certxiv.org/abs/certxiv:2612.00076/extremal-information-variance-at-fixed-capacity),
certXiv:2612.00076, version 1. The source used for this development was the
earlier [pinned dispersion manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/67286c6ccd2b4d862d930031dc0391fc69f4bbc7/notes/dispersion.tex).
The present work builds on those budgets to control positive-order moments
and compare actual classical and quantum capacity-achieving constructions.

All logarithms are natural. The parameter `t` is one less than the associated
Rényi order. The quantity `M_t` is a likelihood moment, not a communication
rate. For a classical channel it is

\[
M_t=\sum_{x,y}p_xW(y\mid x)
       \left(\frac{W(y\mid x)}{q_y}\right)^t,
\qquad q_y=\sum_xp_xW(y\mid x).
\]

Unused output letters have zero joint probability. Equivalently, one can
set the ratio to zero there and keep the original alphabets, as the Lean
definitions do. A zero transition probability also contributes zero to
`M_t`.

The quantum quantity is the actual Petz moment
\(\sum_xp_x\operatorname{Tr}(\rho_x^{1+t}\sigma^{-t})\), with
\(\sigma=\sum_xp_x\rho_x\). The existing support theorems handle singular
averages and zero prior weights. Classical upper bounds for
capacity-achieving priors explicitly assume global maximization of the
defined mutual information
and derive the row-balance certificate. Every lower construction below
proves global optimality against all probability priors and computes its
actual classical or matrix moments.

## 1. Strictness of the finite classical envelope

For every finite stochastic channel and every globally capacity-achieving
prior of positive capacity `C`, including priors with zero weights and
channels with unused outputs, `CapacityStrict.capacity_envelope_of_optimizer_strict`
proves

\[
M_t<1+Cg_t(d),\qquad
g_t(d)=\frac{d^{1+t}-(1+t)d+t}{d\log d-d+1},
\quad d=\min(|X|,|Y|),\quad 0<t\le1.
\]

This closes strictness for the full fractional range, including the
order-two endpoint `t=1`. The proof establishes that the slope of the
supporting affine majorant is positive: a constant majorant would contradict
the different growth rates of the power remainder and the relative-entropy
cost. Combining that fact with a strictly deficient finite-channel cost
budget gives the strict inequality. `exists_fractional_gap` also gives a
quantitative gap certificate in terms of the unused cost budget and a
positive supporting slope.

`CapacityJensen.cost_mean_refinement_of_optimizer` proves the complete
intermediate chain

\[
M_t\le1+Cg_t(T/C)<1+Cg_t(d),\qquad0<t\le1,
\]

from actual global capacity maximization, with `C>0` and
`d=min(|X|,|Y|)`. The quantity

\[
T=\sum_{x,y}p_xW_{xy}\phi(R_{xy})
 =\sum_{x,y}p_xq_y\phi(R_{xy})R_{xy},
\qquad \phi(r)=r\log r-r+1,
\]

is identified in `costMoment_eq_charge_at_output`, even when some `q_y`
vanish. A zero transition with `q_y>0` retains its reference-cost
contribution `p_x*q_y*phi(0)` to `C`; it contributes zero to `T`.
The formal proof extends the supporting-line argument below one, derives
the removable center `g_t(1)=t*(1+t)` from the actual scalar functions, and
includes the order-two endpoint by continuity. Inactive inputs and unused
outputs are handled by exact restriction transport. The full scalar and
operator-concavity formulation in the manuscript remains a written proof;
the formal refinement follows directly from proved real Stieltjes
majorants and continuity.

## 2. Matching bounds as the alphabet or dimension increases

Write `A_t(d,C)` for the supremum of the classical moment among
capacity-achieving finite channels with both alphabets of size at most `d`,
and `Q_t(d,C)` for the corresponding quantum supremum with output dimension
at most `d`. The new theorems, combined with the previously proved universal
quantum upper bound, establish the matching leading constants

\[
A_t(d,C)\sim\frac{Cd^t}{\log d},\qquad
Q_t(d,C)\sim d^t\left(\frac C{\log d}\right)^{1-t}
\quad(d\to\infty),\qquad C>0,\quad0<t\le1.
\]

The formal exports state uniform eventual upper bounds and explicit
eventual lower constructions, rather than introducing a new supremum
definition solely to restate these consequences.

For the classical lower bound, `ClassicalErasure` constructs a genuine
erasure channel with `N` inputs, **`N+1` outputs**, success probability
`C/log N`, exact capacity `C`, and exact moment
`1-C/log N+(C/log N)*N^t`. The uniform input is globally optimal.
`ClassicalAsymptotics.eventual_classical_lower_bound_output_size` proves the
lower limit using **`N+1` in the normalization**. Thus taking `d=N+1`
supplies the formulation with both alphabet caps at most `d`; the extra
erasure symbol is accounted for. The companion
`eventual_classical_upper_bound_with_budget` is uniform over all actual
optimizers with `min(|X|,|Y|) <= d`.

For the quantum lower bound, `QuantumLower` constructs actual Fourier
pure-state ensembles from a spectrum with one large eigenvalue and `d-1`
equal small eigenvalues. An intermediate-value argument chooses the tail
mass to make the entropy exactly `C`. The proofs derive its asymptotic size
and identify both the exact Holevo capacity and the actual Petz moment.
`actual_capacity_and_profile` and `eventual_quantum_lower_bound` include the
global optimality certificate for the uniform input.

The lower constructions and their normalized lower limits are proved for
every `t>0`. The matching universal asymptotics above use **`0<t<=1`**, which
is the range of the upper theorems.

## 3. Sharp quantum excess at fixed dimension and small capacity

For every fixed integer dimension `d>=2`, the new results prove

\[
Q_t(d,C)-1\sim(d-1)^t
  \left(\frac C{\log(1/C)}\right)^{1-t}
\quad(C\downarrow0),\qquad0<t\le1.
\]

`SmallCapacity.finite_excess_bound` provides the finite probabilistic
estimate behind the upper bound. For a normalized finite likelihood law
with information `C` and second moment at most `d`, for `k>1`, `delta>0`,
and `0<t<=1`, it proves

\[
M_t-1\le Cg_t(e^k)
 +\left(\frac C{k-1}\right)^{1-t}
   \left(d-1+\delta+\frac C\delta+\frac C{k-1}\right)^t
 +\frac{tC}{(k-1)e^k}.
\]

The `d-1` is obtained by subtracting the unavoidable unit contribution
from the low-likelihood part of the second moment. The proof derives the
needed cost bound from
`phi(r) >= (sqrt(r)-1)^2`, then uses a head/tail decomposition and finite
Hölder inequalities. No asymptotic estimate is assumed in this step.

`QuantumSmallCapacity.eventual_quantum_upper_bound` transfers the estimate
to actual positive-semidefinite, trace-one quantum outputs. It allows
arbitrary normalized nonnegative priors and singular average states. This
upper theorem applies to all such ensembles of the specified information;
capacity optimality is not required. Its range is **`0<t<=1`**.

`QuantumSmallLower.eventual_quantum_lower_bound` supplies matching actual
Fourier ensembles. A separate entropy inversion on tail masses in `(0,1/2)`
works in every dimension at least two, including dimension two. The proof
derives

\[
\frac{p\log(1/C)}C\longrightarrow1
\]

from elementary entropy bounds, and then proves the normalized moment
excess has lower limit one. These ensembles have exact capacity `C`, and
the uniform prior is globally maximizing. This lower theorem is valid for
**all `t>0`**; the matching upper/lower conclusion uses **`0<t<=1`**.

The formal upper and lower endpoints use `C=exp(-L)` with `L` tending to
infinity. They hold for every real `L` above a threshold. This
parameterization covers **every sufficiently small positive `C`**, by
taking `L=-log C`; it is not a subsequence restriction. The formal files
retain the `L` parameterization rather than adding a second wrapper in
the `C` variable.

The quantum witnesses are pure positive-semidefinite outputs with a
positive-definite average. They are not claimed to have faithful individual
outputs or bounded individual logarithmic spectra. These are capacity and
dimension results; the separately studied physical resource constraints
are not imposed on these witnesses.

## 4. Fixed-size unboundedness above order two

`ClassicalSupercritical.fixed_alphabet_unbounded` proves that, for fixed
`d=N+1`, `0<C<log N`, `t>1`, and every real threshold `R`, there is an
actual square stochastic channel on `Option (Fin N)` with a strictly
positive globally maximizing prior, positive output law, exact Shannon
capacity `C`, and moment larger than `R`.

The construction joins a tunable symmetric channel to a rare input and
output. The rare input probability is `exp(-k)`; its success probability
is chosen by an intermediate-value argument so that its row divergence
is exactly `C`. The common rows are tuned to the same value. The rare
moment cell grows at least as fast as
`(C/k)*exp((t-1)*k)`. `ClassicalSymmetric` proves the actual tunable channel
used here and is a required imported module, not unfinished scratch work.

The fixed-size capacity condition proved by this endpoint is
**`0<C<log(d-1)`**, with **`t>1`**. In particular these positive-capacity
witnesses require `d>=3`; no binary unboundedness result or claim over the
entire interval `C<log d` is made.
`QuantumClassical.fixed_dimension_unbounded` now proves the quantum
consequence with actual diagonal density matrices. Its general embedding
theorems `information_eq_mutualInformation` and `petzMoment_eq_moment`
identify the actual Holevo information with Shannon information and the
actual Petz trace-power moments with the classical moments for every
`t>=0`. `optimizer_preserved` transfers global optimality against every
competing probability prior. Zero prior weights, singular competing
averages and zero transitions are included in these identities and
optimality comparisons. The final unbounded family has commuting PSD
trace-one outputs, a strictly positive optimal prior and a positive-definite
trace-one average. It has exactly `d=N+1` input labels and output dimension,
with exact Holevo capacity `C` throughout the family. Individual outputs
are not asserted to be faithful, and each individual finite ensemble has
a finite moment; unboundedness is over the family at the same `C,t,d`.

## 5. Frozen files and verification record

The earlier completion, included in release
`4cb0616db9d500020841ab89451e22ef26654725`, added the first nine modules in
the table below. Its compiled catalogue counted 112 public theorem
declarations. The subsequent `QuantumClassical` and `CapacityJensen`
extensions add two modules with 16 public theorems each. All eleven listed
modules were compiled directly with the pinned project toolchain and
`-DwarningAsError=true`, and their `.olean` exports were produced for
downstream imports. These are counts for the listed capacity extensions,
not for the entire formal library:

| Module | Public theorems |
| --- | ---: |
| `CapacityStrict.lean` | 8 |
| `QuantumLower.lean` | 21 |
| `ClassicalErasure.lean` | 7 |
| `ClassicalAsymptotics.lean` | 9 |
| `ClassicalSymmetric.lean` | 11 |
| `ClassicalSupercritical.lean` | 17 |
| `SmallCapacity.lean` | 9 |
| `QuantumSmallCapacity.lean` | 11 |
| `QuantumSmallLower.lean` | 19 |
| `QuantumClassical.lean` | 16 |
| `CapacityJensen.lean` | 16 |
| **Total across the eleven listed modules** | **144** |

The earlier completion's only change to an existing proof module was a
visibility change in `CapacityFractional.lean`: `remainderMoment` became a public
definition, and `moment_eq_one_add_remainder` and
`remainder_affine_bound` became public theorems. Their statements and proofs
were unchanged. This exposes **two additional existing theorems and one
existing definition** to the public API. The two subsequent extensions
were implemented entirely in new modules.

The earlier strict import and axiom audit checked fourteen selected main
endpoints and bridge results. Separate strict audits checked four selected
`QuantumClassical` endpoints and five selected `CapacityJensen` endpoints,
including the final optimizer endpoints and the cost-moment identification.
Every audited theorem depends only on `propext`, `Classical.choice`, and
`Quot.sound`. The listed source files contain no `sorry`, `admit`, new axiom
declarations, or local linter-disabling directives. There are no unfinished
capacity scratch modules in the proof tree. This record describes the
targeted compilation and import audits; repository-wide fresh replay and
release evidence are maintained separately in `VERIFICATION.md` and the
claim registry.
