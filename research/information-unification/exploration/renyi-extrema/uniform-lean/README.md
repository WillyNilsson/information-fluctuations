# Finite comparison proofs for the large-alphabet argument

The ten modules in this directory use Lean 4.36.0 and Std. They prove the
finite weighted implications over any linearly ordered field. All decimals
used in the statements have exact integer equivalents in Lean.

## Shifted comparison

The namespace is `UniformShift`. In `Shift.lean`, the full law consists of two
lists of row occurrences, M and T, with nonnegative weights of total mass
one. M contains rows with s > h and T contains rows with s ≤ h. Put

```
b = B − h > 0             c = b / k, k > 0
xᵢ = sᵢ − h              v = Σ_M mᵢ xᵢ
e = Σ_T mᵢ (h − sᵢ)       πᵢ = mᵢ xᵢ / v
count = Σ_M mᵢ Δᵢ / Pᵢ    fee = Σ_M mᵢ αᵢ² xᵢ² / (c Δᵢ)
Fᵢₜ = 2 − 2αᵢ + αᵢ² xᵢ Kᵢₜ / (c Δᵢ).
```

The general comparison permits arbitrary signs of αᵢ and Uᵢ. The column
budget k+j is a scalar, with j usually zero or one. The argument only
uses division by v under the counterexample hypothesis that the full mean
is at least B. Then v ≥ b+e > 0, even when some weights vanish.

- `Finite.lean` handles finite sums and strict averaging with zero weights.
- `Columns.lean`, `grouped` derives the count bound from a grouping of M
  by column, up to a permutation. Each group shares a positive Pᵢ that
  covers its weighted sum of gaps. `singleton_count` gives the exact
  count when every Pᵢ equals mᵢΔᵢ.
- `Price.lean`, `price_gap` proves the exact difference underlying
  Pᵢ ≤ Eπ Kᵢₜ+e. It uses Pᵢ equal to the full average of Wᵢ(sₜ) and
  Kᵢₜ = Wᵢ(h) − (b/xₜ)(Wᵢ(h) − Wᵢ(sₜ)). The two one-sided bounds used in
  `Prices` follow from a nonincreasing 1-Lipschitz W by `from_lipschitz`.
- `Directed.lean` integrates
  L(1−Fᵢₜ) + Gₜ(b/xᵢ−1) + Uₜ − Uᵢ > 0 under two independent draws
  from π. It uses L > 0 and G ≥ 0. The potential cancels.
- `Tangent.lean`, `square_identity` and `necessary` prove the square at
  αᵢxᵢ and the following quantitative consequence of the count cap
  and price bound whenever the full mean reaches B.

```
mean − B + v (1 − Eππ F) ≤ e · fee + jc − e
```

The strict comparison `shifted` in `Price.lean` therefore gives mean < B
under the single budget e · fee + jc ≤ e. The theorem
`lipschitz_comparison` accepts the global monotonicity and Lipschitz condition
directly. `relaxation` covers e = j = 0 without a fee bound.
`unit_tangent` recovers the original formula with every αᵢ = 1.
`Weak.lean` proves the non-strict comparison and obtains strict exclusion
when the budget has a strict surplus.

## Supported all-low row

The entry point is `signed_exclusion` in `Least.lean`. It covers the
finite argument in `../uniform-low/signed-low.md`.

- `Guard.lean` uses α = 1 for the ordinary comparison and α = .68 on
  rows needing the modified comparison. It proves the latter comparison
  and the pointwise estimate α²Y ≤ .9. The general upper bound Y ≤ 1.9,
  the ordinary pair inequality, and the large-Y range and kernel
  estimates listed in `Guard` are inputs. Here z is 1−w.
- When one or more highs are discarded, set j = 0. A positive-mass
  removed row strictly below h supplies the required positive deficit.
- With j = 1, `Least` specifies the least-price and gain hypotheses. Here
  z is the vector of deficits at that price. Lean proves A−λ > 6.82,
  LP′ > 1.56, e ≥ P′(A−λ) and hence e > 10c when Lc ≤ 1. The input
  `gain` is the deletion estimate combined with the high-entry budget.
  Its derivation from the relaxation bound is external.

## Saturated profiles with no all-low row

`High.lean` gives a separate, unshifted dual argument in
`UniformShift.High` for Section 1 of `../uniform-high/dual.md`.
M is now the full positive support. The scale c is an explicit argument,
with c(k+j) = B. Use j = 0 for k columns. The note's per-column
adjustment is absorbed into the effective gap Δ = X(A+adjustment),
kernel W + adjustment · z and its average P. Here U is the potential
and α is the dual correction coefficient. There is no lower bound on s.

`dual_upper` proves the upper bound from the ordered-pair residual
inequality, nonnegative correction, count and price data.
`dual_equality` shows that reaching the bound forces the exact count,
equality in every row tangent and zero residual on every ordered pair.
`dual_localize` deduces support in a designated region from a strict
diagonal test outside it.

## Scope and replay

These statements assume the relevant finite profile and local analytic
estimates. The logarithm bounds, shape of the price functions, pointwise
interval tests, deletion estimates, and classification of a central
profile are outside this package. In particular these formal implications
alone do not establish an unconditional permanent cutoff.

Run from this directory with Lean 4.36.0 on PATH.

```sh
shasum -a 256 -c SHA256SUMS
./verify.sh
```

An absolute compiler path can be supplied through `LEAN_BIN`. The script
compiles all modules into a fresh temporary directory with one thread.
It checks each of 56 axiom reports against exactly `propext`,
`Classical.choice` and `Quot.sound`. The clean build log is in `build.txt`.
