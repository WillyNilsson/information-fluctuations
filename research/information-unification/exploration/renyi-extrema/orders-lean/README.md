# Lean checks for general-order ternary pricing

These five modules formalize algebraic steps in Sections 2–4 of
`../generalization/orders.tex` over a linearly ordered field in
`Lean.Grind`. They use Lean 4.36.0 and its standard library.

## Replay

From this directory, with Lean 4.36.0 on PATH, run

```sh
./verify.sh "$(mktemp -d)"
```

Set `LEAN_BIN` to an absolute compiler path for a standalone installation.
The recorded run in `build.txt` used

```sh
root="$PWD/../../../work/dec26-review"
LEAN_BIN="$root/lean-scratch/bin/lean" ./verify.sh "$root/orders-build/standalone" >build.txt 2>&1
```

The script compiles one module at a time with one thread. All 21 selected
axiom reports must contain exactly `propext`, `Classical.choice` and
`Quot.sound`. No Python packages or certificate files are required.

## Main implication

The theorem `OrderPricing.analytic_tail` in `Analytic.lean` applies to any
finite list of centered displacements with nonnegative weights of total
mass one. For each row it assumes the domain and exact budget in
`Feasible`, including `s φ(1+x) + S φ(1+y) = 1`. Under `Estimates` and
`S > 0` it proves

```text
E[s h(1+x) + S h(1+y)] ≤ s (h(L) + slope (1−L)).
```

Here `slope` is the tangent slope at L. The right side is F(H) in the
paper. The theorem derives the scaled low gap, the bound on F from the
gap at one, the second-column price remainder, and the bound x ≥ cX.
`Bounds.lean` checks the rational margins in both scale ranges.
`Branches.lean` handles both signs of y on each branch. On the high branch
with c ≤ m = c_* it uses F ≥ 4m² and 240γ(1−c)² ≥ 23. `Pricing.lean`
combines the cases into `tail_row` and proves exact price cancellation
over arbitrary finite lists in `tail_mean`.

## Small and intermediate ratios

In `Compact.lean`, `small_mean` proves the upper bound 1/8 from the
displacement and remainder inequalities using the squared cubic identity.
`compact_mean` proves the intermediate bound given a common price and
a `Leaf` for each row. This checks both mixed-term constants, 1.24 and
0.943, and the vertex and endpoint bounds for the priced quadratic.
The case v = 0 admits one rare column with y = 0 and zero second gain.

## Remaining assumptions

The theorem is conditional. `Estimates` takes the contact data, scale
bands, scalar low-ratio inequalities, second-column remainder, convex cost
bound and chord inequality (2) as inputs. Their logarithmic, exponential
and calculus proofs are outside these modules. The intermediate theorem
takes interval coverage and outward enclosures as hypotheses. It does
not verify the Python arithmetic, the table, or the witness comparison.
The limiting profile theorem, the optimization over H and the full slope
formula remain outside this formalization.
