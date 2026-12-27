# Clipping a row coefficient at the zero endpoint

This package verifies the finite clipping identity and its use in pair
averaging with Lean 4.36.0 and Std. It uses an abstract ordered field
and needs no particular analytic model for the entries of W.

## One row

For B > 0, A > 0 and f ≥ 0 let h = 2f − s and Y = f²/A. With any
base coefficient a and loss cap k put

    a′ = max(a, [Y W(0) − h − k]/B)
    R(t) = h − Y W(t) + a′(B − t)
    base(t) = h − Y W(t) + a(B − t)
    alt(t) = (t/B)h + [(t−B)/B]k − Y[W(t) + ((t−B)/B)W(0)].

In [Clip.lean](Clip.lean), `Clip.row` proves that R(0) ≥ −k and

* R(t) = max(base(t), alt(t)) for t ≤ B.
* R(t) = min(base(t), alt(t)) for t ≥ B.

The switch occurs because the coefficient multiplies B − t.
Both formulas give h − Y W(B) at the common endpoint.
`Clip.least` proves that a′ is the least coefficient at least a
that gives the required floor. In fact `Clip.intercept` gives
R(0) = max(base(0), −k). The algebra applies to arbitrary h and Y.

`Clip.chord` gives one further estimate. On the interval [0,B],
if W satisfies B W(t) ≤ (B−t) W(0) + t W(B), then

    B R(t) ≥ (B−t)(−k) + t(h−Y W(B)).

The chord proof uses Y ≥ 0. Convexity of any specific W is external.

## Finite pair averaging

[Bridge.lean](Bridge.lean) allows f, a, k and W to depend on the
row index, including different choices on rows with the same s.
The coefficient a′ is fixed for that row across all partners.
`Clip.one_coefficient` proves that the piecewise expression at
t = sⱼ agrees exactly with the linear adjustment used in the count
argument. `Clip.budget_preserved` gives E a′ ≥ E a.

In `Clip.aggregate` let c = B divided by the number of columns,
Aᵢ = c Δᵢ and Pᵢ = Eⱼ Wᵢ(sⱼ). The positive weighted rows have total
mass one, their positive gaps are Δᵢ, and each column groups its high
rows with common Pᵢ equal to the sum of pⱼ Δⱼ in that group. Under
E a > −1, if every pair including each diagonal satisfies

    Rᵢ(sⱼ) + Rⱼ(sᵢ) ≥ 0,

then E s ≤ B. Equality holds precisely when every pair sum vanishes
and fᵢ = Aᵢ/Pᵢ for every row. The count and square proofs in
[Count.lean](Count.lean) and [Pair.lean](Pair.lean) are unchanged
copies from [count-lean](../count-lean/README.md).

The application must still supply the column equations, coefficient
choices, and pair bounds. These results do not establish an optimum
for a particular dimension by themselves.

## Replay

Run `./verify.sh` here with the pinned compiler. It builds all modules
in a fresh temporary directory on one thread and checks 29 axiom reports
against `propext`, `Classical.choice` and `Quot.sound`. The recorded
local run used

```sh
LEAN_BIN="$PWD/../../../work/dec26-review/lean-scratch/bin/lean" ./verify.sh >build.txt 2>&1
cat build.txt
```

Check the distributed files with `shasum -a 256 -c SHA256SUMS`.
