# Counting with slack mass

This package formalizes the finite implication behind the smaller-count
argument of [counting.tex](../unequal/counting.tex), Section 3, with
Lean 4.36.0 and Std. Its theorems use an abstract ordered field. The
positive-price estimates and the numerical kernel comparison are inputs.

## Conventions and weights

The list contains only high rows. Write E for the weighted sum on that
list under the original masses pᵢ. Thus E 1 = 1 − μ, where μ ≥ 0 is
the omitted slack mass. With xᵢ = sᵢ − 2 > 0, v = E x, b = B − 2 > 0
and c = b / k, the target bound is v < b. The full mean of the shifted
multipliers is 2 + v. Write Lᵢ = W(λᵢ,2) and Wᵢⱼ = W(λᵢ,sⱼ). The value
of a price includes the slack row, so Pᵢ = μ Lᵢ + Eⱼ Wᵢⱼ.

[Weights.lean](Weights.lean) checks that πᵢ = pᵢ xᵢ/v gives a probability
law and that

    v Eπ[F/x] = E F
    v Eπ[(b−x)/x] = b(1−μ) − v.

In particular Eπ[g] Eπ[(b−x)/x] ≤ 0 when g ≥ 0 and v ≥ b.
For Mᵢⱼ = (xⱼ−b)Lᵢ + b Wᵢⱼ it also proves

    Eⱼ Mᵢⱼ = v Pᵢ + (v−b) Eⱼ[Lᵢ−Wᵢⱼ].

Thus Pᵢ ≤ Eπⱼ[Mᵢⱼ/xⱼ] under v ≥ b and Wᵢⱼ ≤ Lᵢ. This verifies the
direction of the comparison even if individual Mᵢⱼ are negative.

## Exact decomposition and strict comparison

[Slack.lean](Slack.lean) keeps the original weights throughout the
final proof. This clears both denominators from the probability change.
Put

    Uᵢ = c Δᵢ/Pᵢ                 Gᵢ = xᵢ²/(c Δᵢ)
    Aᵢ = Gᵢ Eⱼ[Lᵢ−Wᵢⱼ]          Y = E[xg]
    Tᵢⱼ = xᵢ xⱼ + xᵢ gᵢ(b−xⱼ) − Gᵢ Mᵢⱼ.

The column identity Pᵢ = ∑(pⱼ Δⱼ) over the high rows in its group
implies E U = b. These groups can include repeated highs. All gaps and
all high probabilities are positive. The theorem `decomposition`
proves the exact identity

    (b−v)(v + E A + Y)
       = Eᵢⱼ Tᵢⱼ + v E[(U−x)²/U] + b μ Y.

The square uses the equivalent expression U − 2x + GP, justified by
`PairwiseCount.square`. The two-index sum uses pᵢ pⱼ, including diagonal
pairs. The identity requires neither v ≥ b nor v ≤ b.

The theorem `compare` gives v ≤ b if g ≥ 0, Wᵢⱼ ≤ Lᵢ and Tᵢⱼ + Tⱼᵢ ≥ 0
on all supported pairs. Equality holds precisely when every pair sum
vanishes, xᵢ = Uᵢ on all rows, and μ Y = 0. In particular positive
slack and positive Y rule out equality even for a weak pair comparison.

The main theorem `from_groups` uses the grouped price equations and
any certified majorant Nᵢⱼ ≥ Gᵢ Mᵢⱼ satisfying

    Nᵢⱼ + Nⱼᵢ < 2 xᵢ xⱼ + xᵢ gᵢ(b−xⱼ) + xⱼ gⱼ(b−xᵢ).

It concludes v < b and proves the corresponding strict bound on the
full shifted mean including the slack mass. The scalar price model,
existence of a slack row, and interval checks that supply the hypotheses
at a specific dimension remain outside this package.

## Replay

[Count.lean](Count.lean) and [Pair.lean](Pair.lean) are unchanged local
copies from the companion [count-lean](../count-lean/README.md) package.
Run `./verify.sh` here with the pinned compiler. It builds all modules in
a fresh temporary directory on one thread and checks 23 axiom reports
against `propext`, `Classical.choice` and `Quot.sound`. The recorded
local command was

```sh
LEAN_BIN="$PWD/../../../work/dec26-review/lean-scratch/bin/lean" ./verify.sh >build.txt 2>&1
cat build.txt
```

Check the distributed files with `shasum -a 256 -c SHA256SUMS`.
