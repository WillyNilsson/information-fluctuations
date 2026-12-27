# Extremal multipliers and contraction

This standalone package verifies parts of Sections 3 and 5 of
[the 30% theorem](../cutoff/pressure.tex) over an ordered field with
Lean 4.36.0 and Std. It contains a shorter proof of the extremal signs.
The theorem that a maximizing profile with scale ratio at most 1.30
has equal scales still needs the analytic and numerical inputs below.

## Low-price comparison

In [Low.lean](Low.lean) write λ for the price, s for the shifted
multiplier, U for the low root, z = 1 − U and v = −log U. Take

    τ(t) = coth(t/2) − 2/t    for t > 0.

The structure `Shape` asks only for positivity and nondecreasing order
on positive arguments. In the real application these follow from
τ(0+) = 0 and τ′(t) = 2/t² − 1/(2 sinh²(t/2)) > 0, using
2 sinh(t/2) > t. This scalar calculus is an external input.

`Low` records the root equation s v = λ + 2z and the evaluation
z(2 + v + v τ(v)) = 2v, with λ, z and v positive. In particular
the definition does not assume monotonicity of the low-root map.
`low_order` proves that v decreases weakly as s increases at fixed λ.
The same evaluation gives that z τ(v) increases weakly with v.
`low_factor` and `low_price` then give the comparison through

    2 W / z = λ + (λ + 2z) τ(v).

Lean uses products with denominators cleared throughout.

## Signs at the extremes

In [Signs.lean](Signs.lean) write h = H − 1, Z = log H. A `Contact`
uses a positive high increment h, the two root equations at one price,
the evaluation h(2 + Z τ(Z)) = Z(h + 2), the definition of L, and the
paired equation QL = Q′A. The field q means Q′. The main identities are

    A = h + 2 − z − s                  J = s Q′ − Q
    F = 2 + λ − A                      (s − F) Q′ = JL
    2(s − F) = s(Z − v)
    (Z + v)(Az − W) = hz [Z τ(Z) − v τ(v)].

For each column `Price` gives the finite list of low roots at its price
and the identity P = A P′ with P = ∑ p W and P′ = ∑ p z.
The list is nonempty and the weights positive. No normalization is
needed. The weighted comparison and factorization prove

* `maximum` gives v ≤ Z and J ≥ 0 at the largest shifted multiplier.
* `minimum` gives Z ≤ v and J ≤ 0 at the smallest shifted multiplier.

These theorems use the positivity of L and Q′. They do not assume the
desired signs, the reciprocal relation Hu ≥ 1 or Hu ≤ 1, or equality
among the multipliers.

## Difference estimates

[Span.lean](Span.lean) compares columns c and d with Δs ≥ 0.
The `Secant` inputs are the three segment identities

    Δh = α (Δλ + ω Δs)
    Δz = a Δλ − b Δs
    ΔF = g Δλ

with 1 ≤ αω ≤ AZ, α ≤ A, a ≥ 0, 0 ≤ b ≤ B, 0 ≤ g ≤ f,
1 − A − f > 0 and (1 − A − f)D = AZ − 1 + B.
Here A and Z are the upper bounds in Section 5, distinct from
the per-column quantities above. The variable z is a deficit,
which explains the sign in its derivative. `difference` proves

    (1 − α + a − g) Δλ = (αω − 1 + b) Δs.

Thus `price_span` obtains 0 ≤ Δλ ≤ D Δs and ΔF ≤ fD Δs.

* `saturated` uses both extremal sign proofs over the same list of
  multipliers. Given Q′ ≥ q > 0, L ≤ M at the two ends, ΔJ ≤ j Δs
  and q f D + M j < q, it proves equality of all the listed multipliers
  and equality of the endpoint prices, highs and low deficits.
* `relaxed` handles an ordered pair with R = J / Q′, L at the upper
  end at most M, R at the lower end in [0,T], ΔR ≤ j Δs, ΔL ≤ N Δs
  and nonnegative j,N. The comparison fD + Mj + TN < 1 forces equality
  of the pair's multipliers, prices, highs and low deficits.
* `same` applies to any other pair whose multipliers agree.
  `scales` proves that swapping a high and low between two equal-cost
  rows forces their scales to agree when all remaining costs coincide
  and the high cost is larger.

The application to every pair, attainment, multiplier existence, removal
of repeated highs, calculus establishing the contact and secant inputs,
and bounds from [pressure.py](../cutoff/pressure.py) and the infinite
range are outside Lean. No completeness or novelty claim is made.

## Replay

Run `./verify.sh` from this directory with the pinned compiler installed.
It uses one thread, builds all modules in a fresh temporary directory and
checks 15 axiom reports against the standard Lean dependencies
`propext`, `Classical.choice` and `Quot.sound`. The recorded local run used

```sh
LEAN_BIN="$PWD/../../../work/dec26-review/lean-scratch/bin/lean" ./verify.sh >build.txt 2>&1
cat build.txt
```

Check the distributed files with `shasum -a 256 -c SHA256SUMS`.
