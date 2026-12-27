# Stability and an exceptional-row bound

This package checks the finite comparison in Section 6 of
[reduction.tex](../extreme/reduction.tex) using Lean 4.36.0 and Std.
The main conclusion `Stability.localized` is that every high row has
shifted multiplier strictly between 74 and 89. The proof uses the
actual constants, written as integer products in an ordered field.

## Inputs

[Budget.lean](Budget.lean) defines `Stability.Input`. It includes the
finite data from [slack-lean](../slack-lean/README.md). Write E for the
sum over high rows weighted by the original positive probabilities pᵢ.
Their total mass is 1 − μ, with μ the slack mass. Let xᵢ = sᵢ − 2 > 0,
v = E x, b = 67.94730712, c = b / 423, Lᵢ = W(λᵢ,2), and
Wᵢⱼ = W(λᵢ,sⱼ). The price is Pᵢ = μ Lᵢ + Eⱼ Wᵢⱼ. Define

    Uᵢ = c Δᵢ/Pᵢ            Gᵢ = xᵢ²/(c Δᵢ)
    Mᵢⱼ = (xⱼ − b)Lᵢ + b Wᵢⱼ.

Here U denotes the quantity called T in the square calculation of
the manuscript. The finite inputs include the following.

* Positive gaps and prices, one high per column with Pᵢ = pᵢ Δᵢ, and
  E U = b. The lemma `singleton_count` derives this last equality
  directly from the singleton equations and a count of 423 entries.
* The witness lower bound v > 67.947307099.
* The bounds 0 ≤ Lᵢ − Wᵢⱼ ≤ xⱼ, Gᵢ ≤ 1.2 xᵢ, and 0 ≤ gᵢ ≤ .14.
* A pair majorant Nᵢⱼ ≥ Gᵢ Mᵢⱼ and a strictly positive margin

      mᵢⱼ = 2 xᵢ xⱼ + xᵢ gᵢ(b − xⱼ) + xⱼ gⱼ(b − xᵢ) − Nᵢⱼ − Nⱼᵢ.

  If sᵢ ≤ 74 or sᵢ ≥ 89, the input requires mᵢⱼ ≥ .00003 xᵢ xⱼ
  for every j. Only the first coordinate needs this estimate.
  The manuscript gives a strict bound for either coordinate.

The analytic derivations of these inputs, the interval tests establishing
the pair majorant and margins, the lower witness, and the later contraction
are external. This is a conditional formalization of the finite step.

## Proof

Define the directed residual and square loss

    Tᵢⱼ = xᵢ xⱼ + xᵢ gᵢ(b − xⱼ) − Gᵢ Mᵢⱼ
    ℓᵢ = (Uᵢ − xᵢ)² / Uᵢ.

The imported square lemma identifies ℓᵢ with Uᵢ − 2xᵢ + Gᵢ Pᵢ.
`combined` applies the exact slack decomposition, bounds the drift
term by 1.2 v² and keeps both nonnegative errors. It proves v < b and

    Eᵢⱼ Tᵢⱼ + v E ℓ < .00000176 v.

The two draws in Eᵢⱼ use the original high-row weights pᵢ pⱼ.
The constants follow from b − v < 21/10⁹ and
1 + .14 + 1.2 v ≤ 82.74. No decimal round-off is used in Lean.

[Location.lean](Location.lean) proves that each high row contributes
pᵢ ℓᵢ = c(1 − pᵢ xᵢ/c)². Extracting a single term from the positive sum
gives .996 < pᵢ xᵢ/c < 1.004 and πᵢ = pᵢ xᵢ/v > .0023. If one high row
were outside the interval, summing its margin over every second coordinate
would force

    3 pᵢ xᵢ v ≤ 200000 Eᵢⱼ Tᵢⱼ.

Together with the joint error bound this implies 3000 pᵢ xᵢ < 352,
contradicting the lower bound on that row. Both endpoints are excluded.

[Normalized.lean](Normalized.lean) also recovers the manuscript's
normalization explicitly. The lemma `change_pair` changes the weights
on both independent draws. With λᵢⱼ = mᵢⱼ/(xᵢ xⱼ), the theorem
`normalized_budget` proves

    ∑ᵢ c(1 − pᵢ xᵢ/c)² + (v/2) E_{π⊗π} λᵢⱼ < .00000176.

## Separate scalar implication at 425 symbols

[Scalar.lean](Scalar.lean) imports only Std and is independent of the
423-column relaxation proof. Here N is a natural number counting
additional exceptional rows, p₀ is the low-row mass, and D and I are
the two error quantities in the scalar comparison. The input bounds are

    1.3 I ≤ .0171 + D
    D + .0056 N ≤ .000006 + max(.18 I, .125 I + .02 p₀)
    p₀ ≤ .146 + u
    1.88 u² ≤ D.

For real variables take u = √(D/1.88). The formal proof does not need
a square-root function, a sign assumption on I or an interval assumption
on p₀. All finite decimals are represented by cleared integer factors.

The square (50u−3)² ≥ 0 gives u ≤ .03 + (25/3)u². Substitution gives
p₀ ≤ .176 + (625/141)D. Both alternatives for the maximum are now linear.
The theorem `Stability.scalar_bounds` proves N = 0 and

    D  ≤ 9477033/1494250000 < .006343
    I  ≤ 673629/37356250    < .018033
    p₀ ≤ 2439969/11954000   < .204114.

The strict bounds are in `Stability.scalar_cut`. Alternatively,
`Stability.scalar_positive_part` uses D ≥ 0 and the equivalent constraint
1.88 (p₀−.146)² ≤ D whenever p₀ > .146. It yields N = 0, D < .0068 and
I < .0184. This verifies the scalar implication. Establishing its
hypotheses for an optimizer is a separate step.

## Replay

Count.lean, Pair.lean, Weights.lean and Slack.lean are unchanged local
copies from the companion slack-lean package. Run `./verify.sh` here with
the pinned compiler installed. It builds all eight modules in a fresh
temporary directory on one thread and checks 41 axiom reports, 18 new
and 23 from the companion. Expected dependencies are `propext`,
`Classical.choice` and `Quot.sound`. The recorded local command was

```sh
LEAN_BIN="$PWD/../../../work/dec26-review/lean-scratch/bin/lean" ./verify.sh >build.txt 2>&1
cat build.txt
```

Check the distributed files with `shasum -a 256 -c SHA256SUMS`.
