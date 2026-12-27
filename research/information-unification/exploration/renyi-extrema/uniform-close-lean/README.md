# Closing two steps in the order-two profile classification

Lean 4.36.0 and Std, over any linearly ordered field. The package is
standalone. [Finite.lean](Finite.lean) is unchanged from the companion
[uniform-lean](../uniform-lean/README.md) package.

## Retained rows

The entry point is `UniformShift.Compressed.exclude` in [Close.lean](Close.lean).
It implements the finite implication from [compression.md](../uniform-low/compression.md)
and [retained.md](../uniform-low/retained.md). Given the hypotheses below
it proves that the original law's gain is **strictly below** the witness gain b.
The dimension range 7 ≤ k ≤ 69 and the lower bound on the all-low multiplier
belong to the external verification of the hypotheses. The implication itself
has no dimension restriction.

* [Compress.lean](Compress.lean) takes the two removed rows 0,a separately.
  Put h = 2 − s₀, x = s − 2 on high rows, A = 1 + z/r, C = RA + T,
  X = x + C, B = b + R. `Balanced` records the balance and scale identities,
  the shift A₀R = h − T₀ and the ratio bound A₀Tᵢ ≤ AᵢT₀.
  Lean derives v = Σ pᵢXᵢ = gain + R and πᵢ = pᵢXᵢ/v as a probability law
  on the retained rows under gain ≥ b. With the nonnegative partner secants,
  D₀ ≥ Dₐ,Dᵢ and the defining identity for L, `charge` and `price_bound`
  give E J ≤ Eπ K with Kᵢⱼ = Jᵢ,₂ + RLᵢ − B Dᵢ,ⱼ.
  The actual kernel may have either sign. `cap_from_endpoints` proves
  XᵢPᵢ ≤ B from Cᵢ ≤ R + a(xᵢ) and the two endpoint caps.
* [Retained.lean](Retained.lean) uses E Jᵢ = pᵢDᵢ with positive first-row
  denominators and c k = B, where k counts retained rows. For any α and
  directed majorant F satisfying αᵢ²XᵢKᵢⱼ ≤ cDᵢ(Fᵢⱼ − 2 + 2αᵢ), it proves

      Σ(αᵢpᵢXᵢ − c)² + 2cv ≤ cB + cv Eππ F.

  Thus Eππ F ≥ 1 for a competitor. This includes the square remainder.
* [Average.lean](Average.lean) and [Close.lean](Close.lean) use both
  endpoint comparisons with one common P, allowing separate g,z.
  Under XᵢPᵢ ≤ B and g ≥ 0 the sum of
  1 + gᵢ(Pⱼ − 1) − zᵢzⱼ and its transpose averages to at most 2.
  The lower endpoint allows equality. The upper endpoint must be strict
  with positive interpolation weight. `Between` takes affine upper bounds
  on X and K from the endpoints and requires the product of endpoint
  differences to be nonnegative. `chord` proves the product bound and
  `rates` changes the weights by the scale factors c. The resulting
  majorant has Eππ F < 1 under the **same actual** π.

## Slack split

`UniformShift.Split.unique_split` in [Split.lean](Split.lean) assumes at least
k high rows, at most k+2 rows overall, zero available quadratic cost on
highs, positive low masses of total ρ > 0, and a scalar coordinate with
squared magnitude at most S > 0 on lows. If the coordinate is balanced
and reaches quadratic energy ρS, then there are exactly k high rows and
two distinct low rows with opposite nonzero coordinates of square S and
equal masses ρ/2. `realize` gives the converse split for a supplied root.

The analytic profile reduction, price and secant estimates, numerical
endpoint tests, proof identifying the relaxed optimizer, and the argument
excluding other numbers of rare coordinates remain external. The package
does not by itself prove the full classification.

## Replay

Run here with the pinned compiler on PATH, or supply `LEAN_BIN`.

```sh
shasum -a 256 -c SHA256SUMS
./verify.sh
```

The recorded local command was
`LEAN_BIN="$PWD/../../../work/dec26-review/lean-scratch/bin/lean" ./verify.sh >build.txt 2>&1`.
The script uses a fresh temporary build directory and one thread.
All six modules compiled and the 29 axiom reports in [build.txt](build.txt)
contain exactly `propext`, `Classical.choice` and `Quot.sound`.

