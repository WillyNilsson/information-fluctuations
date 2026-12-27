# Weighted comparison at 425 symbols

This package checks the finite weighted argument in Sections 4 and 5 of
`../low/endpoint.tex` and the opening of Section 6. The proofs use Lean 4.36.0,
Std and an arbitrary linearly ordered field. All decimal constants are
represented by integer inequalities. The source files are self-contained.

## Main results

- `Price.lean`, `Endpoint.from_certificates` starts with per-price data,
  row bounds and the two-row comparison. It proves that there are no
  additional exceptional rows, and gives
  `D′ < .006343`, `I < .018033`, `p₀ < .204114`.
- `Retained.lean`, `Endpoint.retained` adds the affine lower bound on ℓ,
  the indicator conditions and two local bounds on the retained scales.
  It proves the same conclusions together with `q = p₀ + pₐ > .09`,
  `π(C) > .86` for the supplied center indicator, `γᵢ > .128` and
  `sᵢ > 20` on all retained rows, and `S < .384` for the sum of
  retained scales. This last estimate sharpens the draft's `.45` bound.
  The pointwise implication uses `xℓ ≥ .004(b−.883x) > .1` when
  `x = s−2 < 48`. Hence `100aᵢ ≤ 37pᵢ + 730γᵢℓ(sᵢ)` on all rows in M.
  Summing gives `S ≤ .37(1−q) + 7.3D`.

## Proof organization

1. `Count.lean`, `Pair.lean`, `Weights.lean` and `Scalar.lean` are copies of
   the finite-law and scalar modules in `../stability-lean/`. They are
   imported locally. `Finite.lean` proves finite Jensen for the square
   and the directed two-draw averaging lemma.
2. `Model.lean` lists the data and assumptions, normalizes π, checks
   the diagonal coefficient from `Pᵢ = pᵢΔᵢ`, and expands the squares using
   `|M| + N = 423`. The cost `D′` includes the square, the averaged ℓ cost,
   the two-region penalty and the value excess.
3. `Average.lean` and `Charge.lean` prove the main inequality and scalar
   budget from two price-error estimates. They handle both signs of δ,
   add one .0056 charge per occurrence in J, and use the least-price
   contact to obtain the maximum of the two corrections.
4. `Normalize.lean` derives the reciprocal slope bound and supplies a
   square-root-free mass witness for `Stability.scalar_cut`. For
   `m = Eπ r` with `r = (.855−b/x)₊`, Jensen gives `.028 v m² ≤ D′`.
   Use `u = m` when `v ≥ 67.15`. Below that threshold, `q−p₀ > .079`
   and `m < .2`, so `u = .9m` still gives `p₀ ≤ .146+u`
   and `1.88u² ≤ D′`. The Lean proof also allows other r satisfying
   the same pointwise bounds.
5. `Price.lean` derives both intermediate price errors from the full
   average and deficit bounds, using the exact omitted-row identity.
   The large-price argument splits at `1−Eπ Dₜ = .0000045` and keeps
   the sign of δ. `Retained.lean` then proves the stated localization
   and scale bound.

## Assumptions and limits

The precise inputs are `Premises` in `Model.lean`, `Caps`, `AtPrice` and
`Certificates` in `Price.lean`, and `Regions` and `ScaleCaps` in
`Retained.lean`. The row lists count occurrences. The application must
supply the intended index sets, indicators and price data.

The proof assumes the profile reduction, multiplier and contact equations,
row and root estimates, the pointwise exceptional-row charge, the analytic
kernel majorants, and the certified pairwise bound. The two upper bounds
on individual scales enter only the final scale-sum step. Lean does not
run or verify the interval programs here. The subsequent cost comparison,
negative gain and deletion contradiction remain separate parts of the
mathematical proof. No theorem in this package by itself establishes
the unrestricted optimum or a cutoff in every larger dimension.

## Replay

From this directory with Lean 4.36.0 on PATH, run

```sh
shasum -a 256 -c SHA256SUMS
./verify.sh
```

Set `LEAN_BIN` to an absolute compiler path if needed. The script compiles
the eleven files in order with a fresh temporary import path and one
thread. It checks all 58 printed axiom reports against exactly
`propext`, `Classical.choice` and `Quot.sound`. The clean run is recorded
in `build.txt`.
