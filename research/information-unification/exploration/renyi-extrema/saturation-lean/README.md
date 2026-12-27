# Saturated profiles and the direct interval certificate

This standalone package verifies the algebra connecting the scalar enclosures
in `../higher/bands.cpp` to an upper bound on the unpriced expected gain.
It applies to any finite number of columns and rows. See Section 4 of
`../higher/higher.tex` for the analytic enclosures and the complementary
transfer case.

## Result

The main theorem is `Saturation.Table.profile_bound` in `Certificate.lean`.
Write q for the positive square root of the scale in each column, so the
paper's v equals 1/q. Lean uses z = q(r−1) and c = q²φ(r). For a finite
law of nonnegative weights summing to one, with each column mean equal
to one, nonnegative costs and each row's total cost equal to one, the
theorem derives

    E Σⱼ qⱼ² ((rⱼ−1)² − 2φ(rⱼ)) ≤ T

from the scalar and grid tests below. The same prices apply across the law.
Tilts may vary with the high index and grid interval.

* `Endpoints.lean` checks the algebra of the two high-root box endpoints,
  the low tangent test for μ ≥ −2, the low cap test for μ ≤ −2, and both
  infinite-band estimates. At a shared endpoint the stored tangent floor
  may be weaker than either neighboring affine lower bound. Only the
  actual low cost needs to lie above the tangent at the tested point.
* `Grid.lean` proves that successive increasing cells from 0 to 1 cover
  each positive cost through 1. It interpolates the two endpoint tests
  with the same tilt on that cell, assuming convexity of the high gain
  in cost. The table supplies an all-low test and nonnegative low bounds.
* `Tilt.lean` handles rows with several positive coordinates directly.
  Let U be total high cost and B total low priced gain. For each high
  index j the tilt test at U gives Gⱼ(U)+B ≤ T. Indeed the summed low
  envelope has the entire j-th allowance left over at the missing low
  coordinate. Convexity and Gⱼ(0)=0 give
  U Gⱼ(cⱼ) ≤ cⱼ Gⱼ(U) ≤ cⱼ(T−B). Summing and canceling U proves the
  row bound when U > 0. When U = 0 the all-low test suffices. This
  argument requires neither strict convexity nor existence of a maximum.
* `Average.lean` separates each row by signs and cancels all common
  prices by finite averaging. `Sums.lean` provides the finite-sum facts.
  `Certificate.lean` joins the endpoint and table checks, derives
  centering from the column means and recovers the ratio objective.

## Remaining inputs

The statement is conditional on the mathematical input data. The cost
function is a parameter. High-branch convexity, high-root enclosures,
affine cost lower bounds, caps, endpoint arithmetic and the finite
cell and all-low tests must be supplied. The package does not evaluate
the logarithm or run the MPFR program inside Lean. It does not enumerate
band tuples, prove the transfer inequality, identify the optimizer, or
derive the channel-to-profile reduction. These remain separate parts of
the proof. The code only imports Lean's standard library and local modules.

## Replay

Run `./verify.sh` from this directory with Lean 4.36.0 available. The
script compiles from source in a fresh temporary directory on one thread
and checks 14 dependency reports. The recorded local run used

```sh
LEAN_BIN="$PWD/../../../work/dec26-review/lean-scratch/bin/lean" ./verify.sh >build.txt 2>&1
cat build.txt
```

All reports in `build.txt` list only `propext`, `Classical.choice` and
`Quot.sound`.
