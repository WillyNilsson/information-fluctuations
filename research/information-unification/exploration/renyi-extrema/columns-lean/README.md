# Signed column identities

This standalone package checks part of the proof in
`../all-d/exact-large.tex`. It uses Lean 4.36.0 and the standard library.

## Price bound

In `Columns.lean`, the main results `Columns.high_sum` and
`Columns.price_bound` apply to any finite column with positive row masses.
The hypotheses are stated in `Law`. They include normalization and mean
one, nonnegative ratios, a high entry, a positive price λ, the positive
entry equation, m ≤ −2 at zero entries, and scale stationarity.
No uniqueness of the high entry or sign condition on all m is imposed.

The analytic inputs in `LogFacts` are log(1/x) = −log x for x > 0
and Δ(x) = (x+1) log x − 2(x−1) > 0 for x > 1. The proof uses
a shorter alternative to the curvature argument. At a positive
stationary ratio x the adjusted value W satisfies

    λ(1−x) − 2W = (m+2) Δ(x).

On 0 < x < 1 the reciprocal identity gives Δ(x) < 0 and the entry
equation forces m+2 > 0. At x = 0 the strict low inequality follows
from m ≤ −2 directly. Balance supplies a low row. The displayed left
side has mean zero, so the sum of p(m+2)Δ(x) over high entries is
strictly positive. Hence some high x has −2 < m < x−1 and
λ < 2(x−1). In particular 0 < λ < 2(H−1) for any column maximum H.
The value assigned to log 0 does not matter.

## Additional identities

* `Columns.replacement` proves three division-free expectation identities
  for the replacement ratios u. In the application these give P′, P and
  λP′−P. When u equals the original ratio, the contribution to the
  replacement difference is zero.
* `Columns.contact` derives the signed contact formula for a high row
  from its entry equation and the priced contact equality. The sum over
  all other columns is explicit, and the missing contact Ω can have
  either sign.

The program does not derive multiplier existence, establish the scalar
logarithm inputs, justify the large-alphabet estimates or prove the full
optimality theorem. The hypotheses on real functions and the finite
stationarity conditions are explicit arguments to the theorems.

## Replay

Run `./verify.sh` here with the pinned compiler installed. The recorded
local run used

```sh
LEAN_BIN="$PWD/../../../work/dec26-review/lean-scratch/bin/lean" ./verify.sh >build.txt 2>&1
cat build.txt
```

The script compiles into a fresh temporary directory on one thread and
checks 11 axiom reports against the standard Lean dependencies
`propext`, `Classical.choice` and `Quot.sound`.
