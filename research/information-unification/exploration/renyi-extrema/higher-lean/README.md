# Finite stationarity identities

This standalone Lean 4.36.0 module checks two algebraic deductions in Section 2 of `../higher/higher.tex`. It uses the standard library only.

* `Higher.mean_multiplier` proves E m = V by summing scale stationarity over all columns with the scale coefficients. Its hypotheses include complementary slackness on each row, expressed as the multiplier times the total cost equaling the multiplier. This allows a slack row of multiplier zero.
* `Higher.correction_identity` considers one column and writes μ for the multiplier of its high row. The theorem uses normalization, balance, E m = V, scale stationarity, the row multiplier equations and λ = H − 2Z − ε. It proves M = H − 1 − λ + V − μ and hence μ = 2Z − 1 + V − M + ε. The expectation defining M includes the high row because its summand vanishes when r = H and m = μ.

Both results hold for arbitrary finite index lists. The second uses supplied log values z and Z through the cost, gain and multiplier formulas. The module does not derive stationarity by differentiation, verify the numerical root isolation or prove global optimality.

## Verification

Run `./verify.sh` from this directory with the pinned compiler installed. The recorded local command was

```sh
LEAN_BIN="$PWD/../../../work/dec26-review/lean-scratch/bin/lean" ./verify.sh >build.txt 2>&1
cat build.txt
```

The script compiles into a fresh temporary directory on one thread and checks both `#print axioms` reports against the standard Lean dependencies `propext`, `Classical.choice` and `Quot.sound`.
