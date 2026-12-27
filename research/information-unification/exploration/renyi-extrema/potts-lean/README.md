# The Potts competitor and saturated comparison

This Lean 4.36.0 module checks finite algebra in Sections 2 and 4 of
`../all-d/crossover.tex`. It has no project or Mathlib dependencies.

* `Potts.one_high` computes a row sum of any function of a diagonal
  entry n−1 and all other entries 1/(n−1). The dimensions are arbitrary.
  A list of distinct labels indexes the rows and columns. Its size n is
  expressed in the field by summing a one for each label.
* `Potts.competitor` treats n ≥ 3. It proves positivity of the entries,
  weights and scale, total mass one, all column means one, the cost sum
  (n−2) log(n−1), the scaled cost one, the sum of squared deviations
  n(n−2)²/(n−1) and the full expected objective n(n−2)/((n−1) log(n−1)).
  The logarithm is supplied with positive log(n−1) and the reciprocal
  identity log(1/(n−1)) = −log(n−1).
* `Potts.saturated` proves the comparison
  (E[t²(1+J)]−1)/c ≤ b + E[(1−t)²−btφ(t)]/c for a finite law with
  E t = 1, common cost φ(t)+tD = c > 0 and J ≤ bD at positive row
  means. At t = 0 the D and J values can be arbitrary.

The scalar inequality, the reduction from the raw rows to t,D,J, the
crossover threshold and the small-capacity limit remain separate proofs.

## Replay

Run `./verify.sh` here with the pinned compiler. The local run used

```sh
LEAN_BIN="$PWD/../../../work/dec26-review/lean-scratch/bin/lean" ./verify.sh >build.txt 2>&1
cat build.txt
```

The script compiles into a fresh temporary directory on one thread and
checks the three axiom reports in `build.txt`.
