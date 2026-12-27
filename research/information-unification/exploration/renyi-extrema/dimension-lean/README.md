# Strict dimension increase for finite Rényi profiles

This is a standalone Lean 4.36.0 formalization of the dimension-increase
argument in Section 6 of `../generalization/orders.tex`. It covers arbitrary
finite numbers of rows, rare coordinates and quadratic coordinates. It uses
the standard library. The earlier order-two Lean package is independent.

## Main results

In the namespace `Dimension`, the two end results in `Renyi.lean` are

* `renyi_slope_strict` for the exact profile problem. For any positive
  parameter t, if feasible gains at d approach V from below and W bounds
  all feasible gains at d+1, the normalized slopes obey
  κ + κtV/2 < κ + κtW/2, where κ = t(1+t).
* `renyi_relaxed_strict` for the relaxed problem. Under the corresponding
  hypotheses on k and k+1 rare columns, V < W.

In particular the conclusions apply to finite suprema. The old value only
needs approximation from below, with no assumption that a maximizing law
exists. The transfer argument also proves the full lower bound on the new
value at any valid choice of the new high ratio H.

## Proof map

1. `Profiles.lean` defines the lists of rows, rare columns and quadratic
   coordinates. Positions count separately, even if an index occurs twice.
   `Profile.Valid` requires strictly positive weights and scales, nonnegative
   ratios, total mass one, column means one, centered quadratic coordinates
   and the pointwise budget. `ExactAt` requires equality of all budgets,
   at most d rows and exactly d−1 total coordinates. `RelaxedAt` allows
   budgets at most one with no quadratic coordinates or row-count limit.
2. `Profile.extend` prepends one row and one rare coordinate. Set
   a = 1/φ(H), w = 1/H and b² = 1−a. The new row has probability w,
   all old ratios one, new ratio H and zero quadratic vector. Every old
   row gets probability multiplied by 1−w, new ratio zero, old scales
   multiplied by 1−a and old quadratic vector multiplied by b.
   `cost_old` proves that every old row cost z becomes a+(1−a)z.
   `cost_new` proves the new cost is one.
3. `Extension.lean` proves validity of all weights, ratios and means, the
   row and coordinate counts for both models, and the gain formula
   V′ = (1−w)(1−a)V + a(w h(H) + (1−w)h(0)).
4. `Scalar.lean` proves the exact identity
   Hφ(H)(V′−V) = h(H) + (H−1)h(0) − (φ(H)+H−1)V.
   Its right side is positive exactly when V′ > V.
   The lemma `large_point` constructs H with H ≤ φ(H) and h(H) > mφ(H)
   for each m ≥ 0 using only a quadratic exponential bound and the
   normalized function identities. With C = 2(1+t)+2κ+κtm, take
   x = 2 + C/t² and H = exp(x).
5. `Increase.lean` takes any U ≥ max(V,0) and m = 2(U+1). The bound
   h(0) ≥ −2 guarantees strict improvement for this H. The affine gain
   formula has coefficient strictly between zero and one on V. The
   theorem `transfer` uses that fact to pass the quantitative lower
   bound to an upper bound W on next-dimension gains.
6. `Renyi.lean` uses the actual formulas φ(r) = r log r − r + 1 and
   h(r) = 2(r exp(t log r) − (1+t)r + t − κφ(r))/(κt).
   At zero the factor r makes the assigned value of log 0 irrelevant.
   The theorem `quadratic_growth` obtains exp(x) ≥ x² for x ≥ 0 from
   exp(x/4) ≥ 1+x/4 and the addition law by squaring twice.

## Scope of verification

The theorems are polymorphic over a linearly ordered field. The structure
`Elementary` explicitly assumes square roots of nonnegatives, exp(0) = 1,
the exponential addition law, log(exp(x)) = x and the lower bound
exp(x) ≥ 1+x on nonnegative x. These are hypotheses on supplied functions,
not new axioms. The package does not construct the real numbers or analyze
the transcendental functions. It does not prove existence of finite suprema,
the small-capacity limit and its identification with the profile problem,
the large-d asymptotic or the liminf formula. For the channel interpretation,
the written profile theorem requires 0 < t ≤ 1 even though the algebraic
strict-increase result works for all positive t. No venue replay is claimed.

## Reproduction

From this directory with the pinned Lean toolchain installed, run

```sh
./verify.sh
shasum -a 256 -c SHA256SUMS
```

By default the script creates a fresh temporary build directory. It uses
one thread and verifies the counts and permitted dependency lists of
22 `#print axioms` reports. The recorded local run used

```sh
L="$PWD/../../../work/dec26-review/lean-scratch"
LEAN_BIN="$L/bin/lean" ./verify.sh "$L/clean-dimension-final" >build.txt 2>&1
cat build.txt
```

See `build.txt` for the compiler version and all 22 reports. No compiled
objects or compiler binaries are required in this source directory.
