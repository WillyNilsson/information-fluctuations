# Lean checks for the ternary order-two slope

This is a partial formalization of the working proof in `../optimum/optimum.tex`.
It uses Lean 4.36.0 and the standard library only. The statements are
polymorphic over linearly ordered fields in `Lean.Grind`. They avoid a dependency
on a particular real-number or logarithm implementation. No Mathlib build is needed.

## Reproduction

From this directory with the pinned Lean toolchain installed, run

```sh
./verify.sh "$(mktemp -d)"
```

With a standalone installation, set `LEAN_BIN` to the absolute path of the
compiler. The recorded local run from this directory used

```sh
L="$PWD/../../../work/dec26-review/lean-scratch"
LEAN_BIN="$L/bin/lean" ./verify.sh "$L/clean-five" >build.txt 2>&1
cat build.txt
```

The script compiles the modules with one thread and checks the exact counts
and dependency lists of thirteen `#print axioms` reports. The recorded run in
`build.txt` passed. Each report lists only `propext`, `Classical.choice` and
`Quot.sound`. The compiler, generated objects and external certificate data
are outside this directory.

## What was proved

All declarations below are in the namespace `TernarySlope`.

* `Slope.lean` proves that a priced quadratic on a closed interval is bounded
  by one of its endpoint values. The four corner inequalities for each rectangle
  therefore imply the row inequality. The theorem `compact_bound` removes the
  common linear prices by averaging over any finite mixture of nonnegative
  masses summing to one with both coordinate means zero. Different rows can
  be in different rectangles, but the prices must be the same.
* `Replay.lean` specializes that result to the arithmetic in `../optimum/check.py`.
  Given a rectangle around every row satisfying the four scaled polynomial
  inequalities in `covered`, the theorem `replay_bound` proves a strict upper
  bound of 23223/10000 for the mean squared length. It normalizes the integer
  cap 25533364136722475648 by 10995116277760000000 and checks the strict
  comparison. The rectangle hypotheses are explicit inputs to the theorem.
* `Attainment.lean` treats the one-rare-column profile at a fixed scale
  `s > 0`. Use `x = r - 1`, `cost x = φ(1+x)` and the unscaled quadratic
  coordinate `z`. Given the affine bound on `x² - 2 cost x` and two contacts
  `X = H - 1 > 0` and `Y = L - 1 < 0`, assume also the endpoint cost equations
  `s cost X = 1` and `s cost Y + Z² = 1`. Then `one_rare_optimum` proves an
  upper bound of `2 + s b` over all finite feasible mixtures and constructs
  a length-three mixture attaining it. Here `b` is the affine intercept.
  The atoms are `(X,0)` and `(Y,±Z)` with positive masses `−Y/(X−Y)` and
  `X/(2(X−Y))` on each of the latter two. The statement allows repeated atoms.
* `Equalize.lean` proves the algebra behind the realization argument in any
  finite dimension. For sums over lists of indices, take a positive normalized
  prior `p`, an output law `q` and displacement rows `D` of sum zero, with
  `q + Dᵢ` nonnegative and prior-weighted mean displacement zero. For arbitrary
  contractions `0 < θᵢ ≤ 1`, the theorem `equalize` proves that the normalized
  weights proportional to `pᵢ/θᵢ` are positive, the rows `q + θᵢ Dᵢ` are
  stochastic, and their new weighted average is exactly `q`.

* `Tail.lean` proves the algebra of the two-rare-column tail estimate.
  The theorem `tail_row` combines all three cases of the proof. It sets
  `a = c − c_*`, `P = 0.8 s x` and `g = 18γ`, taking any upper bound `G`
  for both `F` and `4/15`. Its conclusion, after division by `90 S > 0`,
  is the row bound
  `A − P/S − (2/3) a y − γ (1−c)²/S ≤ G`.
  It takes as hypotheses the scale and cost constraints, the two sign-dependent
  estimates for `y²` and `γ`, the negative-side tangent gap, nonpositivity
  of `A` on the early positive branch, and the final chord bound including
  `9 B P ≥ 2`. It proves the mixed term can be absorbed in all cases.

## Remaining obligations

The exact optimum is **not fully formalized**. In particular these files do
not prove the limiting compactness or realization estimates, existence of
equal-divergence contractions, the calculus of the logarithmic tangent or its
maximizing scale, the analytic inputs to the two-rare-column tail estimates, or the coverage and
correctness of the numerical enclosures. The Python certificate and root
bracketing require separate checks. No previous certXiv certification extends
automatically to these new files.
