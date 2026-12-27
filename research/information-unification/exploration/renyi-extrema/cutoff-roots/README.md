# The order-two slope with six, seven and eight symbols

[The paper](roots.pdf) proves the symmetry and uniqueness of the relaxed
optimizer for k = 4, 5, 6. The derivation uses the mathematical inputs
identified in Sections 1–3. The extra saturated column is excluded in
[the companion bands argument](../cutoff-bands/README.md).
Together they give the following strict bounds.

| d | k | Lower bound on K₁(d) | Upper bound on K₁(d) |
|---|---|---|---|
| 6 | 4 | 3.20079741653 | 3.20079741654 |
| 7 | 5 | 3.47277911473 | 3.47277911474 |
| 8 | 6 | 3.73732834095 | 3.73732834096 |

## Replay

The proof code in [roots.cpp](roots.cpp) needs a C++17 compiler, pkg-config,
GMP and GNU MPFR. It runs on one thread. In this directory run

```sh
./replay.sh
SANITIZE=1 ./replay.sh
shasum -a 256 -c SHA256SUMS
```

The recorded [build log](build.txt) uses Apple clang 17, MPFR 4.2.2
and GMP 6.3.0. The optional undefined-behavior sanitizer gave identical
output here. Floating-point proposals may affect box counts on another
platform. A valid run must exit successfully after three PASS lines.
Use normal floating-point semantics. The executable does not read data
files. For the other certificate run `./replay.sh` separately in
`../cutoff-bands`. To compile the paper run `tectonic --only-cached roots.tex`
with the needed TeX packages cached locally.

## What the executable checks

* `certify` and `smallHigh` verify the scalar bounds of Sections 2 and 4.
  The witness and preceding-case inputs are used successively in k.
* `iterate` encloses a representative column of every optimizer. Other
  columns are allowed to occupy any of the current slices independently.
  The argument accounts for their mixture of cost multipliers.
* `slopes` proves the four derivative signs in Section 5 with a common
  positive margin above .018. This step tests every point of the rectangle
  with fixed aggregate functions P and Q, without assuming symmetry.
* After the analytic symmetry implication, `isolate` uses interval Newton
  on the two remaining unknowns, H and ε. Every possible root lies in
  the final hull and its interval Jacobian is regular. Existence uses
  attainment and the necessary identities in the paper. Values labeled
  V in the build log are gains above two.

This is a computer-assisted mathematical proof. Its analytic reductions,
directed bounds and interface to the channel limit remain outside Lean.
