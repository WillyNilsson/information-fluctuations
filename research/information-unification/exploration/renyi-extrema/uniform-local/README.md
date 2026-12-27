# Exact small-capacity support under an input bound

The [proof](local.pdf) and [source](local.tex) give a local result
under the assumptions proved in the [cone comparison](../uniform/unrestricted.tex),
[dimension theorem](../uniform/classification.tex),
[analytic branch](../uniform-finite/analytic.tex) and
[curvature calculation](../uniform-finite/curvature.tex).

For 3 through 73 inputs at sufficiently small positive capacity,
unbounded output cardinality gives exactly the analytic square
optimum, including its second-order coefficient. The optimal law uses
precisely as many distinct posteriors as inputs. With the
[binary case](../uniform-binary/binary.tex) and the equality theorem
of the cone comparison, this gives the exact small-capacity optimum
for every pair of finite alphabet bounds. For 74 or more inputs
with no output bound, one extra posterior is necessary.

The main local calculation eliminates the strictly concave directions
near the constant column. The remaining fourth derivative in the
common contrast has sign determined by \(\rho-3M/X>0\). This allows
at most two common contacts. A swapped-column cost argument excludes
additional remote contacts. The fixed-prior optimum is analytic near
the limiting prior, with a quadratic deficit in the prior and a
fourth-power loss for dispersion of the ratio vectors. Both powers
are sharp. The capacity interval is existential. The local argument
is written mathematics with one small directed-interval test.

## Reproduction

Run in this directory with C++17, pkg-config, MPFR and GMP. The
checker uses the existing root routine from
[centered.cpp](../uniform-small/centered.cpp) with the
[shared arithmetic](../uniform-small/interval.hpp).
The optional independent check uses Python 3 and the
[fixed-point solver](../uniform-check-lean/witness.py).
Use the final command with an available Tectonic bundle.

~~~sh
sh replay.sh | cmp - quartic.log
python3 -B crosscheck.py
tectonic --only-cached local.tex
~~~

[The log](quartic.log) records all 71 dimensions. Its last three
columns are lower bounds in units of \(10^{-9}\) on the quartic
gap, the rare Hessian gap and the separation between the two kinds
of prior masses. This local run does not reverify the companion
global theorems or extend Lean coverage.
