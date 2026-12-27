# Exceptional row with no high

Suppose \(3\le d\le424\), all masses are positive and an optimal
ordinary basis has \(d\) independent cost vectors with positive
scales, in the [unlimited-output problem](../uniform-cone/quadratic.md).
Write \(s_0=2-h\), \(0<h\le .75\), and \(s_i=2+x_i>2\) otherwise.
Let \(x=\min_{i>0}x_i\). Suppose row 0 has no high.

The [separated count](../uniform-separate/separate.md) applies when
\(x\ge1\). The [small-offset comparison](../uniform-smallprice/windows.md)
applies when \(x\le h+.04\). The present folder handles
\(h+.04<x<1\). It uses the two ways an extra column can occur
after all ordinary rows have a positive-price high.

* With a nonpositive column, a [curvature comparison](weak.md)
  bounds the exceptional mass by a sum of reciprocal cubes on the
  weak branch. This and the strong-branch bound yield the
  [two mass estimates](../uniform-smallprice/extra.md). The
  [count](nonpositive.md) then splits each ordinary row into two
  types. It interpolates the partner in the adjusted coordinate
  \(Y\), as required by [the interpolation audit](../uniform-smallprice/partner.md).
* When all prices are positive, one ordinary row must occur twice.
  The [retained comparison](anchor.md) uses the minimum ordinary row
  whether or not it is itself repeated. The mass of the two removed
  rows enters the final pressure bound through the retained
  probability law. Both the price test and the correction made when
  \(\delta\) is clipped at zero matter.

Both comparisons give \(V<\max(E_{d-2},B_d)\) in their respective
ranges. They are mathematical arguments with computer-assisted
interval estimates. Their arithmetic does not use a Lean kernel.

## Reproduction

The directory is part of the surrounding review tree. Keep the
relative paths to the linked proofs and the following inputs.

* [Interval arithmetic](../uniform-small/interval.hpp) and
  [witness enclosures](../uniform-small/all.log)
* [Scalar brackets](../uniform-smallprice/scalar.hpp)
* [Base code for the pair generator](../uniform-ordinary/low.cpp)

From this directory use C++17, pkg-config, MPFR, GMP and Python 3.

~~~sh
sh replay.sh
sh repeat.sh --mpfr
sh pairs.sh --mpfr 1 4 22 25 49 73 120 150 321 422
python3 -B audit.py
~~~

The shell commands repeat the numerical proofs. The Python check
tests exact side conditions on the rational parameters and verifies
the completeness of the saved logs. The default and MPFR scalar
runs can choose different subdivisions. See the [default](repeat.log)
and [MPFR](repeat-mpfr.log) scalar logs, [pair log](pairs.log) and
[ordinary count log](count.log). The linked external cases and
parameter bounds have their own replay instructions.

The [saved audit](audit.log) also covers the [MPFR pair sample](pairs-sample-mpfr.log)
of ten sizes on each slab. Only the default pair run checks all 422 sizes.
