# Independent small chart

[The proof](small.tex) uses the normalization in
[small-formula.md](../uniform-continuum/small-formula.md).
It covers \(0\le B\le W\le1\) and \(5/3\le t\le3\).
Every zero has positive determinant, positive \(D_W\) and negative \(D_t\).
The match to the remaining charts is a separate step.

From the review directory run the following with C++17, pkg-config, MPFR and GMP.

~~~sh
sh uniform-origin/replay.sh
sh uniform-origin/replay.sh --quick
~~~

The default MPFR run and the optional outward binary64 run both passed
with 38 accepted boxes. See [mpfr.log](mpfr.log) and [quick.log](quick.log).
The shared dependency is [directed.hpp](../uniform-binary/directed.hpp).
This is a computer-assisted analytic proof. No Lean formalization is claimed.
