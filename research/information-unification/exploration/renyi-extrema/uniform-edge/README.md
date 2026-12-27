# Endpoint transitions for binary Z-channels

The [seven-page proof](edge.pdf) gives a single analytic threshold for the one-sided derivative at the Z-channel of fixed capacity. The [body](edge-body.tex) is included in [edge.tex](edge.tex). The moment order is α = 1 + t.

The threshold starts at t ≈ 2.493753530376, falls to a unique minimum t ≈ 2.473362321196 at capacity 0.12068134262 nats, then increases to infinity. Thus at order 3.48 the Z-channel is strictly locally maximal exactly for capacities between about 0.05304451645 and 0.18434039917 nats, including both ends. This local statement applies with arbitrary finite output alphabets through order four, using the [fixed-prior theorem](../uniform-order/order.tex). Beyond order four the derivative calculation still holds in the binary-output family. The global optimum requires a separate interior analysis.

For the proof replay use C++17, pkg-config, MPFR, GMP and the neighboring [interval library](../uniform-binary/directed.hpp). For the independent numerical diagnostic use Python 3 and its decimal module. Run in this directory.

~~~sh
shasum -a 256 -c SHA256SUMS
sh replay.sh
python3 -B direct.py
pdflatex -interaction=nonstopmode -halt-on-error edge.tex
pdflatex -interaction=nonstopmode -halt-on-error edge.tex
~~~

The [directed proof](edge.cpp) passed [13 bracket intervals and 940 terminal boxes](edge.log). The [independent diagnostic](direct.py) solves both divergence constraints and finite-differences the four-atom moment. Its [six checks](direct.log) confirm the asymptotic correction and two tiny gains, including one near 8.25 × 10⁻⁴⁷. The directed proof does not depend on these numerical diagnostics. The second local pdfLaTeX pass completed without warnings. Check the original hashes before rebuilding, since PDF metadata may vary.

No external review, Lean verification or publication has been performed.
