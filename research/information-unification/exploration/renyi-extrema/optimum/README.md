# The classical coefficient at small capacity

Start with [the proof](optimum.pdf). The companion note in the parent folder gives bounds for other alphabet sizes. The exact numerical evaluation here is for at most three inputs and three outputs, with Rényi order two and natural logarithms. This is a working result intended for scrutiny before a possible revision. The previously published version is [certXiv:2612.00086v4](https://certxiv.org/abs/certxiv:2612.00086v4).

The proof first shows that the limiting ratio exists for all fixed finite budgets and orders between one and two, excluding one. In the ternary case at order two, a rare output and the two small opposite changes in the bulk attain the optimum in the limiting model. The rowwise rescaling construction realizes the objective through every sufficiently small positive capacity. The limit does not give the optimum at a particular positive capacity.

## Reproduction

Run in this directory with Python 3.10 or later, assertions enabled. The tests use the standard library. Tectonic is optional for rebuilding the manuscript.

~~~sh
python3 -B check.py
python3 -B root.py
python3 -B channels.py
python3 -B alternate/compact.py
tectonic optimum.tex
~~~

* The proof splits the range of possible scales. The prices and checker cover the bounded rectangle. Each row of prices.txt gives four integer endpoints and two integer prices. Prices were found by floating-point polygon clipping and recursive subdivision. The checker verifies the tiling, the logarithm bounds, the coordinate enclosures and the final inequality without relying on the search. An initial search truncated the positive root at 10 and was rejected by the integer check. The distributed table uses the corrected search and passes. The certified bound below 2.3223 concerns only this region.
* The remaining regime has an analytic proof. The root checker uses rational inequalities and directed log bounds to locate the unique maximum on H at least 10. Run it in the same folder as check.py. Its enclosing decimals concern the full ternary slope.
* The channel calculation is a separate numerical illustration using 85-digit arithmetic with rounded optimizer parameters. It checks row sums, the output distribution and the equal-divergence condition. These numerical examples carry no certification of optimality.
* The alternate folder contains a second implementation for an overlapping regime of the two-rare-column estimate, with an independent subdivision argument. It shares analytic ideas with the primary proof. Its stated 0.322 is a gain over 2 on its compact range only.
* The proof and code were checked by AI. There is no new Lean replay, independent human review or claim of publication priority. The referee of v4 contributed the column estimate and a three-output construction that motivated the investigation. The general upper and lower bounds in the companion note are separate from the exact ternary calculation.
