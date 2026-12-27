# Independent review of the shifted and finite-band comparisons

**Verdict.** I found one overstated numerical margin in the shifted proof and a scope issue in the application of the bands to unreduced laws. The margin has been corrected in the source I last read. A direct argument below removes the extra price hypothesis where it was used. I found no remaining mathematical contradiction in these comparisons. The short all-low argument remains conditional on its signed high-pair and floor inputs. Those inputs were outside this review.

### What was reviewed

I checked [shifted.tex](../uniform/shifted.tex), [wide.cpp](../uniform/wide.cpp), [bands.md](../uniform/bands.md), [band.cpp](../uniform/band.cpp), [bands.py](../uniform/bands.py), the three notes [short](../uniform-low/short.md), [middle](../uniform-low/middle.md), [signed-low](../uniform-low/signed-low.md) and their scalar checkers. Source hashes are in inputs.sha256. I also used the pressure, support, low-root and curvature formulas cited there. I did not repeat the expensive price grids. The supplied log records 170 positive endpoint uses. The current band.cpp pays a crossing penalty on the larger interval \([8,20]\) instead of \([9,20]\). Its file date was later than that of the recorded log. For a release, replay against the final source and archive both together.

### Corrections and extension

1. The range-3 center calculation in shifted.tex is \(5-1.12-3.12412441=.75587559\). Its rounded-down entry must be .75. I flagged the earlier 1.75, and the .75 entry now agrees with the log. This affects no positivity test.
2. In bands.md the cited price-averaging equality \(A=P/P'\) is immediate for a singleton high. For the application with slack it is enough to reduce weights first while preserving slack. Then \(A\le\lambda\) forces \(\lambda>100\) at \(s\ge50\), by the argument below. For an original slack law one can even choose the largest supported high in each column. At fixed prices, increasing a high within a column increases its multiplier and every other low coordinate on that row. The matrix of centered high rows transposed has positive diagonal and nonpositive off-diagonal entries. Group the original high masses by column into a vector \(m>0\). Replacing all highs by the largest in each column gives a matrix \(M\) with \(Mm>0\), since the slack row is strictly below one. Thus \(M\operatorname{diag}(m)\) is strictly row diagonally dominant, and its inverse is nonnegative by the geometric series after positive diagonal scaling. Solve for positive masses balancing the slack row, normalize, and use contact to see that this new law still maximizes. Its prices agree with the old ones by stationarity at the slack row.
3. **A simpler extension also covers laws without slack.** In bands.md allow just \(\lambda\ge3\) at every \(s\ge6\). The only new case is \(s\ge50,\ 3\le\lambda<100\). At each node take the effective \(b^+\) and \(y=t-2\). If \(y\le b^+\), replacing \(W_2\) by \(\lambda-1\) already gives an upper bound because its coefficient is nonpositive. Otherwise
   \[
    K=(1-b^+/y)W_2+(b^+/y)W_t
   \]
   is convex in price with \(K(0)=0\), so \(K\le\lambda K'\). Also \(\Delta'/\Delta=1/A\), with \(A=H+u-s\). We have \(H>s+\lambda\) since the residual at \(H=s+\lambda\) is
   \[
    2s+\lambda-2-s\log(s+\lambda)<0.
   \]
   It decreases in \(s\), increases in \(\lambda\), and is negative at \(s=50,\lambda=100\). Hence \(A>\lambda\), and \(K/\Delta\) increases up to price 100. At 100 the existing majorant is valid. The code checks that majorant for the entire ray from three, including the value at 100. This uses the price supremum separately at each node, which is legitimate since the chord comparison in \(k\) precedes this bound. The far-tail bounds only need \(W_2+.24\le\lambda\) at prices at least three. No new interval run is needed for this extension.
   
   The dimension-independent arguments in Sections 2–3 of [relaxation.md](../uniform-small/relaxation.md) give \(s>6,\lambda>3\) at every relaxed high and exclude a binding all-low row. Those two sections do not use the subsequent numerical restriction \(k\le423\). The count is unchanged by repeated highs. Thus the finite-band upper bound on \(2+R(k)\) extends to all relaxed optimizers.

### Adversarial checks

* In the shifted comparison I recomputed \(C L F\le K_t/x\) and the displayed lower bound \(D\). The constant term from \(\log a\) and the \(q\)-terms cancels the leading \(hL^2 e^{-L}\) term. Completing squares in \(R,P_0,T-P_0\) gives the implemented denominators. In the center the coefficient loss in range 3 is at most \(1.011(.12)\), leaving more than .222. The ranges with \(\theta=.8\) and increasing \(h\) have different left-end tests. The interval core handles \(p=2\) on the costly side even in a straddling box. The sentinel for \(L=\infty\) uses the sign of \(2r-1\) before any unbounded reciprocal. The cuts in \(p,r,w\) cover the stated closed ranges.
* In the finite bands \(q=k/b\) has lower curvature greater than \(-1.12/k^2\), giving the positive .14 correction. For opposite monotonicities the product of interpolants dominates the interpolant of the products, which has the right sign for the correction. I checked the seven rounded knots plus the indicator threshold at all 170 node uses. The minimum distance to an integer exceeds .000024, comfortably above the rounding of the 53-bit operations. For example even 30 successive relative errors of size \(2^{-51}\) at values below 25000 cost less than \(10^{-8}\), and the subtractions in the positive scale have relative conditioning below two. The knot sequences are nondecreasing. All 20 bands meet without gaps, and the last extends through \(L=10\).
* At a price corner the directed numerator is convex in the partner multiplier, with its positive part also convex. The second derivative of the price majorant is \(b^+u/(t-2u)\), decreasing in price. The left quadratic uses the largest backward second divided difference, and the right test uses \(\Delta''>1/2\). The remaining left intervals use a tangent for the denominator and a chord for the numerator. In the direct fallback \(H>s+2y/\xi\) implies \(\xi\Delta>y\lambda\), covering the whole tail. The interpolation corrections for \(g(s)(s-2)\) use the positive part of \(B'-t\). At 50 the neighboring slabs cover the discontinuous cost. At the two crossing boundaries the rectangle inside the crossing set includes its endpoints.
* For \(L\ge15\) I checked the two ranges of the \(Y\)-estimate, including the positive square-root branch \(e^z>10Z\), and the \(.68^2Y\) adjustment. For \(10\le L\le15\) I checked the concavity test at fixed \(H,w\), the sign of the discarded-row sum, and the reduction to \(K(T,y),K(y,y)\). A weak row paired with a nonweak partner pays only \(K(T,0)/2\) after symmetrization, covered by the first grid cell. This factor of two matters. The clipping and count remain valid with an arbitrarily negative all-low multiplier.
* In the short range I checked the signed mass substitutions, the two branch tests at \(s=9\), the least price and large-price bounds, and the \(p_0h_0\) error at origin. For the line substitution the fact \(d_0\ge\mathbb E_\pi\min(1/1.315,b/y)\) holds also at \(v<b\), since the missing high mass in \(x\)-units is at least \(b-v\). The residual error at \(s\ge50\) costs at most \(1.24(.0000045)/2<.000003\), plus half the negative part of \(\delta\). The extra-high proof and the scalar iteration replayed. The smallest certified budget difference exceeds .00059. The final deletion uses the adverse endpoints \(S=.46,\ I=.015,\ p_0=.04\), and they suffice. In this application the common .12 floor coefficient can be increased only with a common adjustment or a separate proof after weighted averaging. Bounds from a single other dimension alone would not justify these inputs.

### Replays

From this directory run the following. Logs [nodes.log](nodes.log) and [replay.log](replay.log) record the checks. The C++ tests used Apple Clang 17, MPFR 4.2.2 and GMP 6.3.0.

~~~sh
set -eu
python3 -B nodes.py
cd ../uniform-low
python3 -B signed-low.py
python3 -B short.py
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
for src in middle additional; do
  c++ -std=c++17 -Wall -Wextra -pedantic -O2 -ffp-contract=off -fno-fast-math "$src.cpp" $(pkg-config --cflags --libs mpfr gmp) -o "$build/$src"
  "$build/$src"
done
~~~

This is an AI mathematical and code review, separate from Lean and from independent human verification. I previously wrote the uniform Lean algebra package and the centered relaxed comparison used in the extension.

