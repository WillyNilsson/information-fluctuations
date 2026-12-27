# Saturated profiles for four and five symbols

**Verdict.** I found no gap in the saturated-profile exclusion for order two. Every finite saturated profile has gain strictly below the relaxed optimum. There is no uniform gap over all scales. One endpoint in the integer certificate reaches the direct threshold exactly. Strictness there comes from the explicit lower witness.

This review covers the saturated part of [higher.tex](../higher/higher.tex), [bands.cpp](../higher/bands.cpp), the interface with [transfer.tex](../higher/transfer.tex), and the starting witnesses in [examples.py](../generalization/examples.py). I treated the limiting profile representation and the separate determination of the relaxed optimum as inputs. This review makes no claim about larger alphabets or other orders.

## Coverage and the transfer condition

Write \(n=d-1\), \(k=n-1\), \(v_i=1/\sqrt{s_i}\) in nondecreasing order, \(S=s_1\), and \(u=\sum_{i>1}s_i\). Some row has sum of ratios at most \(n\). On this simplex the convex cost is bounded by the largest vertex cost. Since \(\varphi(n)>1\), this implies \(1\le n\log(n)S\). I checked \(n\log n<6.25\) for both dimensions, so the first parameter is strictly below 2.5. Positive finite parameters suffice. The zero endpoint only encloses a limiting case.

I reconstructed the multisets of band indices from the 26 cut points independently of the recursive traversal. With 10 possible starting bands, the count is \(\binom{26+n-1}{n}-\binom{16+n-1}{n}\). The instrumented run matched these sets exactly with no repetitions. Each of the 25 finite bands was covered by ten contiguous subintervals, and the final band extends to infinity.

| Saturated columns | Sorted tuples | Direct | Transfer | Unresolved | Minimum certified slack in \(1/4-u\) on transfer tuples |
|---|---:|---:|---:|---:|---:|
| 3 | 2,460 | 1,888 | 572 | 0 | \(1/324\) |
| 4 | 19,875 | 16,759 | 3,116 | 0 | \(11/63504\) |

For each transferred tuple I recomputed the upper bound on \(u\) as the exact sum of \(10000/t_i^2\) using the integer left cuts of the remaining bands. Each such cut was positive. The first band's upper cut was at most 100, hence \(S\ge1\). This separately verifies both hypotheses of the transfer theorem. In the program, a remaining zero cut contributes one to the screening sum, which automatically prevents transfer.

The transfer theorem gives gain at most \(R_s-3/(16000S)\), with \(R_s\le R(k)\). Its low-row estimate has residual \((3/4)^2/6-.66\cdot3.15(3/4)/36-.05025=3/16000\). On a high row the interpolated endpoint deficit at zero contains the extra nonnegative term \((1-\theta)s_i b_i\), and the bound \(1-\theta\ge.6(1-z)\) is needed when paying for the other low columns. I reran [transfer.py](../higher/transfer.py). All 403 intervals passed, including the unbounded tail. The smallest certified high-row residual exceeded 0.000756943. The loss must be allowed to depend on \(S\). Splitting the relaxed low atom over centered displacements of the extra column permits gains tending to \(R(k)\) as \(S\) grows.

## Direct bound

At fixed column prices the row objective is maximized on a compact cost-one set. Two positive displacements cannot occur at a maximizer. For \(r=1+vz>1\) the second derivative of \(G=z^2-2c-Pz\) with respect to cost is
\[
  G''(c)=\frac{v^2(2\varphi(r)+Pv)}{r(\log r)^3}>0.
\]
Transferring cost between two such entries would make the candidate an interior maximizer of a strictly convex function. Continuity extends each high-branch chord through cost zero.

A price level selects the same price for every row of the law at the given scale. Different columns may have different prices. The tilt \(\mu\) may vary with the high index and cost cell, because it multiplies the exact cost identity. I checked the common final price levels directly, without assuming that the level-search heuristic is monotone. The all-low test uses a single tilt across all columns. Each high-cost interval uses a single tilt at its two endpoints.

For \(v\ge50\), the true cost-one high root \(P\) gives \(z^2-Pz\le0\) on the high branch. The ratio \(P/v=(H-1)/\varphi(H)\) decreases with \(H=1+vP\), and \(\varphi(501)>2500\) gives \(P/v\le1/5\). On the low branch \(-z\le1/v\) and \(c\le1/v^2\). These imply the final-band entries without any finite cap on \(v\).

## Independent numerical replay

I compiled the original checker with Clang C++17, MPFR 4.2.2, GMP 6.3.0 and undefined-behavior sanitization. It passed. A temporary second build recorded the proposed root brackets, low domain caps, envelope arrays, tuple classifications and final price levels. A separate Python replay used integer arithmetic and NumPy for the table comparisons. It took those proposals and checked the following facts independently. The temporary instrumentation left the reviewed source unchanged.

1. For logarithms I reduced rational arguments by exact powers of two to \([1,2]\), used \(Q=2^{196}\), and summed the odd series through power 135 with downward integer rounding. For \(w=(r-1)/(r+1)\), the next odd power uses the exact rational factor \(w^2\) followed by a floor. The propagated error stays below \(9/8\) grid units since \(w^2\le1/9\). Each term loses at most \(13/4\) units. The omitted tail is below one unit, so 256 units suffice for each reduced logarithm, including \(\log 2\). I accounted for the sign of the reduction exponent.
2. I checked both cost inequalities at the proposed high brackets, every low cap, and all 112 low tangent segments per subinterval. Endpoints beyond the physical domain use only the affine tangent, with its evaluation coefficient allowed to be negative. Of 65,795 nonzero-parameter scalar evaluations, 193 had that negative coefficient. These exercise the rounding reversal in the MPFR implementation. The zero-parameter tangent is rational. Shared endpoints use the smaller tangent bound. For \(\mu<-2\) I rounded the cost cap directly upward once, replacing the implementation's two conservative roundings.
3. I recomputed all \(26\cdot241\cdot(21+45)=413{,}556\) entries. Of these, 409,700 were identical, 3,856 alternative enclosures were tighter, and none required a larger upper bound. The integer product ranges fit signed 64 bits. In particular \(v^2\le2.5\cdot10^{17}\) in scaled finite-band arithmetic, \(|vw|\le10^{17}\), and the low product \(|(2+\mu)D\,L|\) is at most \(22D\cdot5D\), where \(D=10^7\) and \(L\) is the stored tangent bound.
4. Using the original, wider tables, I minimized the larger of each pair of endpoint scores over all 45 tilts. This checks every accepted price assignment without replaying the price search. The total includes one all-low test and \(20n\) high tests per direct tuple.

| Saturated columns | Direct tests | Largest scaled upper score | Scaled threshold | Exact ties |
|---|---:|---:|---:|---:|
| 3 | 115,168 | 6,281,594 | 6,281,600 | 0 |
| 4 | 1,357,479 | 9,199,100 | 9,199,100 | 1 |

The tie uses zero-based band indices \((5,10,13,15)\), levels \((101,122,134,142)\), and the second column high on \([.900,.925]\). At \(\mu=2\) the two scaled totals are 9,138,774 and 9,199,100. An implementation requiring a strict direct threshold would need to revisit this case.

I also reran [inputs.py](../higher/inputs.py) and independently enclosed the two witnesses after rounding the ratios down to the \(2^{-32}\) grid. Both have positive masses, a strictly slack low row and exact balance by construction. The gains exceed 0.628169823789193 and 0.919917956006517 respectively. Thus the comparisons with 0.62816 and 0.91991 are strict even at the tied endpoint.

The SHA-256 digest of the reviewed [bands.cpp](../higher/bands.cpp) is `08b81c59ae7c1cd79d6a2bc191c9c98483698362cbbc640566eb574dd171730c`. The shipped replay command is `sh higher/replay.sh --sanitize` from the directory containing `higher` and `generalization`. It reruns the original certificates. The independent cross-check above was a separate review run.
