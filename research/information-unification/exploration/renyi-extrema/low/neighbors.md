# The next four dimensions

**Result.** With the hypotheses of [the endpoint theorem](endpoint.pdf), for every integer \(425\le d\le429\),
\[
 K_1(d)=B_{d-1}=\frac{d-2-1/(d-2)}{\log(d-2)}.
\]
At \(n=d-1\) the maximizing reduced law is uniform over the permutations of \((n-1,1/(n-1),\ldots,1/(n-1))\), at common scale \(1/[(n-2)\log(n-1)]\). The theorem about the first equality at 425 does not use this extension.

## Proof

Use the endpoint theorem at 425. Here are all changes needed to repeat its proof at \(425\le n\le428\). The unrestricted reduction through \(d=552\) in [reduction.pdf](../extreme/reduction.pdf) forces \(n\) columns at an optimum. There is also a convenient dimension-independent shortcut at the end. Deleting any strictly negative column from a saturated \(n\)-column optimizer is impossible. The remaining law is feasible with relaxed costs in \(n-1\) columns. At fixed scales reduce the weights preserving means and maximizing gain, using at most \(n\) rows. One scalar coordinate fills the slack by signed square roots. Split at most one mass to balance this coordinate, giving at most \(n+1=d\) rows and a strictly better feasible profile. This is the construction in Section 1 of [crossover.pdf](../all-d/crossover.pdf). Thus the strict upper bound on the smaller relaxation at 423 need not be recomputed at later dimensions.

**Signed comparison.** In Sections 2–5 of the reduction use \(B=B_n\), \(c_{\rm sat}=B/n\), \(r=n-1\), \(l=1/r\), \(\lambda_*=r+l-2\), \(d_*=B\varphi(l)/[(1-l)(r+l-B)]\). All knot values, clipping coefficients, positive-part rules, shifted price cutoffs and unbounded-tail constants stay fixed except the two subdivision points immediately beside \(B\). The Hessian argument translates the central high from 423 to \(r\). The interval of inactive clipping is \([r-4,r+4]\) and its interior test highs are \(r\pm3\). The new knots \(B_{\rm lo}-.007,B_{\rm hi}+.007\) are used solely for partitioning. The central box test still requires both coordinates inside \(B\pm.01\). The coefficient \(\beta(B)\) is unchanged, and the same central equality and gradient identities follow by substituting \(s=t=B,H=r,u=l\). The original quadratic coefficients pass each Hessian test.

The [rational checks](margins.py) give \(c_{\rm sat}>.1647\), \(.194<d_*<.196\), \(69.9473<B<70.50\). Thus the unclipped coefficient still lies in \([.13,.27]\), checking its endpoints on each slab. In the [negative-axis proof](../negative-axis.md) replace the lower intercept .135 by .134, still above .13. The upper derivative bound .091 and larger intercept .67 persist. The adjustment requires \(H<3.1s\) for \(s\ge12\) since \(1.03c_{\rm sat}(3.1)(2.1)>1\), and hence \(s<180\) by the high equation. The coarse tail estimates remain valid with \(c_{\rm sat}>.1647,B<70.50\), including the .585 and \(.69s+1700\) tests rerun directly. All ordinary, small-price, adjusted, intercept and central tests were repeated with the new parameters. This proves the all-high case and supplies the high-pair inequalities for the mass bounds.

**Supported low row.** The argument of [support-audit.md](../support-audit.md) giving \(s_0<2\) uses only the single-column estimates, which are unchanged. In [low-support-review.md](../low-support-review.md) and [range.md](range.md) one may still use the same numerical mass bounds and price bounds. Indeed \(\bar s\le n^2/\varphi(n+1)<84.33\) and \(84.33+.067(6.5)<85\). The two denominator constants 9.74 and 85 used for the origin therefore remain valid. The least-price estimates, charge lemma and deletion certificate have no further dependence on \(n\).

**Weighted comparison.** Put \(b=B-2,c=b/(n-1)\) in the endpoint proof. Use \(|M|=n-1-N\). Here \(c>.1604\) and \(b\ge B_{424}-2\). The additional-high test of Section 3 is monotone in these two lower bounds considered separately. Increasing \(b\) only improves the lower bound on \(d_0\) and decreases the quantity being bounded for \(G\ge0\). The stricter price test with \(c=.1604\) passed on 6,257 boxes. Section 4 was repeated for each \(b,c\), using the original knots of the new comparison, including the tail. The estimate \(v<83\) follows from \(84.33-2+.21<83\). Hence the factor .79 in the aggregate error still works.

**Final bounds.** With \(D'=S_2+D+D_*+e_*\), the first estimate \(e_*<.027\) gives \(v<68.6\). Use \(1.3 I\le D'+.01715\). As before \(D<.01\), then \(p_0\le.146+\sqrt{D'/1.88}\le.176+(625/141)D'\). Substitution into the same two branches forces \(N=0,D'<.00636,I<.0181\) by [margins.py](margins.py). This slightly wider numerical implication is checked by rational arithmetic. The exact constants in the Lean scalar implication pertain to 425. We still have \(v>67.93,\gamma_i>.128\). Off \([50,100]\) use \(\ell(s)>.00068\), so the probability of that interval still exceeds .86. The arguments giving \(s_i>20,q>.09,S<.45,p_0>.039,I/p_0<.54\) and the strictly negative column are unchanged. The deletion observation concludes the proof.

## Execution

Run the following from the directory containing this note. The generator works in a temporary directory, invokes a single compiler or test at a time and fails on any nonzero exit. The [four-dimensional log](neighbors.txt) collects the last status lines, with column count \(n\) in the first field and exit status in the third. The \(n=428\) test ran first and its summary was transcribed from that run. [The price log](price-log.txt) is separate.

~~~sh
python3 -B margins.py
python3 -B neighbors.py
~~~

These are dimension-specific proofs. No interpolation between different centers of the signed comparison is assumed.
