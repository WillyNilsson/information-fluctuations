# Independent audit of the all-parameter upper arc

I found no blocking defect in the proof through averaging and equality. This was an independent mathematical audit of the main text and the smaller-coordinate appendix. I wrote the prior appendix, so my check of that part is a self-review. The lower-branch theorem and its separate computation were taken as inputs. This review does not address novelty or constitute a Lean proof.

The versions checked have these SHA-256 digests.

~~~text
bcf1b408bf35bec721961dd43aa06902b9381840e230c497a11232789507cc4b  uniform-transition/full.tex
aefbf44b24d3852aad19fadcf771a6784fe3001108361693ee2338bc34b46497  uniform-partner/body.tex
95d405527ced4597ca46a6f97e14128665a1fdc5b9497f447114cd6707d8e922  uniform-transition/constants.py
0985f950517e5200e0414047f8681a66f3263ab8ed27023dd60d0c88d40e6899  uniform-partner/constants.py
~~~

From the review directory I ran the following, with 12, 13 and 18 passing rational checks respectively.

~~~sh
python3 -B uniform-transition/constants.py
python3 -B uniform-partner/constants.py
python3 -B uniform-prior/budget.py
~~~

* The loss identity retains absent rows, since the missing unit of \(D\) is exactly \(a_i^2 D_i\). Differentiation of \(QW_\lambda\) treats \(u,\beta\) as fixed. In the bound for \(-\Theta'\), one needs the subtraction of \(c\eta\) to absorb the extra \(2\eta(c-1)/.88\). The actual formula does this. The restriction \(\epsilon\ge4\eta\) applies throughout the path to \(\widehat\eta\), and the admissible positive deviation bound increases on this path.
* The large-coordinate expansions follow by subtracting the common tangent at \(l,v\). In the small-error proof the endpoint \(u=3\) has strictly positive unpenalized difference by \(j(3)-.18-.48>0\). At the join one may assume \(a\ge0\) in the upper estimates for \(\Delta\), since \(\Delta\ge0\) there. Both points could be said explicitly.
* The smaller-coordinate argument covers \(u=0\) by continuity. For arbitrarily small \(l\) the bound on \(\alpha\) comes from \(\epsilon\le4\eta\) and increasing \(\eta k\). No fixed bound on \(k/n\) is needed there. The split \(H=\max(.007,.18\epsilon)\) suffices for the negative-slope, negative-deviation case. For positive deviations \(R/y=\phi(y)-\alpha y\) is concave. The endpoint test for the truncated range uses \(M=n(1-\epsilon)/\epsilon\) and \(\alpha=k/(M+n)\). In the last case the lower bound \(L\) is fixed before maximizing in the free \(\epsilon\), so no independence assumption on \(\alpha\) is required. The sign of the log derivative of \(y e^{-2L}\) can only change from negative to positive by convexity after multiplication by \(y\). I checked the rational exponential bounds and derivative signs directly.
* In averaging, the distinguished coordinate at \(\epsilon\ge .98\) is covered by the unused share of \(S\) in the smaller-coordinate sum. The term in \(D\) is absorbed using \(S/d\le P\), with no assumption that the competing channel already wins. The uniform posterior is excluded at the join by mean entropy, and each informative type then has mass \(1/d\). With only \(d\) outputs the argument on vertices controls the totals on identical active rows. Uniformity of the full prior is asserted only under the input budget and positive capacity. At zero capacity the prior need not be uniform.
