# Audit of the high-capacity theorem

I found no blocking mathematical error in [highcap.tex](highcap.tex)
or [constants.py](constants.py) at SHA-256 prefixes
`4c095e08d39a` and `5051819de197`.
The proof of the unequal-prior loss is for an input bound. In the
output-only case inputs can split, and that loss should remain stated
only for the input restriction. This distinction is already in the
theorem.

I ran `python3 -B constants.py` successfully. All 13 checks passed.
I checked the following arguments separately, including the signs of
the weighted estimates.

1. The row identity follows from differentiating the mutual information
   formula at the active prior. Under (1),
   \(\delta\le9/(128d)<\log(d/(d-1))\) enforces exactly \(d\) active
   rows. This step is essential for (5). Substituting
   \(\mathbb E u_i=p_i\) yields
   \(d-M=\sum_i\mathbb E b(u_i)/p_i\).
2. The bounds on \(P\) and \(dP\) use different inequalities.
   Respectively \(dlL^2<1/9\) and \(d^2lL\le1/16\) suffice.
   The tilt bound uses \(2dP/\lambda\le5L/57<L/11\).
   The constant \(L^{3/2}e^{-L/2}/4\) decreases after \(L=3\).
   The second exponential remainder decreases for \(L>11/3\).
   At \(L=8\) their respective upper tests are valid.
3. At \(l\) and \(v\), \(g\) has value \(-vl\) and slope
   \(\lambda-v-l\). The weighted linear remainder at a posterior
   with largest index \(k\) is
   \((\lambda-v-l)\sum_{i\ne k}(a_k-a_i)\Delta_i\), with the
   sign used in the proof. For a coordinate equal to zero the
   displayed entropy remainder and its quadratic lower bound
   still hold by continuity.
4. Away from the vertices the total entropy correction is bounded
   by the sum of the negative prior deviations times the largest
   coordinate entropy. For the leading coordinate this uses
   \(h(1-\epsilon)\le\epsilon\). The \(F\) test uses concavity on
   the lower half and monotonicity on the upper half. Its bracket
   at \(\epsilon_0=\lambda/12\) has derivative
   \(1/2+7/(12L)<1\) in the upper envelope used there. The strict
   margin \(\lambda^2/96\) pays the vertex loss \(\lambda^2/384\).
5. Near a vertex, Cauchy applied to the sum of the small deviations
   gives the factor \(2(\epsilon_0+\eta)\) at the high coordinate.
   The retained entropy coefficient exceeds \(\lambda/2\).
   After exponential minimization the term \(d a_k^2\) must be
   averaged with the near-event indicator. Its contribution is at
   most \(1.1\sum a_i^2\) by the posterior means. A bound based on
   a freely chosen high index would not give (8).
6. The reciprocal comparison \(1/(1+a)\ge1-a\) is valid for both
   signs. In the final average, the identity
   \(\lambda\delta+\theta=dl+2\eta(v-l)\) follows from
   \(\delta+\log v=\eta\log(v/l)\). The net retained coefficient
   \(6/13-1/11-3/128-21/160\) exceeds \(1/5\). Multiplying by
   \(d\) converts the average of \(a_i^2\) to the sum in (3).
7. With all \(a_i=0\) equality needs a posterior of the displayed
   symmetric form at every used output. The weights on its high
   positions are forced by the posterior means. The converse follows
   by substitution. For the output-only assertion each active row
   occurs at a vertex of a fixed-output-law decomposition. Those
   vertices already use all \(d\) outputs, so no additional splitting
   of outputs is possible. The only possible active rows are copies
   of the symmetric rows, one choice per high position, and the total
   prior per group is \(1/d\).
8. The endpoint comparison at \(L=8\) is tightest at \(d=3\), where
   it requires \(e^8<3072\). The alternative boundary gives
   \((d-1)/(16d^2)>1/(64d)\). At full capacity perfect recovery
   with the uniform prior gives \(M=d\). The derivative formulas
   follow from \(C'=-(d-1)\log(v/l)\) and
   \((\log(v/l))'=-1/(vl)\), and have the claimed signs. The
   remainders for the rational exponential checks are valid because
   after the degree-41 term all subsequent ratios are at most \(x/42\).

The proof gives a sufficient interval. The row-activation argument
cannot by itself extend all the way to the tangent point
\(l=1/(d(d-1))\). In that larger range an active-set argument must
allow rows of zero prior until the objective itself excludes them.
