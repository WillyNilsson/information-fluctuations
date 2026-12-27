# Mathematical review of the binary-input bounds

I reviewed [binary.tex](../uniform-binary/binary.tex) beginning with SHA-256 prefix **89fc450d75c2**, then checked the clarification in **999e2150531e**. I found no gap in the main theorem, the stated strictness, the two-output result or the counterexample. My one requested qualification, restricting the centered unit-variance argument for maximal correlation to positive capacity, is in the revised version. If the maximizing prior is pure there need not be such an input function.

This is a proof review within the project. It does not evaluate novelty or independently check the references, and does not rely on the older numerical files next to the paper.

## Upper bound

1. Equal row divergences follow from differentiating mutual information at the maximizing prior. The posterior construction gives row sums one, and replacing the input law gives \(I(P',W)=C-D(P'W\Vert Q)\). Strict capacity positivity excludes a boundary maximizer. In the prior lemma \(G''\) has sign \(q-z\). At \(p=1/e\), the possible further zero at 1 cannot carry mass if the other zero is \(p\) and the mean is \(p\). This validates the domain \(R<e\), including the use of posterior zeros.

2. In the support-plane argument a limiting unit normal with last coordinate zero remains usable. An affine dependency vanishing on a whole interval would force the quadratic \(z(1-z)D''\) and then all four components of the normal to vanish. Three contact points would force strict negativity of this convex quadratic at the middle contact. The two outer contacts may include 0 or 1, since convexity between any two equal zeros of a nonnegative function would force an interval of zeros. The compact hull really gives a finite posterior law.

3. For the two-output reduction I obtain \(y(1-y)(\log\chi^2)'=g(u)-g(v)\) with the signs as printed. For instance \(y(1-y)/(b-y)=y+1/(e^v-1)\) cancels the opposite terms from the lower root and the denominator. The endpoint \(1-e^{-C}\) gives the Z-channel, and \(1/2\) gives the symmetric channel. Distinct posterior values correspond to distinct output groups, and merging or splitting identical posterior labels preserves the product likelihood law.

4. In the stop-loss comparison the difference of the expected positive parts is convex on the two-point reference interval, and is nonnegative outside it. Thus the negative set between the two crossings is one interval. The chord of \(k\) is on the required side both inside and outside, and its intercept cancels by the common entropy integral. A strictly positive chord slope gives strictness when the second moment is smaller. If the difference vanishes identically the two laws already agree. At zero, monotonicity of \(k\) gives a fixed sign of \(f''\) locally, so continuity plus the integrated Taylor remainder suffices for absolute integrability of \(t f''(t)\) there.

## Lower bound and limiting cases

I independently differentiated the endpoint functional of the hinge family. With \(A=bc\), the contribution of the tilt to \(pJ''\) is \(2A-bw/p=A+(A-b)/(2p)\). The nonlinear term is \(ps^2-s\) on \(ps\le1\) and zero otherwise. The constants imply strict positivity, and \(J(1/2)=J'(1/2)=0\) gives strict endpoint signs for all nonuniform priors. At the interior zero the multiplier of \(b\) in the second derivative is \(1-2(c-1)(p-1/2)^2/(pq)\le1\). The weighted second derivative is concave, so the two tails are handled by chords. These steps imply the claimed posterior support at equality.

The slope measure for the general \(k\) can be infinite near zero. Applying Tonelli to the signed remainder separately on each side of one resolves this, because every difference \(\min(t,s)-\min(1,s)\) has the sign of \(t-1\). One must keep this difference together, as the paper does. Every hinge has the same equality case, and nonconstant \(k\) gives a nonzero measure, including a possible terminal atom.

Finally \(k'(r)=\alpha(\alpha-1)^2r^{\alpha-2}\) for the powers, so the lower and upper moment inequalities keep their direction below one. Only the subsequent divergence transformation reverses them. Under the joint symmetric law the two logarithms have probabilities \((1\pm x)/2\), which gives the displayed variance. In the Z-channel expansion the rare contribution is exactly \(y p^{1-\alpha}\). The common-output linear term vanishes by normalization. Since \(y\sim C\) and \(p\to e^{-1}\), this yields \(e^2-1>6\) at order three. The two boundary capacities follow directly by independence and perfect recovery.
