# Classical Rényi moments at Shannon capacity

## What the literature already gives

**Review date 26 December 2026.** The clearest contributions are the **sharp ternary coefficient for every fixed order in \((1,2]\)** and the **order-two optima with four and five symbols**. In each case the upper bound has to control the extra rare output. The general construction realizing the limiting optimization at every sufficiently small prescribed capacity and the upper estimate for growing alphabets with arbitrary optimal priors are also substantive. I found no matching theorem in the sources reviewed. This is a targeted comparison, not a finding of priority.

Three points change how I would describe the work.

* **Existence of a limiting slope alone is a consequence of known mathematics.** There is a short argument using the real exponential field and the boundedness in v4. The value, attainment in a finite model and recovery of actual channels require more.
* **The ordinary quadratic and rare-output limits have historical precedents.** Majani studied these regimes in 1988. The issue here is their simultaneous optimization under an alphabet budget and Shannon optimality.
* **A sharp order-two bound for either uniform marginal follows from the Curie–Weiss–Potts model.** It lies strictly below all three proposed lower bounds for \(d=3,4,5\). This gives a concrete test for purported overlaps and shows why an argument restricted to symmetric channels misses the examples.

I compared the supplied [fourth edition](https://certxiv.org/abs/certxiv:2612.00086v4) with the drafts on [the limiting optimization](optimum/optimum.tex), [all orders and higher dimensions](generalization/orders.tex) and [the uniform large-alphabet estimate](generalization/large-d.tex). The table also incorporates the subsequent [four- and five-symbol proof](higher/higher.pdf), which supersedes the earlier intervals at order two. The literature search does not independently certify their analytic or computational proofs.

## Which problem the comparison must preserve

Use natural logarithms. Write \(P_{ij}=p_iW_{ij}\), \(Q_{ij}=p_iq_j\), \(q=pW\), and \(r=P/Q\) on the support of \(Q\). Then

\[
 M_t=\mathbb E_P r^t,\qquad
 \frac{\log M_t}{t}=D_{1+t}(P\Vert Q),\qquad
 C=D(P\Vert Q)=\max_v I(v,W).
\]

Both alphabets have at most \(d\) symbols. The quantity \(S_t(d,C)\) is the supremum of \((M_t-1)/C\) over these experiments, and \(K_t(d)\) is its limit at zero from above. After deleting inactive inputs, **each** row satisfies \(D(W_i\Vert q)=C\). Equivalently, if \(z_j\) is the posterior input law given output \(j\), then \(r_{ij}=z_j(i)/p_i\) and \(\sum_j q_j z_j=p\). The posterior representation is useful, but a mean constraint on the posteriors alone omits the row equations.

Several alternate names lead to different optimization problems.

* The excess is \(t\) times the order-\(1+t\) Hellinger divergence in the convention of [Sason and Verdú, Theorem 9 and Eq. (179)](https://arxiv.org/pdf/1508.00335#page=26). Their likelihood-ratio comparison yields the same scalar factor \(g_t(B)\) if \(r\le B\), after converting to nats. The cap \(B=d\) fails at a general Shannon optimum, as [v4, Proposition 2.4](https://certxiv.org/abs/certxiv:2612.00086v4) illustrates.
* At \(t=1\), \(M_1-1=\chi^2(P\Vert Q)=\sum_i p_i\chi^2(W_i\Vert q)\). It is also the sum of the squares of the nontrivial singular values of the matrix with entries \(P_{ij}/\sqrt{p_iq_j}\), by the Frobenius norm identity. This connects to [principal inertia components](https://arxiv.org/abs/1405.1472). [Han and Niles-Weed, Definition 1.1](https://arxiv.org/pdf/2408.09341#page=3) and [Eldowa et al., §3.1](https://arxiv.org/pdf/2402.10282#page=10) maximize the chi-squared quantity over freely chosen input weights for a given family. Our weights must optimize Shannon information.
* In [Nakiboğlu, Lemma 14, Eqs. (23)–(24)](https://arxiv.org/pdf/1608.02424#page=10), Sibson information minimizes the Rényi divergence over output reference laws. Here the reference is the actual \(pW\). A result for the optimized reference requires an additional argument to apply.
* Even the requirement \(Q=P_XP_Y\) leaves a vastly larger problem if Shannon optimality is omitted. For the identity channel and a full-support input of entropy \(C\), \(M_1=d\) at arbitrarily small \(C\), while that channel has capacity \(\log d\). Thus a general joint-law comparison cannot give the proposed finite slope under only a mutual information constraint.

## Comparison with previous results

| Draft claim | Established overlap | Remaining mathematical issue |
|---|---|---|
| Existence of \(K_t(d)\) and an attained optimization independent of \(C\) | [v4, Proposition 3.5 and Eq. (33)](https://certxiv.org/abs/certxiv:2612.00086v4) give fixed-capacity attainment and a bounded ratio. Definability gives existence of the limit as explained below. | Classify all limits, including vanishing priors, and realize every admissible profile through capacities prescribed in advance. |
| One rare column suffices at \(d=3\) for all \(0<t\le1\) | [Majani, Chapter 1, Eqs. (1.10)–(1.11)](https://thesis.library.caltech.edu/4461/4/Majani_ee_1988.pdf#page=35) treats the leading mutual information of regular and vanishing-output perturbations. [Sason, Corollary 5](https://arxiv.org/pdf/1804.06334#page=29) gives the familiar quadratic local Rényi expansion along mixtures. | Compare the pure quadratic, one-rare and two-rare cases globally. The tangent at fixed upper ratio alone cannot exclude the last case. The all-order draft gives a scalar maximum, with uniqueness separately treated at order two. |
| Relaxations \(R(d-2)\le J_t(d)\le R(d-1)\) | Finite support under moment constraints is standard. See [Pinelis, Corollaries 4–5](https://arxiv.org/pdf/1204.0249#page=4) and [Guntuboyina, Saha and Schiebinger, Theorem 2.1](https://arxiv.org/pdf/1302.0336#page=4) for a related reduction of scalar divergence comparisons. | The \(k+1\) count for fixed scales is an elementary linear-programming fact. Attainment as scales vary, the single high coordinate per row, the unique possible slack row, its two-way split, strict dimension growth and the strict ratio bound use additional structure. |
| Growing \(d\), uniformly for \(0<C\le\log d\) | [v4, Theorem 4.1 and Eqs. (21), (24), (33)](https://certxiv.org/abs/certxiv:2612.00086v4) already give the fixed-\(C\) leading term, the scalar upper estimate and the erasure lower example. The uniform-marginal subcase also follows from earlier entropy extremizers. | The precise gain is removing the potential \(d^t/\log^2d\) term from the upper bound for **nonuniform** optimal priors. The uniform first-order estimate alone is much easier, by erasure below \(\log(d-1)\) and a symmetric channel in the narrow range above it. |

### Existence without identifying the optimum

For fixed \(d,t\), all finite probability constraints, the moment, and mutual information with the zero-cell conventions are definable using real field operations and exponentiation. The logarithm is definable as the inverse of the exponential. Optimality is a universal quantifier over the input simplex. For any real \(b\), the set of positive \(C\) where \(S_t(d,C)>b\) is specified by existence of an admissible pair beating that threshold. Hence this is a finite union of points and intervals by [Wilkie, *O-minimal structures*, definition and Theorem 5.2](https://eprints.maths.manchester.ac.uk/1745/1/Bourbaki_Wilkie.pdf#page=10). If the bounded slope had distinct upper and lower limits, a threshold between them would have to be crossed arbitrarily close to zero. A finite union cannot do this. This deduction uses the prior theory and v4. It does not construct an optimizer or a channel.

### The two kinds of vanishing information

[Majani’s dissertation](https://thesis.caltech.edu/4461/) separates perturbations with a positive limiting output law from perturbations with vanishing columns. Its [Appendix A, pp. 149–151](https://thesis.library.caltech.edu/4461/4/Majani_ee_1988.pdf#page=158) also considers higher-order perturbations. In those expansions a quadratic cost and a likelihood-logarithm cost arise in different limiting cases. The new profile instead sorts by \(q_j/C\), so even a vanishing output can be quadratic when \(q_j/C\to\infty\). It keeps both kinds of coordinates together, proves a dimension loss from row normalization, and controls columns with \(q_j/C\to0\) even at \(t=1\).

The [public v4 review record](https://certxiv.org/api/v1/papers/certxiv:2612.00086/peer-reviews) also matters. The first public weakness of the v4 review derives a positive lower bound on the KL-cost mass below ratio one and uses a tangent to improve \(g_t(d-1)\) uniformly. Credit that observation separately from the optimum. The supplied [companion note](renyi-note.tex) further credits the reviewer for a three-output lower example. I verified the public cost-mass argument in the supplied review metadata. I did not independently locate that three-output construction in the public excerpt.

## An exact comparison for three, four and five symbols

Suppose one marginal is uniform on \(n\) active letters. Condition on the other variable and write \(v\) for the conditional distribution of the uniform variable. For each such law, the contributions to \(M_t-1\) and \(I\) before averaging are

\[
 n^t\sum_i v_i^{1+t}-1,\qquad D(v\Vert U_n)=\log n-H(v).
\]

[Sakai and Iwata, Theorem 1](https://arxiv.org/pdf/1601.07678#page=24) show that the largest power sum for given entropy is attained by a vector with one large entry \(s\) and all remaining entries equal to \((1-s)/(n-1)\). This yields a one-variable upper bound on the ratio for every \(t\). Their scalar parameter describes a uniform-reference problem, whereas the two contact ratios in the ternary draft correspond to nonuniform marginals.

At order two one can evaluate the sharp uniform-reference bound exactly. [Gandolfo, Ruiz and Wouts, Eq. (2.3) and Theorem 2.3(v)](https://arxiv.org/pdf/0811.2735#page=3) summarize the critical minimizers of the Curie–Weiss–Potts free energy. At zero field and \(\beta_c=2(n-1)\log(n-1)/(n-2)\), the uniform law minimizes \(\sum_i v_i\log v_i-(\beta_c/2)\sum_i v_i^2\). Subtract its value from that at \(v\) and use \(\chi^2(v\Vert U_n)=n\sum_i v_i^2-1\). This gives

\[
 \chi^2(v\Vert U_n)\le B_n D(v\Vert U_n),
 \qquad B_n=\frac{n(n-2)}{(n-1)\log(n-1)}\quad(n\ge3).
\]

Equality holds also at the permutations of \(((n-1)/n,1/[n(n-1)],\ldots)\). The binary constant is \(2\) by the binary entropy second derivative bound. The constants increase with \(n\) since \(B_n=2\sinh(\log(n-1))/\log(n-1)\). Averaging therefore proves \(M_1-1\le B_d C\) whenever **either** active marginal is uniform. This is sharp as a comparison across capacities by taking the symmetric channel with the stated equality rows. It need not be sharp at a prescribed small capacity with both alphabets capped.

| \(d\) | v4 upper coefficient \(g_1(d-1)\) | Uniform-marginal ceiling \(B_d\) | Unrestricted slope in the supplied drafts |
|---|---:|---:|---:|
| 3 | 2.588699 | 2.164043 | \(2.32282914639\le K_1(3)\le2.32282914640\) |
| 4 | 3.086808 | 2.427305 | \(2.62816982421<K_1(4)<2.62816982422\) |
| 5 | 3.536099 | 2.705053 | \(2.91991795664<K_1(5)<2.91991795666\) |

The first two numerical columns are rounded for comparison. Thus the new lower examples beat every uniform-input or uniform-output channel, even allowing the latter to choose its capacity. The higher-dimensional draft isolates a unique maximizing profile at order two. Its symmetry concerns the rare columns and still allows both marginals to be nonuniform. I found no published calculation of their unrestricted small-capacity optima in this search.

### The uniform-marginal part of the large-alphabet estimate

The following deduction uses Sakai and Iwata’s fixed-entropy comparison. Let \(n\) be the number of active letters in the uniform marginal and \(L=\log n\). For the one-large-entry vector above, if \(s\le b<1\), the likelihood cap gives a ratio at most \(g_t(nb)\), whose normalization by \(n^t/L\) tends to \(b^t<1\). Thus along any sequence with normalized ratio at least \(1-o(1)\) we have \(s\to1\). In this range the numerator is at most \(n^t s^{1+t}\), since \(s\ge1/n\), and the denominator is at least \(sL-H_{\rm bin}(s)\), with \(H_{\rm bin}\) the binary entropy in nats. The normalized ratio is at most

\[
 \frac{s^t}{1-H_{\rm bin}(s)/(sL)}\le 1+o(1/L).
\]

This proves the second-order upper estimate for a uniform marginal with \(n\) active letters. It extends to \(n\le d\) by eventual monotonicity of \(n^t/\log n\) and \(n^t/\log^2 n\), treating bounded \(n\) separately. The erasure and symmetric lower examples already have uniform inputs. The general draft must still control priors with very unequal weights. At \(t=1\) its separate treatment of very small and very large rescaled weights is especially important.

## Recent preprints and related work

| Source | Relevance and limit |
|---|---|
| [Tavakoli, Nguyen and Bose, *Chi-Squared Geometry for Robust Finite-Blocklength Information and Dispersion Analysis*, August 2026](https://arxiv.org/abs/2608.17305) | The abstract gives \(I/\chi^2\to1/2\) when the largest relative deviation of a channel entry from its output marginal tends to zero. This recovers the regular contribution at order two. Small \(C\) permits rare columns with ratios far from one. Abstract checked. |
| [Sason, *Relative Entropy under Ordered Chi-Squared Constraints*, November 2026](https://arxiv.org/abs/2611.24607) | The indexed abstract describes sharp KL upper bounds under forward and reverse chi-squared constraints. The direction, pair of constraints and absence of a Shannon-optimal channel differ. Only the indexed abstract was available to me. |
| [Guo, *A Sharp Mutual Information Bound for Binary Pairs*, v2, December 2026](https://arxiv.org/pdf/2611.02392#page=2) | Eq. (1.1) concerns a distribution-dependent KL contraction coefficient. Its supporting-contact analysis is methodologically close. It treats binary joint laws, with a different objective and constraint. |
| [Volkov, *A Sharp Entropy Inequality for the Potts Channel*, December 2026](https://arxiv.org/abs/2612.06365) | The contraction profile compares KL before and after mixing with the uniform distribution at prescribed input KL. It does not optimize the likelihood moment of a Shannon-optimal prior. Abstract checked. |
| [Nilsson, *Extremal information variance at fixed capacity*, v2](https://certxiv.org/abs/certxiv:2612.00076v2) and [*Prescribing information variance at channel capacity*, v3](https://certxiv.org/abs/certxiv:2612.00080v3) | These are close antecedents for uniform asymptotics down to small capacity and for realizing likelihood laws at capacity. The first optimizes a log-squared moment. The second allows alphabet sizes to vary in a rational realization theorem. Neither substitution preserves this fixed-\(t\), fixed-budget extremum. |

## Scope of the search and suggested wording

I searched the web and the arXiv literature index for the original title and identifier, very noisy channels including Class II, small or vanishing capacity, information-density moments, chi-squared capacity, principal inertia components, joint ranges of divergences, fixed-entropy power sums, Potts entropy inequalities and the proposed numerical constants. I checked the v4 text and review metadata locally as well as indexed journal records. Searches included late-2026 preprints. Indexing gaps, recent revisions, inaccessible papers and results stated with unrelated terminology remain possible. This review includes no exhaustive citation-chain search or independent human expert assessment.

Suggested manuscript wording follows.

> We give a finite variational characterization of the small-capacity coefficient at a Shannon-optimal prior and evaluate it for three symbols at each fixed Rényi order in \((1,2]\). At order two we also identify the four- and five-symbol coefficients by unique roots of finite systems, with computer-assisted proofs of global optimality. For general alphabet sizes we derive two bounding optimizations with vanishing absolute separation. For growing alphabets we identify the first asymptotic gap from the scalar envelope uniformly over positive capacities. The comparison allows both input and output marginals to be nonuniform.
