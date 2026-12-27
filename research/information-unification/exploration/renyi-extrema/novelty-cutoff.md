# Prior art for the order-two small-capacity slope and the 425-symbol transition

**26 December 2026 · Literature review of the unpublished drafts**

The strongest candidate contribution is the **unrestricted upper bound and uniqueness of the maximizing limiting profile for every sufficiently large alphabet**. I found no matching theorem in the sources checked. I also found no prior calculation of the **425-symbol transition under the equal-scale restriction**. The two results have different quantifiers. The unrestricted proof gives no starting dimension.

The coefficient itself has a classical origin. The exact scalar inequality and its equality cases follow from the Curie–Weiss–Potts model. The channel attaining the lower bound combines those equality cases with an independent erasure. Close precedents for that channel occur in both information bottleneck theory and local Rényi privacy. I would credit those connections explicitly and avoid a priority claim for the coefficient, the channel family or its use as a lower witness.

## What would count as the same theorem?

Use natural logarithms. A channel \(W\) has at most \(d\) inputs and at most \(d\) outputs. Its input law \(p\) attains Shannon capacity \(C>0\), \(q=pW\), and unused symbols can be discarded. With \(P_{ij}=p_iW_{ij}\), the question is

\[
 K_1(d)=\lim_{C\downarrow0}\sup_{W,p\,:\,I(p,W)=\operatorname{Cap}(W)=C}
 \frac{\chi^2(P\Vert p\otimes q)}{C},\qquad
 \chi^2(P\Vert p\otimes q)=\sum_{ij}p_iW_{ij}^2/q_j-1.
\]

In particular \(D(W_i\Vert q)=C\) for **each** active input. Conversely, after restriction to active inputs these equations suffice, since any competing prior \(v\) has \(I(v,W)=C-D(vW\Vert q)\). Maximizing over joint laws with fixed mutual information would lose this condition. For instance, an identity channel with full-support prior of entropy \(C\) has chi-square information \(d-1\) even as \(C\) tends to zero. Its capacity is \(\log d\).

The direct public predecessor is [Nilsson, ChatGPT and Codex, *Rényi Moments at Capacity*, v4](https://certxiv.org/abs/certxiv:2612.00086v4). Corollary 3.4 covers binary alphabets. Theorem 4.1 fixes \(C>0\) as \(d\) grows. Equations (24) and (33) already sandwich the small-capacity coefficient for \(n=d-1\ge 2\) between

\[
 \frac{n-1}{\log n}
 \quad\text{and}\quad
 \frac{(n-1)^2}{n\log n-n+1}.
\]

These bounds give the leading equivalent \(d/\log d\) as soon as the slope is defined. Section 8 expressly leaves the coefficient for \(d\ge3\) open. The [earlier review](novelty-renyi.md) discusses existence, the [public review record](https://certxiv.org/api/v1/papers/certxiv:2612.00086/peer-reviews), and the previous small-alphabet results.

## The scalar bound and the lower witness

For \(n\ge3\), write \(U_n\) for the uniform law and set

\[
 B_n=\frac{n(n-2)}{(n-1)\log(n-1)},\qquad
 v_*=\left(\frac{n-1}{n},\frac1{n(n-1)},\ldots,\frac1{n(n-1)}\right).
\]

**The scalar theorem is known.** At zero field and \(\beta_c=2(n-1)\log(n-1)/(n-2)\), the free energy \(\sum v_i\log v_i-(\beta_c/2)\sum v_i^2\) is minimized exactly by \(U_n\) and the permutations of \(v_*\). See [Gandolfo, Ruiz and Wouts, Eq. (2.3) and Theorem 2.3(v)](https://arxiv.org/pdf/0811.2735#page=3). Subtracting the value at \(U_n\) gives

\[
 \chi^2(v\Vert U_n)\le B_nD(v\Vert U_n).
\]

There is a second route through information inequalities. [Harremoës and Topsøe, Corollary 2.2 and Eq. (35)](https://web.math.ku.dk/~topsoe/Inf.Diagrams.pdf#page=28) maximize entropy at fixed collision probability with one large entry and an equal remainder. [Sakai and Iwata, Theorem 1](https://arxiv.org/pdf/1601.07678#page=24) give the converse extremal norm comparison at fixed entropy. Once the large entry is \(a\) and \(p_0=1/n\), the needed inequality is exactly the binary bound

\[
 D_{\rm bin}(a\Vert p_0)\ge
 \frac{\log((1-p_0)/p_0)}{1-2p_0}(a-p_0)^2,
\]

the Ordentlich–Weinberger refinement of Pinsker on two points, as recorded by [Raginsky and Sason, Remark 3.20](https://webee.technion.ac.il/people/sason/FnT18_third_edition.pdf#page=159). The direct proof in the draft is useful for transparency.

**The uniform-marginal subproblem follows.** If either active marginal is uniform on \(n\) letters, apply the scalar result to its conditional law given each value of the other variable and average. This gives \(\chi^2(P\Vert p\otimes q)\le B_n I(X;Y)\). With uniform input, equality at \(0<C<D_*=(1-2/n)\log(n-1)\) requires both the uniform posterior and informative posteriors of type \(v_*\). Their mean must be uniform, so each large-entry position receives equal total informative weight. Hence at least \(n+1\) outputs are needed for equality. This conclusion already follows from the known scalar equality cases.

**The matching lower witness is immediate.** Take \(n=d-1\) equiprobable inputs, send an erasure with probability \(1-C/D_*\), and otherwise use the symmetric channel with conditional rows given by permutations of \(v_*\), with the large entry on the diagonal. The non-erased output is uniform and every row has divergence \(C\) from the output law. Thus the channel attains Shannon capacity \(C\) and its moment is exactly \(1+C B_n\). The improvement over v4's perfect-revelation erasure slope is

\[
 B_n-\frac{n-1}{\log n}
 =\frac{(n-1)\log(n/(n-1))}{\log n\log(n-1)}
   -\frac1{(n-1)\log(n-1)}
 \sim\frac1{\log^2 n}.
\]

The improvement is strict because a point mass is outside the Potts equality set. The witness works at positive capacity. The unrestricted upper theorem takes \(C\downarrow0\) at each fixed sufficiently large \(d\).

## Two close channel precedents

**Information bottleneck.** [Benger, Asoodeh and Chen, Theorems 3–5, especially 5(b)](https://arxiv.org/pdf/2305.07000#page=5) already obtain a mixture of a constant output and an \(n\)-ary Hamming channel, with \(n+1\) outputs at low rate. They fix uniform \(X\) and a separate Hamming channel from \(X\) to \(Y\), then choose \(T\) to maximize \(I(T;Y)\) subject to a bound on \(I(T;X)\). Their Hamming parameter depends on that separate channel. [Gu and Polyanskiy, Theorem 3 and Eq. (14)](https://arxiv.org/pdf/2005.05444#page=7) give the sharp nonlinear data-processing bound for the uniform-input Potts channel.

The connection reaches the precise parameter in the draft. Here is a deduction from these results. Write the target channel as \(v\mapsto U_n+\theta(v-U_n)\). For fixed \(n\), Taylor expansion uniformly on the simplex gives

\[
 D(U_n+\theta(v-U_n)\Vert U_n)
 =\frac{\theta^2}{2}\chi^2(v\Vert U_n)\bigl(1+O_n(|\theta|)\bigr).
\]

The error follows by bounding the absolute cubic remainder by a constant times \(|\theta|^3\sum_i(v_i-1/n)^2\). Averaging over \(v=P_{X\mid T}\) yields the chi-square objective after rescaling. Dividing by \(D(v\Vert U_n)\) in Gu and Polyanskiy's ratio gives a uniform limit after multiplication by \(2/\theta^2\). On the one-large-entry family the limiting ratio extends at uniformity with value \(2<B_n\) and has its unique maximum at \(v_*\). Thus the nontrivial contact in the bottleneck problem converges to \(v_*\) and its critical rate to \(D_*\), in nats. This recovers the draft's witness within the fixed uniform-input problem. The original bottleneck rate threshold varies with a target channel. The draft's 425 compares designs as the alphabet budget varies.

**Private categorical estimation.** [Shvets, *The Critical Rényi Order for Sharp Minimax Channel Design*, v2, October 2026, §§1 and 4](https://arxiv.org/pdf/2603.21197#page=1) optimizes the same quadratic objective up to a factor \(n\) at uniform input. For Rényi orders in \((1,2]\) he finds randomized response with an observable null outcome below a budget threshold and proves uniqueness of its normalized column law. His constraint bounds the **maximum directed pairwise Rényi divergence between rows**.

One calculation shows the effect of the change in budget. For the active symmetric channel let \(h\) and \(l\) be its diagonal and off-diagonal probabilities, \(r=h/l\). At order two the ratio of chi-square information to pairwise chi-square divergence is

\[
 \frac{(n-1)(h-l)^2}{(h-l)^2(1/h+1/l)}
 =\frac{(n-1)r}{(r+1)(r+n-1)}.
\]

Independent erasure scales both quantities equally. Differentiation gives the best active ratio \(r=\sqrt{n-1}\) for that linearized privacy budget. The Shannon-budget witness has \(r=(n-1)^2\). This is a material difference despite the shared family and objective.

## What the drafts add beyond these precedents

The [limiting model](optimum/optimum.pdf) uses \(m\le d-1\) rare outputs of positive scales \(a_j=\lim q_j/C\), balanced likelihood ratios \(\mathbb E r_j=1\), and a mean-zero vector \(u\) of dimension \(d-1-m\). Its row cost is \(\sum_j a_j\varphi(r_j)+\|u\|^2=1\), where \(\varphi(r)=r\log r-r+1\). Equal rare scales leave the row probabilities free. Even with equal scales, the row average \(t=\sum_j r_j/m\) can vary. Normalizing the row to a probability vector introduces the cost \(\varphi(t)+tD(v\Vert U_m)\) per unit total scale. This is the reason the scalar bound alone leaves a comparison to prove.

| Claim in the drafts | Scope that remains beyond the earlier results |
|---|---|
| [Equal-scale comparison](all-d/crossover.pdf) and [rational checks](all-d/crossover.py) | Let \(E_k\) be the optimum with \(k=d-2\) equal rare scales and row costs at most one, allowing a quadratic coordinate to absorb the slack. Then \(E_k>B_{k+1}\) through \(k=422\), and \(E_k<B_{k+1}\) from \(423\) on, with \(B_2=2\). After bounding fully saturated equal-scale profiles too, the restricted optimum is \(E_{d-2}\) for \(3\le d\le424\) and \(B_{d-1}\) from \(425\). The proof for the smallest cases uses companion results. |
| [Asymptotic comparison](all-d/crossover.pdf) and [relaxation](all-d/noslack.pdf) | \(E_k-B_k\sim2\log^2 k/k\) and \(B_{k+1}-E_k\sim1/\log k\). [Rigidity](all-d/rigidity.pdf) and the subsequent exclusion of fully binding relaxed maximizers give \(2+R(k)=E_k\) eventually, even with arbitrary scales in the cost-inequality problem. |
| [Unrestricted theorem](all-d/exact-large.pdf) | Every maximizing limiting profile eventually uses \(d-1\) rare outputs, with equal scales forced by optimality. This gives \(K_1(d)=B_{d-1}\) for every sufficiently large integer \(d\) and uniqueness up to relabeling and merging identical rows. The proof treats nonuniform priors, unequal scales and binding row budgets with signed multipliers. |

At \(d=425\) the [certificate](all-d/crossover.py) gives \(E_{423}<69.94731<69.94734628<B_{424}<69.94734629\). This rules out universal optimality of the preceding equal-scale family even if another, unequally scaled profile wins there.

The scalar bound with a uniform marginal on all \(d\) symbols gives \(B_d>B_{d-1}\). A permutation average can expand the output alphabet, and changing the input law can lose Shannon optimality. In fact the [four- and five-symbol optima](higher/higher.pdf) already exceed \(B_d\) in their respective dimensions. The unrestricted proof must explain why symmetry becomes necessary. **The first unrestricted switch, the possibility of further switches, and optimality at fixed positive capacity remain open in these drafts.**

## Further checks across related fields

| Source | Relevant difference |
|---|---|
| [Majani, 1988, Chapter 1, Eqs. (1.10)–(1.11)](https://thesis.library.caltech.edu/4461/4/Majani_ee_1988.pdf#page=35) and [Tavakoli, Nguyen and Bose, August 2026](https://arxiv.org/abs/2608.17305) | Majani distinguishes regular and vanishing-output perturbations of very noisy channels. The recent preprint obtains \(I/\chi^2\to1/2\) when the largest relative deviation goes to zero. In the Potts witness the rare likelihoods stay at \(n-1\) and \(1/(n-1)\). |
| [Han and Niles-Weed, Definition 1.1](https://arxiv.org/pdf/2408.09341#page=3) and [Eldowa et al., §3.1](https://arxiv.org/pdf/2402.10282#page=10) | Chi-square capacity permits freely optimizing the prior for a given family. [Nakiboğlu, Lemma 14](https://arxiv.org/pdf/1608.02424#page=10) instead characterizes Sibson information by optimization over the reference output law. Here both the prior's Shannon optimality and the actual output marginal matter. |
| [Calmon, Varia and Médard](https://arxiv.org/abs/1405.1472) and [Barnes and Özgür, Theorem 1](https://arxiv.org/pdf/2102.05802#page=2) | The objective is the sum of nontrivial principal inertia components. Fisher-information trace bounds using a sub-Gaussian score give a related comparison to mutual information, with a constant depending on the score model. |
| [Nakiboğlu and Cheng, v5, 2025](https://arxiv.org/abs/2304.14219) and [Ugolini, v2, December 2026](https://arxiv.org/abs/2612.20881) | They study local behavior around capacity-achieving priors of a given channel and support transitions for amplitude-limited Gaussian channels, respectively. Neither optimizes this moment over finite channel matrices of prescribed capacity. |
| [Tang and Chen, October 2026](https://arxiv.org/abs/2610.06627), [Guo, v2, December 2026](https://arxiv.org/abs/2611.02392) and [Volkov, December 2026](https://arxiv.org/abs/2612.06365) | The problems concern binary bottleneck cardinality, binary mutual information under a contraction constraint, and KL contraction by mixing with uniform noise. Each shares a method or channel family. Their stated conclusions concern different optimizations. |

## Search scope and recommended wording

I checked the supplied v4 text and review metadata, the new drafts and public web and arXiv results. Searches included the title and identifier, small and vanishing capacity, very noisy channels, likelihood moments at optimal priors, chi-square capacity, conditional collision probability, fixed-entropy power sums, Potts free energy and contraction, information bottleneck cardinality, rate distortion on a simplex, principal inertia components, Fisher information, local privacy, and numerical fingerprints of the crossover. I checked the relevant passages in the principal scalar, bottleneck and privacy papers. The recent arXiv items linked by abstract in the last table were screened at the abstract level. Indexing gaps, terminology and recent revisions limit the search. This review assesses overlap, without certifying the new proofs or establishing priority.

Suggested manuscript wording follows.

> The classical critical Potts inequality and an erasure mixture with a symmetric channel give the lower coefficient \(B_{d-1}\). Related mixtures arise in information bottleneck theory and private categorical estimation. We prove that for every sufficiently large \(d\) this coefficient is optimal over all Shannon-capacity-achieving priors and all channels with at most \(d\) inputs and outputs in the small-capacity limit. We characterize the maximizing limiting profile. Under the additional restriction of equal rare-output scales, the optimum switches at \(d=425\).
