# Binary moment comparisons in Lean 4.36

This is a standalone Std Lean development over an abstract ordered field. It supplies **an integral-free proof of the reduction from the critical test at \(8/3\) to every smaller positive order**, including the equality cases at interior capacities. It also checks a finite obstruction estimate above \(8/3\) and a separate curvature-to-erasure argument. It does not formalize either complete sharp-threshold theorem.

## Replay

From this directory run

~~~sh
sh verify.sh
~~~

The driver uses the bundled Lean 4.36.0 if present. Set `LEAN_BIN` to an absolute executable path to choose another copy. The build is single-threaded, needs no Mathlib or network, uses temporary object files and checks 32 axiom reports for precisely the Lean core dependencies `propext`, `Classical.choice`, `Quot.sound`. The recorded output is in [build.txt](build.txt). The public statements are in namespace `BinaryUpper`. In particular see [binary_power](Bound.lean), [sharp_direction](Sharp.lean), and [erasure_lower](Erasure.lean).

## What the proof assumes

The application is to the interior range \(0<C<\log 2\) of [the binary upper proof](../uniform-binary/threshold.tex). Set \(a=1-x,\ b=1+x,\ c(x)=C\) and take a finite upper support limit \(L>b\), for example \(L=e\). The letter \(L\) in the Lean code denotes this support limit, distinct from \(\log 2\) in the papers.

* A `Channel` is a list of used outputs. Each has probability \(q>0\) and likelihood ratios \(r,s\), with \(pr+(1-p)s=1\). Both row means are one and both expected row costs equal \((\varphi(a)+\varphi(b))/2=C\). These identities and the domain are hypotheses. The deduction of those hypotheses from Shannon optimality and the prior bound remain on paper. [Posterior.lean](Posterior.lean) forms the product law with masses \(qp,q(1-p)\) and derives its normalization, mean and expected cost.
* For the upper theorem use \(\varphi(r)=r\log r-r+1,\ T=5/3,\ \xi=f_T\), with \(f_T\) as in the paper. A `Jet` stores a function and its first two derivatives. The proof takes ordinary mean value theorem instances for \(\varphi,\ \xi-c\varphi,\ f-c\varphi-z\xi\) as inputs, for arbitrary constants \(c,z\). The first instance for each curve permits endpoints, the derivative instance uses only the open interval. Positive curvature of \(\varphi\) and \(\xi''(r)=\varphi''(r)r^T\) on the interior are also inputs. At order \(\alpha\) take \(f(r)=r^\alpha\), derivative \(\alpha r^{\alpha-1}\), and second derivative \(\varphi''(r)\alpha(\alpha-1)r^{\alpha-1}\). The code uses zero for the value of the power at zero. `Powers` assumes positivity, increase or decrease according to exponent sign, exponent composition and the power mean value theorem on positive arguments. Std contains no implementation of real analysis. No theorem here constructs the real logarithm, real powers, or their derivatives.
* The remaining upper hypothesis `Test` is pointwise. It is the nonnegative tilted tangent gap at the critical order with its equality implication. In the paper's notation \(m=1-2p\), \(s_{\rm paper}=2pr-1\). Thus \(s_{\rm paper}+m=2p(r-1)\). Take \(\beta=\beta(x)\), \(A=2Tm\), \(B=4pm(h(x)-\beta(x))\) in `slack`. This is twice \(\mathcal D\) in Section 4, using \(a,b\) and the two likelihood ratios \(r,s\). The scalar proof and its arithmetic certificates are external inputs. Lean shows the extra terms cancel, proves the critical expectation bound and characterizes equality.

## Why one upper test suffices

The following argument replaces the integrated stop-loss comparison of Section 3 for the power family. It also works for strictly concave, strictly increasing transforms \(k\) of \(h\) in the notation below.

[Shape.lean](Shape.lean) and [Interpolation.lean](Interpolation.lean) construct a majorant using only the two support values of the symmetric law. Write
\[
 R(g)=g(b)-g(a)-(b-a)g'(a),\qquad S(g)=g'(b)-g'(a).
\]
Write \(k=f''/\varphi''\), \(h=\xi''/\varphi''\). Assume \(k,h\) strictly increase and \(k\) is strictly concave as a function of \(h\). Then \(R(\varphi)>0\). For \(g=f,\xi\) put \(r_g=R(g)/R(\varphi)\), \(\widetilde g=g-r_g\varphi\). By two mean value steps there are \(a<u<c<b\) with \(\widetilde g''(u)=0\) and \(\widetilde g'(c)=\widetilde g'(a)\). Its second derivative is positive after \(u\) by strict increase of the relevant ratio. Therefore \(S(\widetilde g)>0\).

Take \(z=S(\widetilde f)/S(\widetilde \xi)>0\) and \(c=r_f-zr_\xi\). The curve \(j=f-c\varphi-z\xi\) has \(R(j)=S(j)=0\), so its tangent at \(a\) also touches at \(b\). Three mean value steps give two distinct zeros of \(j''\) between the contacts, bracketing an intermediate point where \(j'=j'(a)\). Strict concavity makes \(k-c-zh\) positive between those zeros and negative outside. The resulting derivative signs force \(j\) strictly below its common tangent except at \(a,b\), including at the support endpoints.

[Laws.lean](Laws.lean) averages the resulting pointwise inequality. The affine and \(\varphi\) parts cancel, and the critical comparison pays for the \(z\xi\) term since \(z>0\). Equality holds precisely on the support \(\{a,b\}\). For \(0<\alpha<8/3,\ \alpha\ne1\), [Powers.lean](Powers.lean) proves the required strict concavity and increase from the power rules. In the variable \(y=r^T\) the transform is
\[
 \alpha(\alpha-1)y^q,\qquad q=(\alpha-1)/T<1,\quad \alpha(\alpha-1)q>0 .
\]
This covers orders below one with the same inequality direction for the raw moment. [Bound.lean](Bound.lean) handles \(\alpha=1,8/3\) by the affine difference of curves with equal curvature. The resulting upper equality for a nontrivial order forces \(p=1/2\) and the two possible pairs \((a,b),(b,a)\). Their total probabilities are equal by the assumed means. The Lean predicate `BSC` records the prior and the ratio pairs.

## Other verified implications

[Sharp.lean](Sharp.lean) addresses the construction above \(8/3\) in Section 2. In this part \(a,b\) denote positive displacements from one. Put \(\tau=\varphi(1+a)=\varphi(1-b)\), \(U=f_t(1+a),\ V=f_t(1-b)\), \(t=\alpha-1\). The theorem assumes \(0<b\le a\), the two one-sided polynomial bounds on \(12\tau\) from the Shannon series and lower Taylor bounds on \(24(U-\tau),24(V-\tau)\) through fourth order with fifth-order errors bounded by \(M\) times the fifth power of the displacements. For
\[
 (8t+12M)a<3t(3t-5)
\]
it proves \(bU+aV>(a+b)\tau\). It uses the exact factor \(3t-5\) and avoids the asymptotic inversion of the cost mate. The existence of such displacements, Taylor estimates, and the passage to positive-capacity channels remain analytic inputs.

[Erasure.lean](Erasure.lean) applies to [the erasure proof](../uniform-erasure/erasure.tex). In the coordinate \(y=1+s_{\rm paper}=2pr\in[0,2]\), set \(j(y)=2t(1+t)D(s_{\rm paper})\), with \(t\ne0\). The hypothesis `Bowl` requires mean value theorem instances, nonnegative endpoint values, a double zero at \(2p\), strictly positive second derivative on the middle interval apart from the center, and nonpositive second derivative on the two tails. The theorem assumes endpoint equality exactly at \(p=1/2\). It deduces strict positivity at all other interior points. For \(f(r)=r^{1+t}\), the two coefficients in `erasureGap` are \(t(1+t)(b-Am)\) and \(t(1+t)(b+Am)\), using the paper's \(b,A,m\). Their sum is \(2(2^t-1)/\log 2\). Identification of \(j\) with this gap uses the per-output mixture identity and is an input. Lean cancels both costs and proves the lower moment inequality and its erasure contact characterization. The curvature ranges, endpoint tests, root \(t_*\), dispersion limit, and failure beyond \(t_*\) remain in the paper.
