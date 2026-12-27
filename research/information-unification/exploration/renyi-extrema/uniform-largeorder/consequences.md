# Consequences of the binary lower envelope

The first two results here use only [the large-order proof](lower.md). The last result is conditional on the terminal comparison across the smaller orders where it is used. It extends the moment comparison to a family of functions and gives the exact threshold for that family. These are mathematical implications of the inequalities in the package. No claim of priority is made.

## Quantitative stability on the terminal segment

Use the notation of [lower.md](lower.md). For any real \(t\ge32,\ 1-a(L-C)\) is the normalized lower envelope on the terminal segment \(0\le L-C\le h_*\). Put
\[
  \Delta=2^{-t}M_{1+t}-[1-a(L-C)],\qquad
  \mathcal S_t=\{0,z_*,1-z_*,1\}.
\]
Let \(X\) be the posterior under the output law and \(p=\mathbb E X\). Then
\[
 \boxed{\quad\Delta\ \ge\
       .01(1-2p)^2+.006aL\,\mathbb E\,{\rm dist}(X,\mathcal S_t)^2.\quad}       \tag{1}
\]
In particular a small excess above the envelope forces both a nearly uniform prior and posterior probabilities concentrated near the four contact points. The bound controls the actual channel before any merging of equivalent outputs.

Indeed, (2) of the large-order proof gives
\[
 Q-d\epsilon D\ge .05 Q-\frac{.155}{.95}t d^2 H .
\]
This follows by completing a square in \(\sqrt Q\) with coefficient \(.95\). In (3) the other terms are bounded below by
\([.5-.2735(.46)]d^2\). Since \(t\mathbb EH\le2.23\), we have
\[
 \Delta/S\ \ge\
 \left[.5-.2735(.46)-\frac{.155(2.23)}{.95}\right]d^2
       +.05\,\mathbb E Q
 \ \ge\ .01d^2+.05\,\mathbb E Q .
\]
For \(z=\min(X,1-X)\) put \(\delta_z=\min(z,|z-z_*|)\). This is the distance to \(\mathcal S_t\). When \(0<z\le1/T\), (7) of the large-order proof yields
\[
 Q\ \ge\ .05tT\frac z{\max(z,z_*)}(z-z_*)^2
       \ \ge\ .025tT\,\delta_z^2 .
\]
The second step is immediate for \(z\ge z_*/2\). Below that point use \((1-y)^2\ge y/2\) for \(0\le y=z/z_*\le1/2\). If \(z\ge1/T\), (9) gives \(Q\ge.06aH\). By concavity \(H\ge 2Lz\ge 2L\delta_z^2\). Also \(.025tT\ge .12aL\) by \(a<.166t\). Hence \(Q\ge.12aL\delta_z^2\) everywhere, including zero. Use \(S\ge1\) and \(d\ge|1-2p|\) after relabeling to obtain (1).

## Equality fixes the mixture weights

On this segment equality forces \(p=1/2\) and posterior support in \(\mathcal S_t\). For any such capacity-achieving channel the entropy asymmetry constraint gives \(\mathbb E(\epsilon J)=0\). Since \(J(0)=0\) and \(J(z_*)>0\), the two interior posterior points have equal weights. The prior then forces equal endpoint weights as well. The full posterior law is
\[
 \Pr(X=z_*)=\Pr(X=1-z_*)=\frac{L-C}{2h_*},\qquad
 \Pr(X=0)=\Pr(X=1)=\frac12\left(1-\frac{L-C}{h_*}\right).
\]
Merging equal posteriors and using Bayes' formula determines the channel. The entire family of minimizers is therefore the stated symmetric mixture up to label changes, unused outputs and splitting outputs independently of the input conditional on the merged output. These four separate probabilities apply for \(t>t_*\), when the interior points are distinct and the terminal inequality is strict for nonuniform priors. At \(t=t_*\) the two interior points coincide at \(1/2\). Their masses add to \((L-C)/L\), the erasure probability. In particular at \(C=L/2\) the posterior mass at the center is \(1/2\).

## An exact test for an entire class of likelihood functionals

At fixed \(0<C<L\) let \(T_C=1+t_C\) be the order whose terminal contact capacity equals \(C\). Here is a precise scope for the result. If \(C\ge L-H(z_*(32))\), this order satisfies \(t_C\ge32\) and the present large-order proof suffices. For smaller \(C\), assume the terminal comparison at that one order has been established separately. The existence and uniqueness of \(t_C\) follow from [contact monotonicity](interface.md), continuity, the contact capacity zero at the erasure cutoff and \(t h_*<2.23\) as \(t\to\infty\).

Use \(R\) for the likelihood ratio under the product of the marginals, and \(R_{\rm sym}\) for its counterpart on the binary symmetric channel at the same capacity. In particular \(R_{\rm sym}\) takes two values \(1\pm x_C\) with equal probabilities. Among all \(\tau>0\), the following property holds exactly when \(\tau\ge t_C\).

> For every \(f\) continuous on \([0,e]\) and twice continuously differentiable on the interior, such that \(r f''(r)\) is a nondecreasing convex function of \(r^\tau\), every binary-input channel at capacity \(C\) and every Shannon-optimal prior satisfy
> \[
>      \mathbb E f(R)\ge\mathbb E f(R_{\rm sym}).
> \]

For sufficiency, take the increasing convex function of \(v^{t_C}\) equal to \(v f''(v)\). It is of this form because \(v^\tau=(v^{t_C})^{\tau/t_C}\) is nondecreasing and convex in \(v^{t_C}\). Use \(U(v)=\mathbb E(R-v)_+-\mathbb E(R_{\rm sym}-v)_+\) from Section 6 of the large-order proof. Taylor integration gives
\[
 \mathbb E f(R)-\mathbb E f(R_{\rm sym})
     =\int_0^e v f''(v)\,U(v)\frac{dv}{v}.
\]
Indeed the linear terms cancel by equal means. The likelihood ratios lie below \(e\) by the optimal prior bound, and the second derivative has constant weak sign near zero by monotonicity of \(v f''(v)\). The endpoint Taylor integral thus converges by continuity of \(f\) at zero. The same secant through the two ends of the negative interval of \(U\) gives the result by \(\int U(v)\,dv/v=0\) and \(\int v^{t_C}U(v)\,dv/v\ge0\). Strict convexity of the function of \(v^{t_C}\) gives strict inequality unless \(U\) vanishes identically. In that case the laws of \(R\) and \(R_{\rm sym}\) agree. Each output must have one ratio of each kind by its mean-one constraint, so \(p=1/2\), and row normalization gives equal weight to the two posterior types.

For necessity, if \(0<\tau<t_C\), pick \(t\) strictly between \(\max(\tau,t_*)\) and \(t_C\), with \(t_*\) the erasure cutoff minus one. The function \(f(r)=r^{1+t}\) qualifies. Its symmetric curve lies strictly above the terminal segment at \(C\) because the contact capacity at this smaller order is strictly below \(C\). The symmetric mixture at this order therefore violates the proposed property. This counterexample uses only the explicit uniform-prior curves and needs no lower bound for arbitrary priors at the smaller order.
