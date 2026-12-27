# Global comparison with the binary symmetric channel

This continues [the local transition proof](transition.md). Write \(C=c(x)\), \(x=\tanh r\), \(t=\alpha-1\). The binary symmetric channel (BSC) moment is \(b_t(C)=[(1+x)^{1+t}+(1-x)^{1+t}]/2\). We use the [fixed-prior theorem](../uniform-order/order.tex) and the symmetric-channel curve geometry in [the moment bounds](../uniform-moments/sharp.tex).

## 1. One critical order at each capacity

For any competing product-law likelihood \(R\) let
\[
 V(s)=\mathbb E(R-s)_+-\mathbb E(R_{\rm sym}-s)_+ .
\]
This is nonnegative outside \([1-x,1+x]\) by equal means, convex inside, and \(O(s)\) near zero. Taylor integration gives
\[
  \int V(s)\frac{ds}{s}=0,\qquad
  M_{1+t}-b_t(C)=t(1+t)\int s^t V(s)\frac{ds}{s}.
\]
Unless the likelihood laws are equal, the negative set of \(V\) is a single nonempty interval. If the integral on the right is nonnegative at some \(t>0\), it is strictly positive at every larger exponent. Indeed subtract from \(s^{t'}\) its affine secant in \(s^t\) through the two ends of the interval. For \(t'>t\) the secant has positive slope, and the remainder has the sign of \(V\) wherever \(V\) is nonzero. Its integral against \(V(s)ds/s\) is strictly positive. If the likelihood laws agree, every output must have one ratio of each kind with mean one, forcing a uniform prior and the BSC.

All integrals in this section are over the positive real axis. The first identity uses the common capacity, and the second uses the common mean. They follow by integrating the second derivative of the corresponding functions away from zero and taking the limit, since the finite laws give \(V(s)=O(s)\).

The upper bound through \(t=5/3\) and its strictness except at order one are in [sharp.tex](../uniform-moments/sharp.tex). The local threshold \(t_A\) is finite, and every \(t>t_A\) admits an improving two-output channel. Therefore for each \(C\) there is one finite global threshold \(t_G(C)\in[5/3,t_A(C)]\). Continuity in the exponent includes the threshold itself in the optimal set, and the secant proof gives uniqueness strictly below it for \(t\ne0\).

## 2. The uniform-prior threshold

With the prior fixed at \(1/2\) the upper curve is the least concave majorant of \(b_t\). Each output has a posterior of the form \((1\pm x')/2\), giving the curve value at \(c(x')\), and mixtures of BSCs attain the majorant. Through \(t=3\) the curve is strictly concave for \(t>0\). For \(t>3\) it is first strictly convex and then strictly concave with one change. This follows by the hyperbolic derivative test for \(b_t'\) in [the symmetric geometry](../uniform-moments/geometry.tex). Thus the majorant consists of a chord from zero to one interior tangency, then the curve. Equivalently for \(t>0\), the BSC is optimal under a uniform prior exactly when
\[
 J(t,C):=C b_t'(C)-b_t(C)+1\le0,
\]
where the prime is in \(C\).

For each fixed \(C\) the function
\[
  2J=2+[C(t+1)/r-(1+x)](1+x)^t
        -[C(t+1)/r+(1-x)](1-x)^t
\]
has at most four real zeros counting multiplicity. For an exponential polynomial with real distinct rates and a total of five coefficients this follows by dividing by one rate exponential, differentiating, and using induction with Rolle's theorem. Zeros at \(-1\) and \(0\) already use three, since \(\partial_t b_t(C)|_{t=0}=C\). The sign at \(t=3\) is negative and that for sufficiently large \(t\) positive. There is exactly one further root \(t_U(C)>3\), simple. At it, \(J_t>0\) and \(J_C=C b_t''(C)<0\) by strict curvature at tangency. Thus \(t_U\) is analytic and strictly increasing. As \(C\) tends to zero it tends to 3, since for each \(t>3\) the curve starts strictly convex. It tends to infinity at the opposite end since each chord ends strictly below \(\log2\) in capacity. The unrestricted threshold necessarily satisfies \(t_G\le t_U\).

## 3. Continuity of the global threshold

The set where strict improvement is possible is open in \((C,t)\). To decrease the capacity slightly, mix the improving channel with a constant channel, revealing the independent choice. To increase it, mix with noiseless transmission in the same manner and reoptimize the prior. At the old prior the new mutual information already increases, because its input entropy is strictly larger than its capacity at any interior capacity. Equality of those two quantities would give disjoint rows and noiseless capacity. The maximizing input is unique for distinct binary rows by strict concavity and varies continuously. Thus all nearby capacities can be obtained with strict improvement persisting. This proves upper semicontinuity of \(t_G\).

Here is the local fact needed in the opposite direction. At any \(t<t_U(C)\), \(t>0\), the BSC is on the strictly concave part of the uniform-prior curve. Its tangent line strictly dominates that curve at every other capacity, and \(b_t''(C)<0\). In the posterior variable \(z\), this means that the Hermite majorant through the two symmetric nodes has a strictly positive gap away from the nodes and positive second derivative of the gap at the nodes. Indeed the tangent, evaluated at \(\log2-H(z)\) with \(H\) the binary entropy, belongs to the interpolation space generated by \(1,z,z\log z,(1-z)\log(1-z)\). The second derivative of the gap at a node is \(-b_t''(C)H'(z)^2\).

These properties persist for nearby triples of prior, capacity and order. The two-node parameters vary analytically near the symmetric pair. In the notation of [transition.md](transition.md) the derivative of the first row's prior in \(m\) at zero is \(-d/(2x)\ne0\), so this is a valid local coordinate. The interpolation matrix stays invertible by the double-zero count in [quadrature.md](quadrature.md). Use uniform positivity on the compact complement of small node neighborhoods and strict convexity inside those neighborhoods. Thus at every nearby fixed prior the two-output channel is still uniquely optimal, even at orders above four.

If the BSC is the unique maximizer at \((C,t)\) with \(t<\min(t_A,t_U)\) and \(t>0\), this maximization persists in a neighborhood. Any sequence of competing maximizers tending to those parameters may be taken to have at most three points by the fixed-prior theorem. Passing to limits gives the symmetric maximizer since \(1/e\le p\le1/2\) throughout. The local fact forces the maximizing laws in that sequence to have two points, where strict negativity of the quadratic coefficient excludes any nearby asymmetric competitor. This argument at \(5/3\) proves \(t_G(C)>5/3\). Applied at any \(0<t<t_G(C)\), it proves lower semicontinuity of \(t_G\).

The same argument gives a local interpretation of \(\min(t_A,t_U)\). For \(0<t<\min(t_A,t_U)\) the symmetric law is a strict local maximum even allowing arbitrary outputs, by the local Hermite majorant. Above it, either a nearby two-output channel improves, or \(J>0\) and a revealed mixture of a constant and a BSC of capacity slightly larger than \(C\) improves. The latter follows since \((b_t(C)-1)/C\) has strictly positive derivative. Thus both separate thresholds matter for local optimality in the full class. [meeting.md](meeting.md) also handles equality and shows that the two local thresholds intersect only once.

## 4. Exact agreement near zero capacity

Set \(Y=y(1-y)\), \(\lambda=(1-2y)\sqrt{2C/Y}\), \(v=\lambda^2\), using the output probability \(y\le1/2\) in the two-row parametrization. The two row probabilities of that output can be written \(y+\sqrt{2CY}\,s_\pm\). Taylor integration of the binary relative entropy gives their defining equations
\[
   \int_0^{s_\pm}\frac{s_\pm-w}{1+\lambda w-2Cw^2}\,dw=\tfrac12.
\]
Near \((C,\lambda)=(0,0)\), these give analytic roots near \(\pm1\), and the row weights making the mean \(y\) are analytic too. Under the product law, conditional on the row, the ratio is \(1+s_\pm D\), where \(D\) takes the two values \(\sqrt{2C(1-y)/y},-\sqrt{2Cy/(1-y)}\) with probabilities \(y,1-y\). It has mean zero and satisfies \(D^2=\lambda D+2C\). Hence for any order near \(1+5/3\),
\[
 \Phi(t,C,v)=\frac{M_{1+t}-1}{C}
\]
is analytic at \(C=v=0\). Indeed the binomial series has moments \(\mathbb E D^j=\lambda\mathbb E D^{j-1}+2C\mathbb E D^{j-2}\), starting at 1 and 0, each divisible by \(C\) from degree two. Absolute local convergence after division follows from this recurrence, bounding moments by the positive recurrence in \(|\lambda|,2|C|\), whose growth rate tends to zero. Reflection of outputs and rows makes the expression even in \(\lambda\).

For fixed small \(\lambda>0\) as \(C\to0\), the likelihood pair on the rare output tends to \(H=1+\lambda s_+(0,\lambda),\ B=1+\lambda s_-(0,\lambda)\), with \(\varphi(H)=\varphi(B)=\lambda^2/2\) by the displayed integral. The other output contributes \(O(C^2)\) to the moment after subtracting the constant and linear terms in the likelihood ratio. Thus
\(\Phi(t,0,v)=k_t(\log(H/B))\) as in [shape.tex](../uniform-order/shape.tex), where \(z=\log^2(H/B)/4=v+O(v^2)\). At \(t=5/3\) the coefficient of \(z\) in \(k_t\) vanishes and that of \(z^2\) is negative. Consequently \(\Phi_{vv}<0\) throughout a neighborhood of \((5/3,0,0)\).

Any maximizer as \(C\downarrow0,\ t\to5/3\) must have \(\lambda\to0\). To see this take two outputs by the fixed-prior theorem. The bound \(y\ge1-e^{-C}\) gives \(\limsup\lambda\le\sqrt2\). If along a subsequence \(\lambda\to\lambda_0>0\), then \(y/C\to2/\lambda_0^2\), and the rare-output likelihood ratios lie in \([0,e]\). Their limiting costs both equal \(\lambda_0^2/2\), since the common-output ratios differ from one by \(O(C)\). The limiting slope is therefore the equal-cost coefficient at a nonzero parameter, allowing \(w=\infty\) if the low ratio vanishes. At \(t=5/3\) this is strictly less than the symmetric slope by [shape.tex](../uniform-order/shape.tex), a contradiction.

Thus throughout some neighborhood of \(C=0,\ t=5/3\) with \(C>0\), strict concavity in \(v\) governs all maximizing channels. Its derivative at \(v=0\) has the sign of the local coefficient since \(v=8C m^2/(1-m^2)\). It follows that \(t_G(C)=t_A(C)\) for small positive \(C\). Nearby, the maximizer is unique up to relabeling, symmetric below and at the critical order, and asymmetric above. Since \(t_G\) is continuous and strictly above \(5/3\) at each positive capacity, and exceeds or equals 2 above the cubic transition by [cubic.tex](../uniform-cubic/cubic.tex), this also gives the entire capacity transition for all orders sufficiently close to \(8/3\) from above.

One can also resolve the two-parameter crossover near zero. As \(C\downarrow0,\ t\to5/3\), let \(\Delta=t-t_A(C)>0\). Denote the maximizing channel by a star. Then
\[
  v_*\sim\frac{405}{28}\Delta,\qquad
  (1-2p_*)^2\sim\frac{45}{112}\Delta,\qquad
  M_{1+t}^*-b_t(C)\sim\frac{125}{28}C\Delta^2 .
\]
In particular the output bias satisfies
\[
 (1-2y_*)^2=\frac{v_*}{8C+v_*}
    \sim \frac{405\Delta}{224C+405\Delta}.
\]
Thus although the input approaches the uniform law along every such path, the limiting output bias can range from zero to one.

To prove this, the series for \(k_t\) in [shape.tex](../uniform-order/shape.tex) and \(z=v+O(v^2)\) give
\(\Phi_{vt}=50/81,\ \Phi_{vv}=-280/6561\) at \((5/3,0,0)\). Since \(\Phi_v(t_A(C),C,0)=0\), the derivative at \(v=0\) is asymptotic to \(50\Delta/81\), even if \(\Delta\) is much smaller than \(C\). The interval of feasible \(v\) starts at zero and ends at a value tending to 2, by \(y\in[1-e^{-C},1/2]\). Taylor expansion at \(v=0\) now gives the first and third asymptotics. Finally \(1-2p_*=(s_++s_-)/(s_+-s_-)\) is odd analytic in \(\lambda\), with linear coefficient \(1/6\) at \(C=0\) by the integral defining the roots. This proves the input formula.

## 5. Exact agreement near the cubic point

At \(C=C_*,t=2\), the symmetric law is uniquely optimal and the fixed-capacity quartic coefficient in \(m\) is strictly negative by the diagonal determinant in [cubic.tex](../uniform-cubic/cubic.tex). Equivalently see the analytic expansion in [the slope review](../uniform-order/slope-review.md). By compactness, all nearby optimizers are near the symmetric point. The two-output objective is analytic and even in \(m\), and is strictly concave as a function of \(m^2\) in a neighborhood. The sign of its derivative at zero therefore gives the exact optimizer type throughout that neighborhood, with uniqueness and \(t_G=t_A\). The local derivative vanishes transversely in both \(C,t\) by [transition.md](transition.md), giving the same square-root bifurcation and quadratic gain as in the cubic theorem.

For each order sufficiently close to three, the same statement about which side maximizes extends across the full capacity interval. Indeed \(t_G(C)\le t_A(C)<2\) below \(C_*\). Above \(C_*\) one has \(t_G(C)>2\) by the persistence argument in Section 3 and the strict uniqueness for the cubic. Compactness away from the endpoints and Sections 4 and 6 for the two ends give a uniform separation outside any chosen neighborhood of \(C_*\). This identifies the unique transition in capacity near order three.

Uniqueness of the asymmetric optimizer also persists for all such orders. At a fixed \(0<C<C_*\), the unique cubic maximizer is interior with strictly negative second derivative by the off-diagonal determinant in [cubic.tex](../uniform-cubic/cubic.tex). The implicit function theorem and compactness thus give uniqueness on a neighborhood in \((C,t)\). At the lower end the same argument applies in the coordinates \((C,t,w)\) of the equal-cost slope, since \(k_2\) has a unique nondegenerate interior maximum. For completeness, write the lower posterior as \(p(w)-\epsilon\) and solve
\[
  G(b)+(b-p)G(p-\epsilon)/\epsilon=0
\]
for the higher posterior \(b\), using \(G\) from [quadrature.md](quadrature.md). At \(\epsilon=0\) the unique root \(b_p>q\) has \(G'(b_p)<0\). The quotient has a removable singularity, so this gives an analytic chart, and \(C=\epsilon\varphi(b_p/p)/(b_p-p)+O(\epsilon^2)\) makes \(C\) itself a coordinate. The normalized value \((M_{1+t}-1)/C\) extends analytically with boundary value \(k_t(w)\). Every maximizing sequence as \(C\to0,\ t\to2\) must have \(w\to w_2\) by the fixed-prior slope upper bound, continuity of \(k_t\) on the extended parameter interval, and comparison to the fixed prior \(p(w_2)\). Its lower node must approach the prior since \(b>q\) stays separated. This gives uniqueness by the implicit function theorem near \(C=0\). A finite subcover of the remaining compact capacity interval finishes the argument.

## 6. Exact agreement near full capacity

Put \(L=\log2,\ \delta=L-C,\ z=(1-x)/2,\ \ell=\log((1-z)/z)=2r\). Thus \(\delta=H(z)\), where \(H\) is the binary entropy. Work at \(t=t_U(C)\), \(T=1+t\), and set
\[
 f(w)=w-w^T,\quad F(w)=f(w)+f(1-w),\quad G(w)=f(1-w)-f(w),
 \qquad J(w)=-w\log w+(1-w)\log(1-w).
\]
Here \(J(w)\) is an entropy difference, distinct from the tangency test in Section 2. At the uniform-prior chord contact,
\[
 a=\frac{F'(z)}{\ell}=\frac{1-2^{-t}-F(z)}{C},\qquad
 Q(w)=F(w)-F(z)-a[H(w)-\delta].
\]
The tangent comparison gives \(Q\ge0\), with zeros exactly \(z,1/2\) on \([0,1/2]\), and both are stationary. Also
\[
 \frac{CT}{\ell}
    =\frac{(1-z)+ze^{-t\ell}-(2(1-z))^{-t}}{1-e^{-t\ell}} .
\]
Since \(t_U\to\infty\), we have \(T\sim\ell/L\), \(a\to1/L\) as \(\delta\to0\). In particular \(t_U(C)\sim\log(1/\delta)/L\), much smaller than \(t_A(C)\).

**Uniform estimate.** For either \(Y=J\) or \(Y=G\), set \(b_Y=Y(z)/(1-2z)\) and \(R_Y(w)=Y(w)-b_Y(1-2w)\). For all sufficiently large \(\ell\), with an absolute constant \(K\),
\[
         |R_Y(w)|^2\le K\ell^2 (w+z)Q(w)\qquad(0\le w\le1/2).           \tag{1}
\]
In both cases \(b_Y=O(\ell z)\).

- On \(0<w\le\ell^{-3}\) one has \(Q''(w)\ge1/(2w)\), since the negative power contribution to the second derivative has magnitude at most \(2T(T-1)\) whereas the positive entropy contribution is \(a/[w(1-w)]\). Integrating from \(z\) gives \(Q\ge(w-z)^2/[4\max(w,z)]\). Here \(|R_Y|\le K_1\ell |w-z|\). For \(G\) this follows by differentiation, and for \(J\) use the decreasing derivative \(J'(w)=-2-\log(w(1-w))\). Below \(z\) the secant to \(z\) is bounded by the secant from zero to \(z\), namely \(J(z)/z=O(\ell)\).
- On \(\ell^{-3}\le w\le1/4\) one has \(Q(w)\ge c_0 w\) for an absolute \(c_0>0\). Indeed \(Q(0)\ge0\), so use \(F(w)-aH(w)\). Up to \(1/T\), \(F(w)\ge(1-e^{-1})Tw-w^T\) and \(H(w)\le(1+3\log\ell)w\). From \(1/T\) to \(3/T\), \(F\ge1-e^{-1}-w^T\) and \(H=o(1)\). Above \(3/T\), \(F\ge1-e^{-3}-(1/4)^T\), whereas \(aH(w)\le H(1/4)/L+o(1)<.82\). Throughout, \(|R_Y|\le K_2\ell w\), by the entropy bound and \(F\le Tw\).
- On \([1/4,1/2]\), \(Q''\) is bounded below by a positive constant since \(T^2(3/4)^{T-2}\to0\). Both \(R_Y\) vanish at \(1/2\) and have derivatives \(O(\ell)\). This proves (1).

**Nonuniform priors.** Relabel inputs so \(p=(1-m)/2\le1/2\). The other prior mass is at most \(e^{-C}\) by its equal row divergence, so \(m\le e^\delta-1=O(\delta)\). Under the output law let \(X\) be the posterior probability of the first input, \(w=\min(X,1-X)\), and \(\epsilon=1\) if \(X\ge1/2\), \(-1\) otherwise. Then
\[
 \mathbb E[\epsilon(1-2w)]=-m,\quad
 \mathbb EH(w)=\delta-I_m,\quad
 \mathbb E[\epsilon J(w)]=m\delta-J_m,
\]
where \(I_m,J_m\) are the half sum and half difference, respectively, of \((1+m)\log(1+m)\) and \((1-m)\log(1-m)\). These follow by substituting the two row entropies as in [the high-order lower bound](../uniform-largeorder/lower.md). In particular \(0\le I_m=O(m^2),\ J_m=m+O(m^3)\).

Thus \(|\mathbb E[\epsilon R_J]|\ge m/2\) for large \(\ell\). By (1), Cauchy–Schwarz and \(\mathbb E(w+z)\le K_3\delta\),
\[
 m^2\le K_4\ell^2\delta\,\mathbb E Q,\qquad
 |\mathbb E[\epsilon G]|\le K_5(m+\ell\sqrt{\delta\,\mathbb E Q}).
\]
Write \(S,D\) for the half sum and half difference of \((1-m)^{-t}\) and \((1+m)^{-t}\), respectively. Uniformly \(1\le S=1+O(\ell^2m^2),\ 0\le D=O(\ell m)\), since \(\ell m=o(1)\). The normalized moment satisfies
\[
 2^{-t}M_{1+t}= S(1-\mathbb E F)-mD-D\mathbb E[\epsilon G],
 \qquad \mathbb EF=F(z)-aI_m+\mathbb E Q .
\]
Subtract the BSC value \(1-F(z)\) and use the preceding two estimates. The excess is at most
\[
 -\mathbb E Q+K_6\big[\ell^2m^2+\ell^2m\sqrt{\delta\,\mathbb E Q}\big]
 \ \le\ (-1+K_7\ell^4\delta)\,\mathbb E Q .
\]
As \(\ell^4\delta\to0\), equality requires \(Q=0\) almost surely and \(m=0\). The entropy constraint then forces \(w=z\) almost surely and the mean gives the BSC. This proves \(t_G=t_U\) near full capacity, with uniqueness even at that threshold. All estimates in this section are asymptotic, giving existence of a neighborhood rather than an explicit numerical cutoff.

This also gives the entire capacity transition for all sufficiently large orders. Let \(C_U(t)\) denote the inverse of the strictly increasing uniform-prior threshold. For large \(t\), it lies in the preceding neighborhood. Below \(C_U(t)\) the uniform-prior chord already improves on the BSC. At and above \(C_U(t)\) the BSC is uniquely optimal among all channels. In fact, writing \(T=1+t\),
\[
  \log2-C_U(t)=(T\log2+1)2^{-T}+O(T^3 4^{-T}).
\]
To see this use the displayed equation for \(CT/\ell\) and \(T\sim\ell/L\). The term \((2(1-z))^{-t}\) is \(O(e^{-\ell/2})\), giving \(\ell=LT+o(1)\). Hence the term is \(O(e^{-\ell})\), improving this to \(\ell=LT+O(\ell^2e^{-\ell})\). Substitute in \(\delta=\log(1+e^{-\ell})+\ell/(e^\ell+1)\). Equivalently, for \(u=\log(1/\delta)\),
\[
  1+t_G(C)=\frac{u+\log u}{\log2}+o(1).
\]
