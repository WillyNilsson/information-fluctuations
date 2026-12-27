# A two-output upper envelope through order three

This note uses the channel and product-likelihood conventions in [sharp.tex](../uniform-moments/sharp.tex). All logarithms are natural. No interval computation is needed for the reduction.

**Theorem.** Fix a binary channel capacity \(0<C<\log 2\) and a feasible Shannon-optimal prior \((p,q)\), where \(p\le q=1-p\). There is a unique two-point posterior law with these data. It maximizes \(M_\alpha=\mathbb E R^\alpha\) simultaneously for every \(0<\alpha\le3\), as well as the information variance under the joint law. For \(\alpha\ne1\) every maximizer has this law, so it has just two outputs after merging equal posteriors. The same uniqueness holds for the variance. At order one \(M_1=1\) for every channel.

Consequently, at every interior capacity the upper envelope, including the range \(8/3<\alpha\le3\), is a maximum over **one real variable**. Take
\[
 1-e^{-C}\le y\le 1/2,\qquad
 D(u\Vert y)=D(v\Vert y)=C,\qquad 0\le v<y<u\le1,
\]
where \(D\) is the binary relative entropy. Put \(p_y=(y-v)/(u-v)\) and
\[
 A_\alpha(r,y)=y(r/y)^\alpha+(1-y)((1-r)/(1-y))^\alpha .
\]
Then
\[
 \max M_\alpha=\max_y\big[p_y A_\alpha(u,y)+(1-p_y)A_\alpha(v,y)\big].
\]
In particular, writing \(d=u-y,\ e_0=y-v,\ Y=y(1-y)\),
\[
 \boxed{\max M_3=1+\max_y \frac{d e_0}{Y}
       \left[3+\frac{(d-e_0)(1-2y)}{Y}\right].}
\]
This formula retains the competition between the asymmetric and symmetric channels. It does not assert which \(y\) wins. Indeed each pair of rows \((u,1-u),(v,1-v)\) has the prescribed capacity by the equal-divergence condition at the interior prior \(p_y\). Conversely any two-output channel admits this description after relabeling inputs and putting the smaller output probability first. The endpoint constraints for \(y\) follow from \(D(0\Vert y)=-\log(1-y)\) and \(D(1\Vert y)=-\log y\). The roots depend continuously on \(y\), including at the endpoints. Expanding the third moment gives the boxed expression.

## 1. Two nodes for the constraints

Under the output law let \(Z\) be the posterior probability of the first input, \(h(z)=z\log z\) and \(g(z)=(1-z)\log(1-z)\). Continuous endpoint values are understood. The constraints are
\[
 \mathbb E Z=p,\qquad \mathbb E h(Z)=p(C+\log p),\qquad
 \mathbb E g(Z)=q(C+\log q).
\]
They are also sufficient. Given the posterior masses, the two rows are obtained by multiplying each mass by \(z/p\) and \((1-z)/q\), respectively. Both row divergences equal \(C\), hence the prior maximizes mutual information by concavity.

Let \(E_{ab}\) denote expectation on \(a<p<b\) with mean \(p\). At fixed \(a\), \(E_{ab}h\) increases strictly with \(b\), and at fixed \(b\) it decreases strictly with \(a\), by strict convexity. The target \(\mathbb E h\) lies strictly between \(h(p)\) and zero. The first strict inequality follows from positive capacity, and equality at zero would force noiseless transmission with a uniform prior. The pairs with this target therefore form a continuous arc from \((0,b_0)\) to \((a_1,1)\), with \(a_1<p<b_0\).

Along this arc \(E_{ab}g\) takes the target \(\mathbb E g\). To see the bracketing at the first end, subtract from \(g\) an affine function plus a multiple of \(h\) to form a residual vanishing at zero and doubly at \(b_0\). This interpolation exists by strict convexity of \(h\). The second derivative is \((z/(1-z)-\lambda)/z\) and must change sign once, from negative to positive, by Rolle's theorem. Its zero lies between zero and \(b_0\), so the residual is positive away from the nodes by strict convexity to the right of that zero and strict concavity to its left. This proves \(E_{0 b_0}g\le\mathbb E g\). For the second end use a double zero at \(a_1\) and a zero at one. The second derivative has its unique zero in \((a_1,1)\) and the residual is negative away from the nodes, giving \(\mathbb E g\le E_{a_1 1}g\). Equality at either end forces support on the two nodes.

Uniqueness follows since a nontrivial linear combination of \(1,z,h,g\) cannot have four distinct zeros. Its second derivative times \(z(1-z)\) is affine, so two distinct interior zeros of that derivative would force the combination itself to be affine. Thus evaluation on any four distinct nodes is invertible. Two representations on at most two nodes each must coincide, padding their union with arbitrary extra points if necessary.

## 2. Where the nodes lie

Write \(m=1-2p\), \(H=-h-g\), \(J=-h+g\), and
\[
 G(z)=\varphi(z/p)-\varphi((1-z)/q),\qquad
 \varphi(r)=r\log r-r+1 .
\]
The two-node law satisfies \(E_{ab}G=0\). We claim \(a+b\ge1\), strictly if \(p<1/2\). For \(p=1/2\) this follows by uniqueness and reflection. Otherwise \(G(p)=G'(p)=0\) and \(G''\) has the sign of \(q-z\), so \(G(a)>0\). Direct substitution gives
\[
 2pq E_{a,1-a}G
 =m\left[H(p)+\frac{J(p)}{1-2p}-H(a)-\frac{J(a)}{1-2a}\right]>0.
\]
Here \(H\) increases on \([0,1/2]\), and \(J\) is strictly concave there with \(J(1/2)=0\), so \(J(z)/(1-2z)\) increases. The sign of \(E_{ab}G\) is that of
\[
 G(b)+(b-p)G(a)/(p-a).
\]
This last function is positive for \(p<b\le q\) and concave thereafter. Since it is positive at \(b=1-a>q\), it cannot vanish earlier. This proves the claim. In particular for interior nodes, the midpoint \(j=(a+b)/2\) belongs to \([1/2,3/4)\), because \(a<p\le1/2\) and \(b<1\).

## 3. Hermite majorization, including the limit at order one

Endpoint nodes were settled in Section 1. Suppose \(0<a<b<1\). Put \(t=\alpha-1\) and
\[
 T_t(z)=p^{-t}z^{1+t}+q^{-t}(1-z)^{1+t},\quad
 L_p(z)=z\log(z/p)+(1-z)\log((1-z)/q).
\]
Since \(\mathbb E L_p(Z)=C\) and \(\mathbb E T_t(Z)=M_{1+t}\), maximizing the following quantity in expectation is equivalent for \(t\ne0\),
\[
 N_t(z)=\frac{T_t(z)-1-tL_p(z)}{t^2},\qquad
 N_0(z)=\tfrac12\left[z\log^2(z/p)+(1-z)\log^2((1-z)/q)\right].
\]
The continuous value at zero follows by differentiating \(T_t\) twice in \(t\), and \(2\mathbb E N_0(Z)=V+C^2\) for the information variance \(V\). In particular no sign reversal occurs when \(t<0\).

Interpolate \(N_t\) by a combination of \(1,z,h,g\), matching values and first derivatives at both nodes. The same second-derivative test with Rolle's theorem gives invertibility for these four conditions. Subtract \(N_t\) from the interpolant to obtain \(R_0\), and put \(W=z(1-z)R_0''\). For \(t\ne0\),
\[
 W(z)=\text{affine}-\frac{1+t}{t}z(1-z)k(z),
 \qquad k(z)=p^{-t}z^{t-1}+q^{-t}(1-z)^{t-1}.
\]
In particular
\[
 W''(z)=(1+t)\left[
 p^{-t}z^{t-2}(1-t+(1+t)z)+
 q^{-t}(1-z)^{t-2}(1-t+(1+t)(1-z))\right].
\]
The latter identity also holds at \(t=0\) by smoothness in the open interval and linearity of the interpolation. Thus \(W\) is strictly convex for all \(-1<t\le1\), including the variance case.

Both the integral and first moment of \(R_0''\) over \([a,b]\) vanish by the interpolation conditions. This forces at least two distinct sign changes in \((a,b)\). Indeed a function with at most one sign change can be multiplied by an affine function to be nonnegative and nonzero. The derivative formulas ensure \(R_0''\) cannot vanish identically on any interval. For \(-1<t\le1\), strict convexity of \(W\) gives the signs \(+,-,+\) separated by the two roots in \((a,b)\).

For \(1<t\le2\), divide \(R_0''\) by \((1+t)/t\) to obtain
\[
 A/z+B/(1-z)-k(z).
\]
The integral and first moment equations imply \(A,B>0\) whenever the mean on \([a,b]\) weighted by \(k\) lies strictly between the means weighted by \(1/z\) and \(1/(1-z)\). Section 4 proves this. Thus \(W\) is strictly positive at both endpoints. At \(t=2\) it is a polynomial of degree at most three. For \(1<t<2\), \(W^{(4)}<0\), since
\[
 [z^t(1-z)]^{(4)}
 =t(t-1)(t-2)z^{t-4}[(t-3)-(t+1)z]>0.
\]
Four distinct zeros would contradict positivity to their right by the degree-three interpolation remainder through those zeros. There are therefore exactly two sign changes, with signs \(+,-,+\) and at most isolated additional zeros.

These signs imply \(R_0>0\) away from the nodes. In the two outer intervals it is strictly convex with its minima at the respective nodes. Between the two changes it is concave, with positive endpoint values. Taking expectations gives the bound and proves strictness unless the posterior has the two-point law.

## 4. The weighted mean comparison

Write \(l=(b-a)/2\). The means weighted by \(1/z,1/(1-z)\) lie strictly below and above, respectively,
\[
  j-\frac{l^2}{3j},\qquad j+\frac{l^2}{3(1-j)} .
\]
Indeed at the paired points \(j\pm x\), the conditional means for these weights are \(j-x^2/j\) and \(j+x^2/(1-j)\). Their paired total weights increase strictly on \(0\le x\le l\), increasing the mean of \(x^2\) above its uniform value \(l^2/3\).

For \(0<s=t-1\le1\), the paired total of \(k\) is nonincreasing by concavity, so it suffices to sandwich the conditional paired means between the two above. Equivalently, writing \(z_\pm=j\pm x\), we need
\[
 z_- k(z_-)\le z_+ k(z_+),\qquad
 (1-z_-)k(z_-)\ge(1-z_+)k(z_+).
\]
The second follows because \(k(z)/z\) is decreasing in the weak sense and \(z_-(1-z_-)\ge z_+(1-z_+)\) for \(j\ge1/2\).

For the first it suffices to use equal coefficients, since \(p^{-t}\ge q^{-t}\) and \(z^{1+s}\) increases. Set \(f(z)=z^{1+s}+z(1-z)^s\). Then \(f'''\le0\) on the open interval by differentiation. The centered secant of \(f\) is the average of its concave derivative and decreases weakly as the half-width grows. Its minimum occurs at half-width \(1-j\), by continuity. There \(f(1)=1\ge f(2j-1)\) because \(2j-1\le1/2\) and \(f(z)\le2z\). This proves both inequalities. The monotone weight comparisons follow, for instance, by integrating the product of the two differences at independent uniform points.

At order three alone the proof is particularly short. The weight \(k\) is an increasing affine function. Its mean is between \(j\) and \(j+l^2/(3j)\), so the two reciprocal weights bracket it strictly by \(j\ge1/2\).

## 5. Sharp slopes

Fix \(0<\alpha\le3,\ \alpha\ne1\). For each fixed prior the upper value is strictly concave as a function of feasible capacity, including zero and the noiseless endpoint when feasible. Mixing two channel laws with a revealed independent choice preserves the same prior and mixes the two capacities and moments. The resulting posterior law has at least three points if the capacities differ, so the upper inequality is strict. The zero-capacity law is the single point \(p\). Hence the largest slope from \((0,1)\) occurs in the limit as capacity tends to zero.

For every \(1/e<p<1/2\), \(G\) as above has a unique zero \(b_p>q\) beyond \(p\), by its curvature and \(G(1)=(-1-\log p)/p<0\). For \(a<p\) tending to \(p\), the equation
\[
 G(b)+(b-p)G(a)/(p-a)=0
\]
has a unique root \(b>q\) tending to \(b_p\). This follows by concavity above \(q\), negativity at one for \(a\) close enough to \(p\), and \(G(a)/(p-a)\to0\). Its two-node law has positive capacity tending to zero. The mass at \(b\) is \((p-a)/(b-a)\), and contributions from \(a\) to the row costs and to \(T_t-1\) are \(O((p-a)^2)\), since \(T_t(p)=1\) and \(T_t'(p)=0\). Thus the sharp slope for that prior is
\[
 \frac{pH_0^\alpha+qB_0^\alpha-1}{\varphi(H_0)},\qquad
 H_0=b_p/p,\quad B_0=(1-b_p)/q,\quad
 \varphi(H_0)=\varphi(B_0).
\]
For the uniform prior the slope is \(\alpha(\alpha-1)\) by the symmetric channel formula.

Equivalently the sharp universal coefficient in \(M_\alpha\le1+K_\alpha C\) is
\[
 K_\alpha=\max_{0\le w\le\infty}
 \frac{(1-B_0)H_0^\alpha+(H_0-1)B_0^\alpha-(H_0-B_0)}
 {(H_0-B_0)\varphi(H_0)},\quad
 H_0=\exp\left(1-\frac w{e^w-1}\right),\quad B_0=H_0 e^{-w}.
\]
The finite positive parameters are exactly the equal-cost pairs by taking \(w=\log(H_0/B_0)\). They correspond to \(p=(1-B_0)/(H_0-B_0)<1/2\) since \(\varphi(1-x)>\varphi(1+x)\) for \(0<x\le1\). Also \(p>1/e\) by the same curvature argument for \(G\) at the root \(b_p<1\). The endpoint limits are \(\alpha(\alpha-1)\) by Taylor expansion and \(e^{\alpha-1}-1\), respectively. The necessary prior bound \(p>1/e\) for positive capacity follows from the sign of \(G\) as in [sharp.tex](../uniform-moments/sharp.tex). At order three the maximand simplifies to
\[
 K_3(w)=\frac{(H_0-1)(1-B_0)(1+H_0+B_0)}{1-H_0 w/(e^w-1)} .
\]

At order one the unnormalized slope is zero. For the normalized objective \(\mathbb E N_t\), the slope at fixed prior is obtained by subtracting \(t\) from the above fixed-prior coefficient and dividing by \(t^2\). At \(t=0\) the same two-node argument, applied directly to \(N_0\), gives
\[
 \lim_{C\downarrow0}\max_{\text{prior fixed}}
 \frac{V+C^2}{2C}=
 \frac{pH_0\log^2 H_0+qB_0\log^2 B_0}{2\varphi(H_0)} .
\]
This is also the limit of the normalized coefficient by differentiation at \(t=0\), using \(pH_0\log H_0+qB_0\log B_0=\varphi(H_0)\). The value for the uniform prior is one. No interchange of limits and maximization over priors is needed.
