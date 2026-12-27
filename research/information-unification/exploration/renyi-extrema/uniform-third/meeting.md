# Where the two local thresholds meet

Use [transition.md](transition.md), [global-transition.md](global-transition.md) and [quartic-sign.md](quartic-sign.md). The two increasing analytic thresholds \(t_A(C)\) and \(t_U(C)\) meet just once. At the intersection
\[
 4.1812861047<r<4.1812861048,\quad
 .6909620355750<C<.6909620355756,\quad
 11.0944213004<t<11.0944213010 .
\]
Recall that the moment order is \(1+t\). The lower threshold is \(t_A\) to the left and \(t_U\) to the right.

Among **all** finite binary-input channels at fixed capacity, the BSC is a strict local maximum for \(0<t\le\min(t_A,t_U)\) and admits arbitrarily close strict improvements above this minimum. Here locality uses the prior and the posterior law with weak convergence, identifying repeated posteriors. This statement includes equality at the local threshold. It does not by itself identify the global threshold there.

## 1. One intersection

View both thresholds as functions of \(r\). Up to \(r=2\), \(t_A<3<t_U\) by evaluating \(D(3,2)>0\) in [transition.md](transition.md) and using monotonicity. On each of the intervals
\[
 [2,3],\quad[3,3.5],\quad[3.5,3.75],\quad[3.75,4],
\]
the upper endpoint \(t_A\) lies below the respective separator \(4.5,6,8,9.5\), and the lower endpoint \(t_U\) lies above it. At \(r=4\), \(t_A>8\). The [directed check](local4.cpp), routine `meeting`, verifies these endpoint signs. At the left bound on the intersection it separates \(t_A<t_U\) by \(11.0944213004\), and at the right bound it separates \(t_U<t_A\) by \(11.0944213010\). The tested uniform-prior sign is that of \(C(t+1)(1-e^{-2rt})/(2r)-(1-z)-ze^{-2rt}+(2(1-z))^{-t}\), with \(z=1/(1+e^{2r})\). Reproduce with `sh local4.sh`.

It remains to show that \(t_A/t_U\) increases strictly for \(r\ge4\). Both orders exceed eight there. Put
\[
 P(r,t)=1-x+\frac{2}{e^{2tr}-1}+\frac{2d}{S^2-1}\Gamma,\qquad
 \Gamma=\frac{t\coth(tr)-\coth r}{t+1}.
\]
The asymmetric transition solves \(trP=1\). Logarithmic differentiation gives
\[
 (1+tP_t/P)t_A'/t_A=-1/r-P_r/P .
\]
On that curve \(1+tP_t/P>0\) since \(D_t>0\) and \(D=P-1/(tr)\). Also \(tP_t/P\le t\Gamma_t/\Gamma\le2.01/(8-1.01)<.29\), using \(\Gamma_t>0\), \(\coth r<1.01\), and the negative derivative of \(\coth(tr)\). Each summand of \(P\) has logarithmic \(r\)-derivative below \(-1.4\). This is immediate for the first two. For the last, \(d'/d\le1/(r^2d)\le1/12\), \((\log(S^2-1))'>2B(r)>1.5\), and \(\Gamma_r/\Gamma\le1/[\sinh^2 r(t-\coth r)]<.001\). Consequently \(t_A'/t_A>.89\).

For \(t_U\), write \(E=e^{-2rt},\, z=1/(1+e^{2r})\) and \(H=2(1-z)\). Its equation is \(C(t+1)/(2r)=V\), where
\[
   V=\frac{1-z+zE-H^{-t}}{1-E}.
\]
Here \(z<.00034,\ H>1.999\), and the numerator exceeds .99. Therefore
\[
 (t+1)V_t/V\le(t+1)(\log2)1.999^{-t}/.99<.03,
 \quad
 V_r/V\le 2z(1+tH^{-t})/.99<.001 .
\]
Use that \((t+1)1.999^{-t}\) decreases for \(t\ge8\). Differentiating gives
\[
 [1-(t+1)V_t/V]t_U'/(t_U+1)=1/r-C'/C+V_r/V<.251,
\]
hence \(t_U'/t_U<.30\). This proves the claimed single intersection.

## 2. Equality at the local threshold

The strict comparisons on either side of the minimum follow from Section 3 of [global-transition.md](global-transition.md). If \(t=t_A<t_U\), the strict negative quartic term and the persistence of the fixed-prior Hermite majorant settle equality. At \(t=t_U\le t_A\), an extra contact at the center needs attention.

In this section let \(m\) denote the **input** bias, \(p=(1-m)/2\), and write \(s=2Z-1\) for the centered posterior. The objective at one posterior is
\[
 F(s,m)=\tfrac12[(1+s)^T(1-m)^{-t}+(1-s)^T(1+m)^{-t}],\qquad T=1+t.
\]
Use the Hermite interpolant \(I\) to \(F\) at the analytic two-node law with prior \(p\) and capacity \(C\). In this coordinate the interpolation space is \(1,s,c(s),J(s)\), where
\[
 J(s)=\tfrac12[(1+s)\log(1+s)-(1-s)\log(1-s)] .
\]
The constraints are \(\mathbb E s=-m,\ \mathbb E c=C+c(m),\ \mathbb E J=-mC-J(m)\). Let \(R=I-F\). At \(m=0\),
\[
 I(s,0)=1+a c(s),\quad a=b_t'(C),
 \qquad R_{ss}(0,0)=a-Tt>0,\quad R_{ss}(x,0)=a/U-F_{ss}(x,0)>0.
\]
The strict inequalities follow from the chord contact strictly above the initial slope and strict concavity at the contact capacity. The gap vanishes only at \(0,\pm x\).

For small \(m\) the gap stays nonnegative outside a fixed small neighborhood of zero by the same compactness and double-contact argument as in [global-transition.md](global-transition.md). Near zero it has a unique analytic local minimum \(R_{\min}(m)\), even by reflection, so \(R_{\min}=O(m^2)\). The expectation of \(I\) at every feasible law equals the two-output value, by interpolation and the constraints. If \(t_U<t_A\), that value falls by a strictly positive multiple of \(m^2\) near zero by the quadratic test. In a sufficiently small weak neighborhood of the BSC the mass near the central contact can be made arbitrarily small. Therefore the possible gain from a negative \(R_{\min}\) is dominated. At \(m=0\) equality forces the two outer contacts by the fixed capacity. This establishes strict local optimality in this case.

## 3. At the intersection the center gap opens upward

Here \(t=t_A=t_U\). We show \(R_{\min}(m)>0\) for all sufficiently small \(m\ne0\). Expand the coefficients of the interpolant at the fixed pair \(C,t\),
\[
 I(s,m)=1+a c(s)+m[Ls+D_0J(s)]+m^2[P+Q c(s)]+O(m^3).
\]
Write \(\mathcal A(C,t)\) for the quadratic coefficient of the two-output value in the input bias. Then \(\mathcal A=A/B(r)^2\) in the notation of [transition.md](transition.md), since the derivative of the input bias with respect to the output bias is \(d/x=B(r)\). Thus \(\mathcal A=0\). Taking expectations gives
\[
 P+QC=L+D_0(C+1)-a/2 .
\]
Also \(\mathcal A_C=Q-D_0\). Indeed at fixed prior the capacity derivative of the two-output objective is the coefficient of \(c\) in \(I\) minus \(m\) times the coefficient of \(J\). Differentiate the two-node sum with the interpolant frozen at the given capacity. Its values and first derivatives agree with the objective at both nodes, and only the two displayed constraints depend on capacity. Therefore
\[
 R_{\min}(m)=
 \left[-C\mathcal A_C-\frac{(L+D_0-a)^2}{2(a-Tt)}\right]m^2+O(m^4).       \tag{1}
\]
To see this directly, before minimizing, the quadratic part at the origin in \((s,m)\) is
\((a-Tt)s^2/2+(L+D_0-Tt)sm+(P-Tt/2)m^2\).

The coefficient in (1) is positive with room to spare. From Section 1, \(D_r=P_r+1/(tr^2)<-1.15/(tr)\) at the transition, where \(P_r\) here means the derivative of the function used in Section 1. Since \(C'(r)=rU\) and \(a=T\sinh(tr)/(r\cosh^t r)\), the exact quadratic formula yields
\[
   -C\mathcal A_C/a=-\frac{Ct(S^2-1)}{2U B(r)^2}D_r>4500 .
\]
Indeed \(4.18<r<4.19,\ 11<t<11.1,\ C>.68,\ .0009<U<.001,\ S^2-1>50\), and \(0<B(r)<1\).

For the remaining term put \(Z(s)=[(1+s)^T-(1-s)^T]/2\), \(b_0=R_{ss}(x,0)\), and let \(v\) be the velocity in input bias of the upper node at zero. Reflection gives the same velocity for the lower node. Differentiating the constraints on \(s,J\) gives
\[
 v=\frac{x(C+1)-J(x)}{J(x)-xJ'(x)}
   =\frac{x-rU}{r-x},\qquad 0<v<.315.
\]
Differentiating the double contact at \(x\) gives
\[
 Lx+D_0J(x)=tZ(x),\qquad L+D_0J'(x)=tZ'(x)-v b_0 ,
 \quad D_0=\frac{t[Z(x)-xZ'(x)]+xv b_0}{r-x}.
\]
The above box gives \(x>.999,\ .68<J(x)<x,\ a>2500,\ b_0/a<1/U\). Also \(0<tZ(x)/a<8.5\) and \(0<t Z'(x)/a=tr\coth(tr)<47\). These follow by writing the differences of powers with ratio \(e^{-2r}\). Thus \(-15<D_0/a<113\) and \(|L+D_0-a|<46a\) by the first contact equation. Since \(a-Tt>.9a\), the term subtracted in (1) is below \(1200a\). This proves positivity.

Consequently the Hermite interpolant is a strict majorant away from its two nodes at nearby nonuniform priors. The strictly negative quartic coefficient then proves strict local optimality also at the meeting of the thresholds.

## 4. A test for a global gap

Let \(t_L(C)=\min(t_A(C),t_U(C))\). If at any \(C_0\) the BSC is uniquely globally optimal at \(t=t_L(C_0)\), that same conclusion holds along the local threshold for all capacities in an open neighborhood of \(C_0\).

Indeed the strict local tests above hold uniformly along the threshold in a neighborhood. If \(t_A<t_U\), the strict negative quartic and the strictly positive center gap persist. If \(t_U<t_A\), the negative quadratic and the uniform \(O(m^2)\) estimate for any possible central loss persist. At the intersection the center minimum at \(m=0\) is nonnegative along both curves wherever they are the active threshold, by the uniform-prior tangent test. Its coefficient of \(m^2\) remains strictly positive by (1). Thus the majorant persists there, and the two-output objective has nonpositive quadratic and strictly negative quartic. In all three cases compactness of the maximizing laws with at most three points proves the assertion, since along any counterexample sequence all maximizers converge to the BSC by the assumed uniqueness at \(C_0\).

Consequently a failure of \(t_G=t_L\) anywhere would force a distinct tied global maximizer at the local threshold at some intermediate capacity. More precisely, every connected component of the open set \(t_G<t_L\) is bounded away from zero and full capacity by [global-transition.md](global-transition.md). At each endpoint, continuity gives \(t_G=t_L\), and the preceding neighborhood test rules out uniqueness. A tied competitor must use a nonuniform prior, since the uniform-prior chord test gives uniqueness even at its contact capacity. This narrows the remaining global question to ruling out, or finding, a separated nonuniform optimizer.
