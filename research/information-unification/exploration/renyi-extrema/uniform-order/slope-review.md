# Independent review of the sharp slope

**Assessment.** I found no substantive error in the slope proof at any positive order. The proof uses the fixed-prior two-node result through order four, and propagation from \(t_c<5/2\) suffices for the unrestricted high orders. The last three sections below give additional positive-capacity results. They establish the exact **local** order-three transition, exclude the other endpoint at every interior capacity, and yield a unique optimizing branch near zero. They do not prove global uniqueness at all intermediate capacities.

**Wording.** The theorem explicitly excludes order one when describing the limiting bias. The abstract should also exclude it. At this order every channel attains equality. In the last paragraph of [propagate.tex](propagate.tex), put the same exception before the statements about all near-extremizing sequences. For the one-variable formula at the top of [nodes.tex](nodes.tex), writing \(0<\alpha\le4\) explicitly would remove a possible reading that the formula includes orders above four.

## Algebra and coverage

- At a fixed prior the mixture argument in [slopes.tex](slopes.tex) gives strict concavity for every \(\alpha\ne1\) through four. Distinct capacities give distinct posterior laws, and two laws of the same mean with two nodes each cannot have exactly the same support unless they coincide. The fixed-prior limit as the lower node tends to \(p\) uses the centered costs \(\varphi\). The common node contributes quadratically. The limiting pair has \(pH+qB=1\) and equal costs \(1-aH\). Thus the formula works on both sides of one. The order-one normalization by \((\alpha-1)^2\) has no sign reversal.
- In [shape.tex](shape.tex) the identities \(pH=(1-B)/(1-s)\), \(qB=s(H-1)/(1-s)\), \(a'=-b\), \(v'=-bl\) give the stated \(N,C_0,Q\) and both derivatives. The direct gap equals \(C_0 L H^{1-t}(Q-k_t)\) and the charge equals \(L H^{1-t}Q'\), with positive factors. At a stationary point \(k_t''=(C_0'/C_0)Q'\). The term \(w l\to1\) at infinity supplies the positive sign at the critical root, where the leading constant cancels. On \(w\ge16\), \(9w e^{-w}<.01\), \(.99/w<l<1/(w-1)\) and \(j<w\) indeed imply \(l'<-1/(2w^2)\). The positive terms in the charge are at most \(b(11/(w-1)+3)\).
- The exponential-polynomial argument applies on the whole real \(t\)-axis at fixed finite \(w>0\). The rates \(\log B,0,\log H\) are distinct. The \(tH^t\) coefficient is \(pH L'/C_0>0\). Zeros at \(-1,0\), with multiplicity at least two at zero, plus the sign-changing zero between \(5/3\) and \(t_c\), exhaust the multiplicity bound. This proves the claimed signs, including \(-1<t<0\), and gives strict monotonicity of the interior optimizer.
- For [propagate.tex](propagate.tex), \(P(5/3)=-80/81\), \(P'(5/3)=14/27\) and \(f''(1)>1/9\). The fourth derivative is strictly negative. The endpoint test and strict concavity of \(F''\) give \(F>0\) in the open interval. The ratio \(N'/D'\) has derivative a negative exponential plus a faster-decaying positive one, or just a negative term for \(B=0,A<e\). Hence \(D N'/D'-N\) cannot cross back above zero after it is negative. At positive capacity at least one output has a nonconstant likelihood pair. Neither atom has mass \(1/e\), giving the requisite strictness. The compactness argument for near equality may first replace channels with same-prior maximizing laws of at most three points, preserving capacity.

## Series and interval computation

Writing \(r=w/2,\ z=r^2\), I get \(Ha=D/S\) and
\[
 S[N+1]=D^t[\sinh((1+t)r)-D\sinh(tr)]/r .
\]
This gives precisely \(P,J\). I also expanded directly in \(w\), starting with \(a=w/(e^w-1)\), and recovered both displayed Taylor coefficients and the zero odd powers through \(w^5\). An exact check at nine distinct integers suffices since the coefficient through \(w^5\) after division has degree at most seven in \(t\). The cubic in the \(z^2\) coefficient is \(-56/3\) at \(t=5/3\).

All disk bounds check. In particular \(|S|\ge 2-S(2)>.63\), \(|2zS'|<.82\), and \(|P|\le29(51+4\cdot13)+1.37<10^4\). The discarded bound \(10^4(65^2+2\cdot65+3)2^{-64}\) is below \(2^{-36}\) even with the two differentiations. The [verifier](shape.cpp) implements the stated recurrences, removes the constant term before the simultaneous Horner evaluation and enlarges each of the three results by this tail. The adjacent subintervals share the same midpoint and the lower order endpoint \(1.65625\) is dyadic and below \(5/3\). All proof arithmetic goes through the full MPFR path of [directed.hpp](../uniform-binary/directed.hpp). Native widths only schedule subdivisions. The root-bracket integers are exact binary64 inputs, and the reported \(K_3,p\) enclosures lie well within the decimal bounds.

The following reproduce my checks from the proof folder. The output matched [shape.log](shape.log) byte for byte, including 753 order slabs, 8,111 series boxes, 52,271 direct boxes and all four scalar brackets.

```sh
sh uniform-order/replay.sh > shape-audit.log
diff -u uniform-order/shape.log shape-audit.log
python3 -B uniform-order/taylor_audit.py
```

The last command is a local independent check using exact fractions for the formal expansion and factorial remainders for the analytic constants.

## Additional result 1. The unique small-capacity branch

Fix \(5/3<t<t_c\) and use the notation of [slopes.tex](slopes.tex), with \(w\) near \(w_t\), \(p=p(w)\), \(b_0=pH\), \(d=b_0-p\) and \(\tau=\varphi(H)\). Write the lower posterior as \(p-\epsilon\). The equation
\[
 G(b)+(b-p)G(p-\epsilon)/\epsilon=0
\]
is analytic after filling in the removable quotient. Since \(G'(b_0)<0\), its solution is analytic near \((w_t,0)\), with
\[
 b=b_0-\frac{d G''(p)}{2G'(b_0)}\epsilon+O(\epsilon^2).
\]
Capacity is \(\tau\epsilon/d+O(\epsilon^2)\), so \(C\) is itself an analytic coordinate. The fixed-prior optimal value \((M_{1+t}-1)/C\) therefore extends analytically through \(C=0\). Its boundary function is \(k_t(w)\), with a unique maximizer and strictly negative second derivative. The implicit function theorem produces one analytic maximizing branch \(w(C)\). Every global maximizer tends to \(w_t\) by the slope proof, and its lower node tends to the prior since \(b>q\) and \(C\to0\). Thus this branch is the unique global optimizer at all sufficiently small positive capacities, up to relabeling and splitting.

In fact the global maximum equals
\[
 1+k_t(w_t)C+\lambda C^2+O(C^3),
\quad
 \lambda=\left(\frac d\tau\right)^2
 \left[\frac{t(1+t)-k_t(w_t)}{2pq}
 -\frac{G''(p)(T_t'(b_0)-k_t(w_t)w_t)}{2G'(b_0)}\right]
\]
with all quantities evaluated at \(w_t\). Expand \(T_t-1-k_t L_p\) at the two nodes. It vanishes doubly at \(p\) and vanishes at \(b_0\), with \(L_p'(b_0)=w_t\). The shift \(w(C)-w_t=O(C)\) affects only the cubic and later terms because \(k_t'(w_t)=0\). At order three the quadratic coefficient is approximately \(-3.37563\).

## Additional result 2. A sharp local transition at order three

Use \(u>y>v\) from [nodes.tex](nodes.tex), \(m=1-2y\), \(x(m)=2u-1\), and \(-x(-m)=2v-1\). These are analytic near \(m=0\) at fixed interior \(C\). In terms of \(c(x)=[(1+x)\log(1+x)+(1-x)\log(1-x)]/2\),
\[
 c(x(m))+x(m)\operatorname{atanh}m-\tfrac12\log(1-m^2)=C .
\]
Write \(x=x(0)=\tanh r,\ C=r\tanh r-\log\cosh r,\ g=x/r,\ U=1-x^2,\ d=1-g\). Expanding \(x(m)=x-gm+h m^2+j m^3+k m^4+O(m^5)\) gives
\[
 h=-[g^2/(2U)-g+1/2]/r,\quad
 j=-[-gh/U-xg^3/(3U^2)+h+x/3]/r,
\]
\[
 k=-[(h^2-2gj)/(2U)+xg^2h/U^2+(1+3x^2)g^4/(12U^3)+j-g/3+1/4]/r.
\]
Let \(P=x^2+2xh-d^2\). The two-output objective is
\[
 M_3=1+3x^2+A m^2+B m^4+O(m^6),
\quad
 A=3P+4x^2d,\qquad
 B=(3+4d)P+3(h^2+2xk-2dj)+4x^2(j+d).
\]
For instance, this follows by writing \(X=[x(m)+x(-m)]/2\), \(D=m+[x(m)-x(-m)]/2\). The exact objective minus one is \((X^2-D^2)[3+4mD/(1-m^2)]/(1-m^2)\).

The quadratic coefficient changes sign exactly once. Indeed
\[
 16r^3\cosh^3(r) A =
 -3\sinh(5r)+(3-4r^2)\sinh(3r)+(6+60r^2)\sinh r
 +12r(\cosh(3r)-\cosh r)+16r^3(\cosh(3r)-4\cosh r).
\]
In the odd series, coefficients of \(r^n/n!\) vanish for \(n=1,3,5\), are \(53760,129024,-42949632\) for \(n=7,9,11\), and are negative thereafter. For \(n\ge13\) they are bounded above by \(-3\cdot5^n+[3+4n+16n^3/27]3^n<0\), by the value at 13 and the decrease of \(n^3(3/5)^n\). Dividing by \(r^9\) gives a strictly decreasing function with strictly negative derivative and opposite endpoint signs.

At this simple zero,
\[
 1.51296370962<r_*<1.51296370964,\quad
 .50577015390<C_*<.50577015400,\quad -3.011<B_*<-3.010 .
\]
These enclosures follow by direct interval substitution into the formulas above. Use \(\exp(2r)\) through degree 40 with the first omitted term divided by \(1-2r/42\) for the upper remainder. For capacity use \(C=\log2-2r/(1+e^{2r})-\log(1+e^{-2r})\), the \(\operatorname{atanh}(1/3)\) series through degree 49 for \(\tfrac12\log2\), and the alternating logarithm through degree 20 with its next term. I used the local rational cross-check `python3 -B work/dec26-review/uniform/noupp/local3.py`.

Thus the BSC is a strict local minimum for \(C<C_*\), a strict local maximum for \(C\ge C_*\), and has a strictly negative quartic term at \(C_*\). Just below the transition the unique nearby asymmetric stationary branch is a local maximum with
\[
 (1-2y)^2=-A(C)/(2B_*)+O((C-C_*)^2).
\]
This follows from the implicit function theorem in \(m^2\). It does not exclude other stationary points far from the symmetric channel.

## Additional result 3. The Z-channel endpoint never maximizes at order three

At \(y=1-e^{-C}\) one has \(v=0\). Put \(h=1-u,\ T=-\log h/(1-h),\ t=hT,\ r=e^t\) in this section only. The equal-cost equation gives \(y=u/(u+r)\) and \(\operatorname{logit} u-\operatorname{logit} y=T\), where \(\operatorname{logit} z=\log(z/(1-z))\). At the endpoint from the right, implicit differentiation gives \(v'=0\) by the diverging log odds and \(u'=(r-h)(u+r)/(rT)\). The third moment at \(v=0\) is
\[
 u^2/y+(1-3y+3yu-yu^2)/(1-y)^2.
\]
Substitution yields
\[
 \frac{Tr^3}{(u+r)^2}M_3'(y)
 =(r-h)(2r^2+1+h-2h^2)-T[r(r^2-1+h+h^2)+2h(1-h^2)] .
\]
This is strictly positive. First, \(0<t<1\), \(hT^2\le1\) and \(h\le t/(2-t)\). The first two bounds follow from \(T\le1/\sqrt h\) by \(\sinh z\ge z\) at \(z=-\frac12\log h\). The third follows from \(T\ge2/(1+h)\) by the lower bound on \(\operatorname{atanh}\). Also
\[
 1-e^{-2t}\le\frac{2t}{1+t+.3t^2}.
\]
Indeed \(t\cosh t-(1+.3t^2)\sinh t\) divided by \(t^3\) has all nonconstant coefficients negative and is positive at one since \(e^2<23/3\).

Write \(D=(t+.3t^2)/(1+t+.3t^2)\). The displayed derivative after scaling is bounded below by
\[
 F(r,h)=2Dr^3-2hr^2+(r-h)(1+h-2h^2)-tr(1+h)-2t(1-h^2).
\]
Here \(T(1-r^{-2})\le2hT^2/(1+t+.3t^2)\) was used. This lower bound decreases with \(h\) and increases with \(r\) on \(0\le h\le t,\ r\ge1+t\). For the first derivative use \(4h(t-r+h)\le0\), and for the second use \(Dr\ge t\) in \(6Dr^2-4hr\ge2tr\). Thus substitute \(h=t/(2-t)\), \(r=1+t+t^2/2\). The result is positive by direct expansion. With \(t=z/(1+z)\), multiply by \(40(2-t)^3(1+t+.3t^2)(1+z)^{11}\) to get the coefficients, low degree first,
\[
 320,\ 3040,\ 13088,\ 34208,\ 61464,\ 80896,\ 79332,\ 56276,\ 26796,\ 7512,\ 950,\ 15 .
\]
This excludes the left endpoint for every interior capacity. In particular every global maximizer for \(0<C<C_*\) is asymmetric and interior, by the local transition and the two-output reduction.
