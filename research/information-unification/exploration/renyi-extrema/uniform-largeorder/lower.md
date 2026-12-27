# The binary lower envelope at high order

**Theorem.** Let \(t\ge32\) be real, \(T=t+1\), and \(L=\log 2\). Use any finite binary-input channel at any Shannon-capacity-achieving prior. For \(0\le z\le1/2\), set
\[
 e(z)=-z\log z,\quad g(z)=-(1-z)\log(1-z),\quad H=e+g,\quad J=e-g,
\]
\[
 f(z)=z-z^T,\quad k(z)=(1-z)-(1-z)^T,\quad F=f+k,\quad G=k-f .
\]
Use continuous endpoint values. Let \(z_*\) maximize \(F/H\), write \(h_*=H(z_*)\), and put \(a=F(z_*)/h_*\). At capacity \(C\) in nats with \(L-C\le h_*\), the order-\(T\) likelihood moment satisfies the sharp bound
\[
                  2^{-t}M_T\ \ge\ 1-a(L-C).                 \tag{1}
\]
Equality at positive capacity requires a uniform prior and posteriors supported on
\(\{0,z_*,1-z_*,1\}\). The symmetric mixture of the noiseless channel and the binary symmetric channel of crossover \(z_*\), with the choice revealed at the output, attains the whole segment.

Thus this proof covers the **terminal segment** for every \(T\ge33\). Section 6 explains the propagation to the curved part of the lower envelope and what it needs at smaller orders. All finite decimal constants below are rational bounds. [constants.py](constants.py) verifies the scalar estimates by rational arithmetic.

## 1. The symmetric contact

For the uniform prior the normalized moment of the binary symmetric channel of crossover \(z\) is \(1-F(z)\) and its capacity is \(L-H(z)\). The ratio \(F/H\) rises then falls, with a unique maximizer \(z_*\) strictly between zero and \(1/2\).

For completeness, write \(v=\frac12\log((1-z)/z)>0\). Then
\[
 \frac{F'}{H'}=T2^{-t}\frac{\sinh(tv)}{v\cosh^t v}.
\]
The sign of its derivative in \(v\) is that of
\[
        tv\cosh((t-1)v)-\sinh(tv)\cosh v.
\]
The coefficient of \(v^{2n+1}\) multiplied by \(2(2n+1)!/(t-1)^{2n}\) is
\[
       4nt+t+1-(t+1)\left(\frac{t+1}{t-1}\right)^{2n}.
\]
This is strictly concave in \(n\), zero at zero, positive at one for \(t>3\), and eventually negative. There is exactly one positive zero of the derivative. Indeed dividing the series by the power at its last positive coefficient gives a strictly decreasing function with opposite signs at the two ends of the ray. Accordingly \(F'/H'\) increases and then decreases as \(z\) increases. The derivative of \(F/H\) has the sign of \(H F'/H'-F\), whose derivative is \(H(F'/H')'\). The expression starts at zero and ends negative, since \(LtT<2^t-1\). This proves the assertion. The same proof applies to every \(t\) above the erasure cutoff.

## 2. A scalar inequality sufficient for arbitrary priors

Put
\[
 B=\frac{G(z_*)}{J(z_*)},\qquad Q=aH-F,\qquad D=G-BJ .
\]
The main estimate will be
\[
 \boxed{\quad D^2\le4(.155t) H Q\qquad(0\le z\le1/2).\quad}       \tag{2}
\]
Here \(D\) is the negative of \(f-k+B(e-g)\), which leaves the squared test unchanged.

To see the application, label the inputs so that \(p=(1-m)/2\le1/2\), \(q=(1+m)/2\). For positive capacity the prior is interior and \(0\le m<1-2/e<.265\), as shown in [the erasure proof](../uniform-erasure/erasure.tex). Under the output law let \(X\) be the posterior probability of the input of mass \(p\). Write \(z=\min(X,1-X)\), \(\epsilon=1\) if \(X\ge1/2\) and \(-1\) otherwise, and \(h=L-C\). The two equal row divergences give
\[
 \mathbb E[-X\log X]=p(h-\log(1-m)),\qquad
 \mathbb E[-(1-X)\log(1-X)]=q(h-\log(1+m)).
\]
Consequently
\[
 \mathbb EH(z)=h-I_m,\qquad \mathbb E[\epsilon J(z)]=mh-J_m,
\]
where
\[
 I_m=\tfrac12\{(1+m)\log(1+m)+(1-m)\log(1-m)\},\qquad
 J_m=\tfrac12\{(1+m)\log(1+m)-(1-m)\log(1-m)\}.
\]
Define
\[
 S=\tfrac12[(1-m)^{-t}+(1+m)^{-t}],\qquad d=\tanh(t\operatorname{atanh}m).
\]
Since \(S(1\pm d)=(1\mp m)^{-t}\) and \(\mathbb EX=p\), the normalized moment is
\[
  2^{-t} M_T=S[1-md-\mathbb E F-d\mathbb E(\epsilon G)].
\]
Subtract the right side of (1) and divide by \(S\). What remains is
\[
 (1-1/S)(1-ah)-md+aI_m+d B(J_m-mh)+\mathbb E[Q-d\epsilon D].       \tag{3}
\]
By (2) and completing a square the last term is at least \(-.155t\,d^2(h-I_m)\).

The contact estimates proved below are
\[
 w_*=Tz_*<.46,\quad a>5,\quad B\ge a,\quad
 a/t>.34w_*,\quad t h_*<2.23 .
\]
Use \(1-1/S\ge d^2/2\), since \(1/S=(1-m^2)^{t/2}\sqrt{1-d^2}\), and \(d\le tm\) by concavity of \(\tanh\). Also \(J_m\ge.96m\) by its derivative \(1+\frac12\log(1-m^2)\), and \(I_m\ge0\). Since \(h\le h_*<.07\),
\[
 d [B(J_m-mh)-m]\ \ge\ d m(.89a-1)
 \ \ge\ .69d^2 a/t \ \ge\ .234d^2 w_* .
\]
Moreover \(1-ah\ge (1-z_*)^T\ge e^{-1.015w_*}\ge1-1.015w_*\).
It follows that the first four terms of (3) together are at least
\[
 d^2[.5-(.5075-.234)w_*]>.155(2.23)d^2
\]
when \(d>0\). Hence (3) is strictly positive in this case. If \(d=0\), it reduces to \(\mathbb EQ\), with zeros exactly at the claimed posterior support. The argument does not require the prior deviation to shrink at a prescribed rate as the order grows.

## 3. Quantitative contact bounds

Use \(u=1-z,\ w=Tz,\ \ell=-\log z,\ \eta=g/z,\ b=H/z=\ell+\eta,\ P=F/z\) for \(0<z\le1/2\). The series
\[
  \eta=1-\sum_{n\ge1}\frac{z^n}{n(n+1)}
\]
gives \(1-z/[2(1-z)]\le\eta\le1\), and \(-zb'(z)=-\log(1-z)/z\).
For \(0<w\le.46\) put
\[
 N(w)=1-.484w+w^2/6,\qquad U(w)=1/2-w/3+w^2/8-w^3/30.
\]
In this range
\[
 P/T\le N(w),\qquad -zP'(z)\ge tw\,U(w),\qquad -zb'(z)\le1.008 .   \tag{4}
\]
The first follows by expanding \(1-(1-z)^T\) through degree three with a nonpositive remainder, using \(t/(2T)>.484\). For the second use
\[
 P=T\int_0^1(1-zy)^t\,dy-z^t .
\]
In its derivative, \((1-zy)^{t-1}\ge e^{-wy}\) by \(\log(1-x)\ge-x/(1-x)\), since \(w\le1\). Integrate \(y e^{-wy}\) with its cubic Taylor lower bound on the exponential. The last estimate in (4) follows from \(-\log(1-z)/z\le1+z/[2(1-z)]\).

For the same range \(P/(tb)<.166\). Indeed \(\log T\ge\log33>3.49\), \(-\log .46>.776\), \(\eta>.986\), and the tangent bound
\[
 \ell\ge 3.49+.776+1-w/.46
\]
applies. Replace \(w^2\) in \(N\) by \(.46w\) and check the resulting affine comparison at \(0,.46\), using \(T/t\le1.032\). At \(w=.46\) we have \(wU(w)>.166(1.008)\). Therefore \(P/b\) has negative derivative there, so \(w_*<.46\) and \(a/t<.166\).

At the contact, \(-zP'=a(-zb')\). From (4) and \(U(w)\ge U(.46)>.34(1.008)\) we obtain \(a/t>.34w_*\). Also
\[
  t h_*=\frac{t F(z_*)}{a}\le1.008\frac{N(w_*)}{U(w_*)}<2.23 .
\]
The last comparison is polynomial on \([0,.46]\). The test at \(z=.4/T\) gives
\[
 a\ge\frac{.3296 T}{.4(\log T+1.917)}>5 .                       \tag{5}
\]
Indeed \(F(.4/T)\ge1-e^{-.4}-(.4/T)^T>.3296\), \(\eta\le1\) and \(\log(2.5)<.917\). The displayed lower bound increases from \(T=33\).

At \(z=z_*\) use \(G=F-2z(1-z^t)\) to get
\[
 \rho:=B/a-1=\frac{2[\eta-(1-z^t)/a]}{\ell-\eta}.
\]
This is positive. For \(32\le t\le64\), use \(1-z^t>.999,\ a<.166(64),\ \ell-\eta>3.49+.776-1\) to get \(\rho<.56\). Above 64 simply use \(\log65>4.17\) in the denominator. This proves all the contact bounds.

## 4. Proof of the squared estimate for \(0<w\le1\)

Off the contact, the bound to prove is \(D^2/(4 H Q)\le .155t\). Put \(\mathcal Q=Q/z=ab-P\), and use \(r=\log z\) for the next derivatives. The derivative of the integral for \(P\) gives
\[
 -P_{rr}=tw\int_0^1 y(1-zy)^{t-2}(1-tzy)\,dy+t^2z^t
      \ge tw\int_0^1 y(1-wy)e^{-wy}\,dy .
\]
Here \(1-wy\ge0\), and the same exponential lower bound as in (4) applies. Also \(\eta_{rr}\ge-z/[2(1-z)^2]\) by its series. It follows that
\[
 \mathcal Q_{rr}\ge ctw,\qquad
 c=\begin{cases}.25&0<w\le .46,\\ .10&0<w\le1.\end{cases}          \tag{6}
\]
Indeed the last integral decreases in \(w\) up to one. At \(.46\) and 1 its lower bounds are \(.261,.1036\), respectively. These follow from the alternating series for \((1-x)e^{-x}\) through degree seven, integrated against \(y\). The \(\eta\) debit after division by \(tw\) is at most \(.166/[2(33)(1-1/33)^2]<.0027\).

The value and first derivative of \(\mathcal Q\) vanish at the contact. Applying (6) on the interval between \(w,w_*\) and using \(w_{rr}=w\) gives
\[
 \mathcal Q\ge ct\,[w-w_*-w_*\log(w/w_*)]
       \ge\frac{ct(w-w_*)^2}{2\max(w,w_*)}.                   \tag{7}
\]
The second inequality follows by integrating \(1-w_*/w\), bounding the denominator by the larger endpoint.

Two cancellations control opposite signs of \(D\). Put
\[
 R_1=(D+Q)/z=(a+B)\eta-(B-a)\ell-2(1-z^t),
\quad
 R_2=(D+(B/a)Q)/z=2B\eta-2(1-z^t)-\rho P .
\]
Both functions vanish at \(z_*\). The first is strictly concave in \(z\) throughout \((0,1/2]\), since \(\eta''\le-1/3\), \(B-a>0\) and \(2t(t-1)2^{2-t}<.001\). It is positive at \(1/2\) by uniqueness of the contact. Consequently \(D\ge-Q\) for \(z\ge z_*\), and \(D<-Q\) for \(z< z_*\). The second function has the one-sided derivative bound
\[
 \frac{dR_2}{dw}\le \rho t/2+(2+\rho)\frac tT z^{t-1}<.281t .        \tag{8}
\]
Here \(\eta\) decreases and the integral formula for \(P\) gives \(-P_w\le t/2+(t/T)z^{t-1}\).

**Above the contact, \(w_*\le w\le1\).** If \(D\le0\), (2) follows from \(-D\le Q\le aH\). If \(D>0\), use \(D/z\le R_2\le.281t(w-w_*)\). Equations (7) and \(b>4.46\) give
\[
 \frac{D^2}{4HQ}=\frac{(D/z)^2}{4b\mathcal Q}
    \le \frac{.281^2t}{4(4.46)(.05)}<.155t .
\]

**Below the contact, \(0<w<w_*\).** If \(Q\ge .7aH\), use \(-D\le BH\), obtaining
\[
 \frac{D^2}{4HQ}\le\frac{1.56^2(.166)t}{4(.7)}<.155t .
\]
Here \(G\ge0\) since the secant slope of \(x^T\) on \([z,1-z]\) is at most its secant slope on \([0,1]\). This follows by averaging the convex derivative on centered intervals of increasing length.

If \(Q<.7aH\), use (8) in the other direction,
\[
 -D/z\le(B/a)\mathcal Q+.281t(w_*-w).
\]
Using \(c=.25,\ b>5.25,\ w_*<.46\) in (7) gives
\[
 \frac{-D}{2\sqrt{tHQ}}
   \le \frac12\left[
          1.56\sqrt{.7(.166)}
          +.281\sqrt{\frac{2(.46)}{.25(5.25)}}\right]
    <\sqrt{.155}.
\]
This covers the entire small-\(w\) interval.

## 5. Proof for \(w\ge1\)

Write \(q_0=F/(aH)\). By Section 1 it decreases above the contact. We have
\[
      q_0<.94\quad (w\ge1),\qquad q_0<.77\quad(w\ge2).           \tag{9}
\]
It suffices to check \(w=1,2\). At these points
\[
 F(w/T)\le1-\exp[-w-w^2/(2(T-w))]<.638,\ .874
\]
respectively. This follows by summing the logarithm series with \(1/n\le1/2\) from degree two. Also \(b\ge\log T-\log w+1-w/[2(T-w)]\). Using (5) gives the upper bounds
\[
 \frac{.4(.638)}{.3296}\frac{\log T+1.917}{\log T+1-.016},
 \qquad
 \frac{.4(.874)}{2(.3296)}
       \frac{\log T+1.917}{\log T-.694+1-.033},
\]
both decreasing in \(\log T\). Substituting \(3.49\) proves (9).

If \(D\le0\) use the concavity of \(R_1\) as in Section 4. For \(D>0,\ w\ge2\) use \(D\le F\), giving
\[
 \frac{D^2}{4HQ}\le\frac{.166(.77)^2t}{4(1-.77)}<.155t .
\]
For \(D>0,\ 1\le w\le2\) use \(B\ge a\), \(G\le F\) and \(J\ge0\) to obtain
\[
 \frac{D}{aH}\le q_0-1+\frac{2\eta}{\ell+\eta}
      \le .94-1+\frac2{3.49-.694+1}.
\]
Here \(J>0\) in the open interval by strict concavity and its endpoint zeros. Hence
\[
 \frac{D^2}{4HQ}
 \le .166t\,\frac{(.94-1+2/(3.49-.694+1))^2}{4(1-.94)}<.155t .
\]
This completes (2), including the contact and zero by continuity.

## 6. Matching the lower curve

For a uniform prior the normalized curve \((C,M_T/2^t)\) is
\((L-H(z),1-F(z))\). Its slope is \(F'/H'\). The one-turn behavior in Section 1 shows that its lower convex envelope follows this curve from \(C=0\) through \(C=L-h_*\), then follows (1) to \(L\). The tangent inequality at the contact follows directly from \(F\le aH\). The prior-independent bound above proves the terminal segment for \(t\ge32\).

For lower capacities the following propagation avoids another free parameter in the scalar test. At a fixed \(0<C<L\) suppose order \(1+t_0>1\) is bounded below by the binary symmetric moment at that capacity. For a fixed admissible channel consider
\[
   U(v)=\mathbb E(R-v)_+-\mathbb E(R_{\rm sym}-v)_+ ,
\]
where \(R_{\rm sym}\) takes the two symmetric values \(1\pm x\) with equal probabilities. Here the expectation of \(R\) is under the product law. Equal means give \(U\ge0\) outside that interval, and \(U\) is convex inside. The entropy identity implies \(\int U(v)\,dv/v=0\). The assumed comparison gives \(\int v^{t_0}U(v)\,dv/v\ge0\). Both follow by Taylor integration as in [the upper-order proof](../uniform-binary/threshold.tex). If \(U\) is not identically zero its negative set is a nonempty interval. For \(t>t_0\) the function of \(v^{t_0}\) equal to \(v^t\) is strictly increasing and strictly convex. Subtract the affine secant in \(v^{t_0}\) through the ends of that interval. The remainder has the sign of \(U\), strictly wherever \(U<0\), and the secant has positive slope. This proves \(\int v^t U(v)\,dv/v>0\). Thus the symmetric lower bound propagates to all larger orders.

In particular, given the terminal test from the erasure cutoff through 32 as a separate input, this proof completes the full lower envelope for all larger orders. The contact capacity depends continuously on \(t\) by uniqueness of the maximum of \(F/H\) and continuity on compact order intervals including the cutoff. The ratio tends uniformly to zero as \(z\downarrow0\) there, and at the cutoff its unique maximum is at \(1/2\) by Section 1 with the endpoint derivative equality. The contact capacity therefore starts at zero. For any capacity below the contact at a prescribed order, an intermediate order has that capacity as its own contact. Apply its terminal test, then the propagation just proved. Monotonicity of the contact location in order is unnecessary.

Even without the lower-order input, this note proves the entire envelope for \(t\ge32\) at capacities from \(L-H(z_*(32))\) onward. It makes no claim that the estimates (2)–(9) extend to the erasure cutoff.
