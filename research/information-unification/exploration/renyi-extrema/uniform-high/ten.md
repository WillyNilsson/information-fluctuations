# Saturated profiles with all rows high for log parameter at least ten

**Theorem.** Under the support and optimization hypotheses of [dual.md](dual.md), the conclusion holds for \(L=\log(k-1)\ge10\). This includes a possible repeat and a possible negative shifted multiplier. The proof uses no bound for the relaxation gap.

Use [fifteen.md](fifteen.md) for \(L\ge15\). This note proves the intervening range
\[
 10\le L\le15,\qquad \nu=e^{-L}<.000046,\qquad
 B=(1/\nu-\nu)/L>2202,\qquad c=(1-\nu)/L .
\]
Keep the notation and ordered-pair reduction from Section 1 of [dual.md](dual.md). We give a modified potential and verify the same comparison
\[
 R_s(t)=2f-s+\alpha(B-t)-\frac{f^2(W_t+jz_t)}{cX(A+j)}
 \ \ge\ P(s)-P(t).
 \tag{1}
\]
As before, \(s,t\) are shifted cost multipliers, \(H>1,\ \lambda=2(H-1)-s\log H>0,\ u=U_s,\ X=H-u,\ A=H+u-s\), and \(z_t=1-U_t\) uses the price of the first row. The shift \(j\ge0\) is common to the column. We set
\[
 P(t)=\begin{cases}
 .14-.99t&t<0,\\
 \min(.14(1-T),5(1-T)^2)&0\le T=t/B\le1,\\
 .9t\phi(T)/(L+\phi(T))&T>1
 \end{cases}
\]
where \(\phi(T)=\log T-1+1/T\). Above one write \(h=1-1/T,\ D=\phi(T),\ \zeta=P(t)/t\). We will use
\[
 \zeta=\frac{.9D}{L+D}\ge\frac{.45h^2}L(1+2h/3+h^2/3).
 \tag{2}
\]
Indeed \(D=\sum_{n\ge2}h^n/n\). Multiply \(h^2(1+2h/3+h^2/3)/2\) by \(1+D/10\). Its coefficients through degree five are bounded by those of \(D\), and thereafter the coefficients are at most \(.1/(n-4)<1/n\).

Start with \(j=30\) for \(\lambda\le3\), zero otherwise. When a negative row occurs, increase the shift only as needed to make \(d_s=f^2/[cX(A+j)]\le.99\) on each nonnegative high. Each column has a unique nonnegative high in this case, and all highs are at least \(e\), as in [negative-axis.md](../negative-axis.md). Thus the shift rule is consistent. At a negative partner \(t=-v\), a nonnegative first row gains \((\alpha+.99-d_s)v\ge0\) in (1) compared with testing at zero. We need the comparison at zero for this argument only if a negative row occurs.

## 1. Negative and small first rows

For a negative first row \(s=-w\), choose \(f=.3,\ \alpha=.09L/B\). After subtracting \(P(s)\) the intercept is \(.46+.01w\). The estimates for this case in Section 2 of [dual.md](dual.md) give
\[
 d_s(W_t+jz_t)\le .09(2/e)/c<.067L,\qquad
 d_s(\lambda^2/2+j\lambda)\le .091L(2+.37w).
\]
The first bound includes the unique negative partner \(t=s\). Through \(t=B/5\) use \(\alpha(B-t)\ge.072L\). Above \(B/5\) use the second bound divided by \(t-2\), giving a loss below \(.005+.001w\) since \(L/(B/5-2)\) decreases. Above \(B\), divide by \(T\) and use (2). The remaining test
\[
 .45(1-h)-.09Lh+.45Bh^2/L>0
\]
holds by its negative discriminant.

Now take \(0\le s<B/L^2,\ w=s+.14,\ f=2w/3\), so \(2f-s-P(s)\ge w/3\). Suppose the loss at nonnegative partners is at most \(D_0=f^2 C/c\) throughout and at most \(Q/(t-2)\) for \(t>2\), where \(Q=f^2 N/c\). If \(D_0<w/3\), take \(\alpha=0\). Otherwise choose \(\tau\ge2+Q/D_0\) and require
\[
 \tau<B,\qquad
 \frac{16L^3 w^3 C^2}{81(1-\nu)^2 B}<
 \frac95\left(\frac13-\frac{4LwN}{9(1-\nu)(B-2)}\right)(1-\tau/B)^2 .
 \tag{3}
\]
Then \(\alpha=(D_0-w/3)/(B-\tau)\) suffices. Through \(\tau\) use \(D_0\) and \(P(t)>0\). From \(\tau\) to \(B\) use convexity of \(1/(t-2)\) and check the endpoints. Above \(B\) put \(I=w/3-Q/(B-2)>0\) and divide by \(T\). By (2) we need only \(I-(I+\alpha B)h+.45 B h^2/L>0\). Indeed \(I+\alpha B\le D_0/(1-\tau/B)\), and (3) gives a negative discriminant.

Here are the bounds for (3), checked in [ten-small.cpp](ten-small.cpp). For all nonnegative partners let \(Z\) bound \(z_t\), and let \(W\) bound \(W_t\). Use
\[
 C=\frac{W+jZ}{X(A+j)},\qquad N=\frac{\lambda(\lambda/2+j)}{X(A+j)}
\]
by the two elementary large-partner bounds from [dual.md](dual.md). For fixed \(\tau\), (3) is convex in \((C,N)\) after moving everything to the left. Also \(N\le(\tau-2)C\) is linear. Therefore we test at the initial shift and its infinite limit separately, using the same \(\tau\). If an upper bound is used for \(N\) when testing (3), the condition on \(\tau\) need hold only for the original \(N\).

* For \(H\ge11\) take \(Z=1,\ W=\lambda+1,\ \tau=2+\lambda\). Test both \(j=0\) and its infinite limit. At zero use \(C\le(2v+1/x)/(H-s),\ N\le2\), where \(x=H-1,\ v=\lambda/(2x)\). Indeed \(\lambda+1\le 2A,\ \lambda\le2X\). At infinity use \(C\le1/x,\ N\le2v\). In either case \(C\le2/x\). Thus \(x\ge40000\) gives \(D_0<w/3\) since \(w<970,\ 1/c<15.001\). On the remaining rectangle \(x\in[10,40000],\ v\in[0,1]\), use \(s=2x(1-v)/\log(1+x)\), intersect its upper bound with \(B/L^2\), and also allow the same direct test \(8w/(9cx)<1/3\). The coefficients \(L^3/[(1-\nu)^2 B]\) and \(L/[(1-\nu)(B-2)]\) decrease with \(L\), and \(B/L^2\) increases. Thus the program uses only the corresponding endpoints on each band.
* For \(1+1/128\le H\le11\), use \(v=\lambda/(2x)\) at \(H\ge e\) and \(v=\lambda/x^2\le1/3\) below \(e\). The latter bound and the equal-cost switch tests follow from [reduction.tex](../extreme/reduction.tex) and [the support audit](../support-audit.md). On actual lows we have \(z_t\le Z\) whenever \(0<Z<1\) and
\[
 \varphi(1-Z)>\varphi(1+Z+\lambda),\qquad \varphi(y)=y\log y-y+1 .
\]
Indeed the price required by the switch increases with the deficit, since the low cost mate of a high \(H'\) lies below \(1/H'\). On hypothetical lows at a high occurrence, \(z_t^2\le\lambda\) when \(t\ge2\), and \(\lambda>1\) otherwise. The program thus also checks \(Z^2\ge\lambda\), or simply uses \(Z=1\). Take
\[
 W=Z(Z+\lambda)-\frac{2Z\varphi(1-Z)}{-\log(1-Z)},\qquad
 \tau=2+\max(1,\lambda)
\]
with \(W=1+\lambda\) at \(Z=1\). To see the bound on \(W_t\), use \(W_t=z_t(z_t+\lambda)-t\varphi(1-z_t)\) at the multiplier giving \(z_t=Z\), where \(t\ge2Z/[-\log(1-Z)]\). Both \(W_t\) and \(z_t\) decrease with \(t\). At this multiplier the true \(W_t\ge\lambda Z/2\) by concavity of \(z_t\) as a function of price and \(W(0+,t)\ge0\). Thus \(N/C\le\lambda/Z\le\max(1,\lambda)\).
* For the last calculation the program uses the monotonicity of \(s\) in \(H,-\lambda\), the monotonicity of \(u\) in \(s,-\lambda\), and also \(A\ge X^2/[3(H+u)]\). This last inequality follows by expanding \(\operatorname{atanh}(v)\ge v/(1-v^2/3)\) at \(v=X/(H+u)\) for \(s>0\), and directly at zero. If \(H<e\), prune any box where even the highest \(x\) and lowest \(\lambda\) have \(1-x+\lambda>0\) and \(\varphi(1-x+\lambda)<\varphi(1+x)\), by monotonicity of the cost-mate price in \(x\). If the upper \(H\) crosses \(e\) in this test, then the lower \(\lambda\) already exceeds \(e-2\).
* For \(0<x\le1/128\), put \(v=\lambda/x^2\le1/3\) and \(y=1-u\). Then \(s-2\le(1-v)x\) by \(2x/\log(1+x)\le2+x\). We have \(y\ge.98vx\). Otherwise \(s/(2u)\le1.02\), and the low equation gives
\[
 v\le(1-v)y/x+1.02(y/x)^2< v,
\]
a contradiction. With \(Z=\sqrt{3\lambda}\le x\) from the switch bound, \(Z/X\le\sqrt{3v}/(1+.98v)<.754\). Thus \(w\le2.15,\ C<.76,\ N<1\) by \(j\ge30,\ W=Z(Z+\lambda)\), and \(\tau=3\) works in (3).

## 2. Large rows and nonzero shifts

Let \(s\ge B/L^2>22,\ S=s/B,\ b=H/s,\ z=cb\). Then \(b>1\) by \(2H>s\log H\) and \(2(H-1)/\log H\ge s\). In fact \(H>e\) and \(2b>\log s\ge L-3\log L-.001>.308L\), so \(z>.15\). For \(S\ge1\) we have \(b>.384L\) initially and \(c b(b-1)>1/.99\).

Take \(f=s\) and define
\[
 a=(\lambda+j)/B,\qquad
 Y=cX(A+j)/s^2=c b(b-1)+c u(1-u/s)/s+c(b-u/s)j/s,
 \qquad \delta=a+1/B-Y(S-P(s)/B).
\]
In (1) we may replace \(W_t+jz_t\) by its upper bound \(W(\lambda+j,t)\) since \(z_t\) is the derivative of the convex function \(W_t\) in price. Use \(\alpha=\delta_+/Y\) except in the central region of Section 4. As in (3)–(4) of [dual.md](dual.md), the result is strict if \(\delta\le0\), or if
\[
 \delta < 1-\exp(-a(1-h))+Y\zeta
 \quad(0\le h<1).
 \tag{4}
\]
Indeed at zero the choice of \(\alpha\) and \(P(0)>0\) suffice. At \(t>0,\delta>0\), multiply the residual by \(Y/t\) and bound the low root at price \(\lambda+j\) by \(\exp(-a/T)\). The test at \(h=0\) also handles \(0<T<1\).

If \(S\ge1\) no increase in shift is needed. When \(j=30\) here the intercept \(s-P(s)\ge.1s\) exceeds the loss, at most \(34/Y\), so use \(\alpha=0\). For all remaining cases with \(j>0\) we have \(S\le1\). Given bounds \(a/S\le w\) and \(Y\ge Y_0\), (2) and \(e^{-v}\le1-v+v^2/2\) for \(v\ge0\) reduce (4) to
\[
 (1-.14/s)Y_0-1/s -wh-\tfrac12 S w^2(1-h)^2+
 \frac{.45Y_0}{SL}h^2(1+2h/3+h^2/3)>0 .
 \tag{5}
\]
We use the following bounds in [ten-guard.cpp](ten-guard.cpp).

* For the initial shift \(j=30\), take \(w=33/s,\ Y_0=c b(b-1)+30 c(b-1/s)/s\).
* For a shift increased to give \(Y=Y_0=1/.99\), we have \(c b(b-1)\le Y_0\). Eliminating \(j\) gives
\[
 a/S\le w=b+1-\log(sb)+Y_0/[c(b-1/s)]-2/s.
\]
At fixed \(s\) this upper bound decreases in \(b\) throughout the required range, since \(Y_0/c\ge b(b-1)\).

In both cases substitute a lower bound for \(b\) by iterating \(v\mapsto\log(sv)/2+1/s\) from one, using the lower \(s\) since \(s>22\). The interval variables are \(L\) and \(M=SL^2\in[1,225]\), with \(s=M B/L^2\) increasing in both. The program first allows a rougher sufficient condition dropping the positive polynomial and using \(h,(1-h)^2\le1\). Otherwise it verifies convexity of the polynomial lower bound and tests the two ends of a tangent proposed near its minimum. The signs in (5) are all checked with directed rounding.

## 3. Large rows with zero shift, away from the center

Now \(j=0,\delta>0\). Use (5) of [dual.md](dual.md),
\[
 K=1-\delta=S[\phi(S)+\Psi(z)+C]+1/B+
       c u(1-u/s)/B-Y P(s)/B ,
\]
where \(\Psi(z)=(z-1)^2/c+\log z-(z-1),\ C=\log k-1/c\). We have \(C+1/B=\log(1+\nu)-L\nu^2/(1-\nu^2)>0,\ Y\le1.0001 Lz^2\), and \(\Psi(z)\ge.66 L(z-1)^2\) by integrating \(\Psi'(z)=(z-1)(2/c-1/z)\). For \(z\ge1\) use \(.95L\) in place of \(.66L\).

For \(S\le1\) put \(m=1-\log S\). Then
\[
 \delta\le
 \begin{cases}
 1.03 S m&S\le.5,\\
 1.002 S m&.5\le S\le1 .
 \end{cases}
 \tag{6}
\]
Indeed \(Y P(s)/B\le 2.001L(.14)(1+(z-1)^2)/B\), with the square term absorbed by \(S\Psi(z)\). Use \(Sm\ge(1+2\log L)/L^2\), or \(Sm>.84\) on the upper interval. The ratio \(L^3/[B(1+2\log L)]\) decreases.

For \(S\ge1\) put \(F=\phi(S)\). If \(z\le1\),
\[
 K\ge S(.099 F+\Psi(z))-(S-1)/B.
\]
If \(z\ge1\), completing a square gives
\[
 K\ge S\left(.049 F+.049 L(z-1)^2+
 .901\frac{(L(z-1)-F)^2}{L+F}\right)-(S-1)/B .
\]
These estimates imply \(S<14\) by testing \(.049S F-(S-1)/B\) at 14 and using monotonicity thereafter. Also, for \(S\ge.9\) outside the region
\[
 .9\le S\le1.2,\qquad .98\le z\le1.02
 \tag{7}
\]
we have \(\delta\le .9994\). For \(S\ge1.2\) use the same increasing bound at 1.2. On \([1,1.2]\), \(F<.016\), so at \(z>1.02\) use the last square and at \(z<.98\) use \(\Psi\). For \(S\in[.9,1]\) use \(S\Psi\) and subtract \(Y P(s)/B\) with \(P(s)\le.014\).

We next prove with \(p=\delta/Y\)
\[
 \begin{array}{lll}
 S\le1: &\delta/a\le1.3 m/L,&pL\le1.3S m/(1-1.3m/L),\\
 .9\le S<14: &\delta/a\le1.28/L,&pL\le2.1 .
 \end{array}
 \tag{8}
\]
For \(S\le1\) and target \(\beta\) for the first ratio, set \(q=(1-\beta)/[c(1-P(s)/s)]\). Using \(Y\ge c b(b-1)\) the sufficient test
\[
 c b(b-1)(1-P(s)/s)\ge (1-\beta)(2b-\log(sb))+(2\beta-1)/s
\]
is hardest at \(b=q\) since the derivative of the difference has the sign of \(b-q\) for \(b>1\). There it reads
\[
 (1-\beta)(\log(sq)-q-1)\ge(2\beta-1)/s.
\]
Take first \(\beta=1.3m/L\). Since \(m/L\le(1+2\log L)/L\le.561\), we have
\[
 L-1.3m\le q\le L-1.286m,\qquad
 \log(sq)\ge L+1-m-2.34m/L-.00001.
\]
For the upper bound on \(q\) use \(1.01L(\nu+.14/s)<.014m\) by the same \(Sm\) estimate used in (6). The log bound follows from \(-\log(1-1.3v)\le2.34v\) through \(v=.561\), by convexity. Hence \(\log(sq)-q-1>.051m\), sufficient since \(1-\beta>.27\) and a positive right side requires \(m> L/2.6\). On \(S\ge.9\) take instead \(\beta=1.28/L\). Then \(L-1.28\le q\le L-1.278\) and \(\log(sq)>L-.244\). Both bounds on \(p\) follow for \(S\le1\) from \(p\le S\beta/(1-\beta)\).

For \(S\ge1\) put \(x=\log S\). The maximum at fixed \(s\) in Section 4 of [dual.md](dual.md) gives
\[
 \frac{a+1/B}{S Y}\le\frac1{c h_0},\quad
 h_0-\log h_0=\log s-1,\qquad h_0>1 .
\]
Here \(h_0\ge L+x-1.13\), and for \(x\ge1.1\) we can take \(h_0\ge L+x-1\), by substitution. For the latter bound use \(\log(1+.1/L)+\log(1-\nu^2)>0\). Thus \(ch_0\ge 1+(x-d)/L\), where \(d=1.131\) below 1.1 and \(1.001\) above. As \(1-P(s)/s\ge L/(L+x)\), this gives \(\delta/(a+1/B)\le 1.131/L\). Now \(a+1/B>Y(S-P(s)/B)>.1\) suffices for (8). Further,
\[
 \frac{pL}{S}\le d-x+\frac{(x-d)^2}{L+x-d}+.9\phi(S).
\]
On \(0\le x\le1.1\) the fraction is below .145 so \(pL\le .9+.376e^{1.1}<2.1\). Above 1.1 it is below .231 by testing at \(\log14\), hence \(pL\le .9+S(.332-.1x)\le .9+.1e^{2.32}<2.1\).

Divide (4) by \(\delta\). For any fixed \(b_0>0\), \((1-e^{-b_0\delta})/\delta\) decreases with \(\delta\). On \(S\le.9\), substitute (6) and (8) and multiply by the upper bound in (6). It suffices that
\[
 1-e^{-10S(1-h)/1.3}
 +.9\left(1/1.3-\min(.561,m/10)\right)\frac D{1+D/10}
 >\text{the upper bound in (6)} .
\]
For larger \(S\) outside (7) the test becomes
\[
 \frac{1-e^{-10v(1-h)/1.28}}v+\frac{.9}{2.1}\frac D{1+D/10}>1,
 \qquad v=.9994.
\]
The remaining routines of [ten-guard.cpp](ten-guard.cpp) verify these inequalities on closed rectangles, using the lower \(h\) in \(D\), the upper \(h\) in the exponential, the lower \(S\) in the left side and the upper \(S\) in \(Sm\).

## 4. Central region

On (7), with \(j=0\), use \(D_t\) and \(\mathcal G,E\) from Section 5 of [dual.md](dual.md). In particular
\[
 D_t=W_t-W_B+(t-B)\varphi(U_B),\quad
 \mathcal G=\frac{Y}{B}R_s(B)
  =S[\phi(S)+\Psi(z)+C]+1/B+E,\quad
 E=\frac cB u(1-u/s)-U_B+U_B^2/B .
\]
Here and below \(R_s(B)\) is independent of the chosen \(\alpha\). On the entire rectangle
\[
 .86L\le Y\le .976L,\quad
 .939L\le V=2z/c-\log(k S z)\le1.054L,\quad
 a=SV-2/B\ge.864L .
\]
For the last estimate minimize \(SV\) first at \(S=.9\) by its derivative \(V-1\), then at \(z=.98\).

We claim, for \(p=S-1,\ q=z-z_*\) with \(z_*=r/k\),
\[
 \mathcal G-Y P(s)/B\ge .034 p^2+.8 Lq^2 .
 \tag{9}
\]
To detail the Hessian estimate on \(E\), for \(U_t,\ t=s,B\) put \(w=-\log U_t,\ \beta=1/t,\ V_t=(\lambda+2)/t\), equal to \(V,SV\) respectively. The bounds on \(V_t\) give \(w=V_t-2\beta U_t\ge.864L\). Both \(\beta\) and its first two derivatives are bounded by .0013. The first derivatives of \(V_t\) in \(S,z\) have absolute values at most \(1.054L,2.401L\), and all second derivatives have absolute values at most \(2.001L\). Thus
\[
 (1-2\beta U_t)w_i=(V_t)_i-2\beta_i U_t
\]
gives bounds \(1.056L,2.403L\) on the first derivatives of \(w\) and \(2.1L\) on all second derivatives by differentiating again. The product rule using \((U_t)_{ij}=U_t(w_iw_j-w_{ij})\) now gives bounds
\[
 (|E_{SS}|,|E_{Sz}|,|E_{zz}|)\le
 (1.34,2.78,6.04)L^2e^{-.864L}<(.024,.050,.108).
\]
Subtract the zero linearization of \(\mathcal G\) at the center as in [dual.md](dual.md). We have \(\Psi''\ge1.89 L,\ |\Psi'(z_*)|<.001\). Above \(S=1\), \(Y P(s)/B\le.8784 S\phi(S)\). Below one it is at most \(5L p^2/B\). Thus \(S\phi(S)-Y P(s)/B\ge.05p^2\) by \(S\phi(S)\ge p^2/2.4\). Combining these bounds gives the lower estimate
\[
 .05 p^2+.85 Lq^2-.012p^2-.051|pq|-.054q^2 ,
\]
which implies (9).

Take
\[
 Q=(D_0/B-.14Y/B)_+,\qquad
 \alpha=(\varphi(U_B)+Q)/Y .
\]
Below \(B\), convexity in \(t\) gives \(D_t\le (1-T)D_0\). Also
\[
 D_t/Y\le (1-T)^2 B^2 W''_B/(2Y)< 5(1-T)^2\qquad (t<B)
\]
by monotonicity of \(W''_t\) as in [dual.md](dual.md), now using \(-\log U_B\ge.864L\) and \(e^{.136L}\le e^{2.04}\). Thus the correction \(Q\) and \(P(t)\) absorb \(D_t\) here.

Above \(B\) we still have \(D_t/t\le\min(.542D,1)\). For \(D\le2\), \(Y\zeta\ge.645 D\), and at higher \(D\) use monotonicity. Hence \(Y\zeta-D_t/t\ge .05 h^2\). The correction satisfies
\[
 Q\le .02|p|+.04|q|.
\]
Indeed \(D_0/B=U_B(a+(2-U_B)/B)\le (a+2/B)e^{-a}\). At the center this last expression is at most \(1.01L\nu\) by \(a_*=(2r-2)/B-L\). Everywhere \(.14Y/B>1.2L\nu\), and the derivatives of the last upper bound on \(D_0/B\) are bounded by \(.864 L e^{-.864 L}\) times \(1.054L,2.401L\), respectively. This proves the claimed bound by integration along a segment. Thus \(Qh-.05 h^2\le Q^2/.2\le.004p^2+.016q^2\), strictly absorbed by (9) away from the center. In this last argument multiplying the comparison by \(Y/t\) divides (9) by \(T\). To account for that factor use the stronger estimate below.

For \(1\le T\le2\), half of (9) still absorbs the displayed debit. For \(T\ge2\), \(h\ge.5\) and \(Q\le .005\), so the debit itself is nonpositive. This proves (1), with strictness whenever the first row is off center.

The averaging and equality argument of Section 6 in [dual.md](dual.md) completes the proof.

## Replay

Both programs reuse the directed interval primitives of [support-check.cpp](../support-check.cpp). The inverse-root and tangency proposals use native arithmetic only for locating candidates, then interval tests verify each inequality. The proof and checks are outside Lean. From this directory use an MPFR and GMP installation and run

~~~sh
c++ -O2 -std=c++17 ten-small.cpp -lmpfr -lgmp -o /tmp/ten-small
c++ -O2 -std=c++17 ten-guard.cpp -lmpfr -lgmp -o /tmp/ten-guard
/tmp/ten-small
/tmp/ten-guard
~~~

The run here gave 7,065 boxes for small rows including 3,910 through \(H=11\), 55 for nonzero shifts on large rows, and \(1,206+23\) for the two final guards.
