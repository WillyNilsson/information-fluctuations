# Saturated profiles with all rows high, from 901 rare columns

**Theorem.** Under the support and optimization hypotheses of [dual.md](dual.md), the conclusion holds for every integer \(k=d-1\ge901\), allowing a repeated column and a negative shifted multiplier. Thus in this support case the slope is \(B\) and every optimizer reduces to the uniform permutation law.

Use [ten.md](ten.md) at \(L=\log(k-1)\ge10\). Here we prove the remaining interval \(6.8\le L\le10\). Throughout, \(r=k-1,\ \nu=1/r=e^{-L}<.00112,\ B=(r-1/r)/L,\ 132<B<2203,\ c=B/k=(1-\nu)/L\).

## 1. Ordered comparison

Use the notation of Section 1 of [dual.md](dual.md). In particular \(\lambda=2(H-1)-s\log H>0,\ u=U_s,\ X=H-u,\ A=H+u-s\), and \(z_t=1-U_t\) uses the price of the first row. With the same loss coefficient \(d_s=f^2/[cX(A+j)]\), write
\[
 R_s(t)=2f-s+\alpha(B-t)-d_s(W_t+jz_t).
\]
We prove the stronger pointwise inequality
\[
 R_s(t)\ge P(s)-P(t)+\beta(s)(B-t_+)-\beta(t)(B-s_+)
 \tag{1}
\]
with \(v_+=\max(v,0)\), strict when the first row is off center. The right side averages to zero on independent copies by antisymmetry. As in the previous proofs \(f,\alpha\ge0\) can be selected on each high row separately, and \(j\ge0\) is common to the column.

For \(T=t/B\ge1\) set
\[
 h=1-1/T,\quad D=\phi(T)=\log T-1+1/T=-\log(1-h)-h,
 \quad
 \zeta(h)=\frac{.82D}{L+D},\quad
 \rho(h)=\frac{.525}L\min(.43,(h-.035)_+),\quad A_0=.525(.43).
\]
Set \(P(t)=t\zeta(h),\ \beta(t)=T\rho(h)\) for \(T\ge1\). Below one put \(\beta(t)=0\) and
\[
 P(t)=\begin{cases}
  .24-.99 t&t<0,\\
  \min(.24(1-T),2(1-T)^2)&0\le T<1.
 \end{cases}
\]
We have \(\zeta(h)\ge .41h^2/L\). Indeed \(D\ge h^2/2+h^3/3\), and substitution in \(\zeta\) suffices for \(L\ge6.8\).

The initial shift is \(j_0=14\) for \(\lambda\le3\), zero otherwise. When a negative row occurs, increase the shift just enough to ensure \(d_s\le.99\) on each nonnegative high, by taking
\[
 j=\max\{j_0,f^2/(.99cX)-A\}.
\]
Each column then has precisely one nonnegative high, and all highs are at least \(e\) by [negative-axis.md](../negative-axis.md). Without a negative row use the initial shift, including when a column repeats.

At a negative partner \(t=-v\), a nonnegative first row gains \((\alpha+.99-d_s)v\ge0\) in (1) relative to testing at zero. The positive parts in (1) ensure this also for unbounded \(s\). In particular the bound
\[
 R_s(-v)\ge P(s)+B\beta(s)-.24-.99v
 \tag{2}
\]
holds independently for \(H\ge e\) under this shift rule. These tests at zero need the cost-mate condition on actual low entries only at prices below \(e-2\). If a zero partner is available the prices are at least \(e-2\), as in the negative-axis argument. For \(H\ge e\) with hypothetical partners at zero, impose this same price restriction.

For a negative first row \(s=-w\), use \(f=.28,\ \alpha=.09L/B\). After subtracting \(P(s)\) the intercept is \(.32+.01w\). The estimates in Section 2 of [dual.md](dual.md) give
\[
 d_s(W_t+jz_t)\le .28^2(2/e)/c<.058L,\qquad
 d_s(\lambda^2/2+j\lambda)\le .079L(2+.37w).
\]
The first includes the only negative partner \(t=s\). Through \(B/5\) use \(\alpha(B-t)\ge.072L\). Above \(B/5\) use the second bound divided by \(t-2\), giving a loss below \(.045+.0083w\) since \(L/(B/5-2)\) decreases. Above \(B\) divide by \(T\) and drop the favorable skew term. The test \(.27(1-h)-.09Lh+.41Bh^2/L>0\) holds by its negative discriminant.

Hereafter \(s,t\ge0\). Put \(S=s/B\) and \(I=2f-s-P(s)\). A useful sufficient test is
\[
 I-d_s(W_0+j)>\beta(s)B.
 \tag{3}
\]
Choose \(\alpha=0\). Through \(t=B\) this suffices directly. Above \(B\), divide by \(t\). After applying (3) the remaining terms are at least \(\beta(s)+\zeta+(1-S)\rho\). This is nonnegative for \(S\le1\), and also if \(\beta(s)\ge(S-1)A_0/L\). Otherwise \(0<S-1<.065\) by the definition of \(\beta\), so use \(.41h^2\ge .065(.525)(h-.035)_+\).

## 2. Regular rows

For \(s>0\) use
\[
 b=H/s,\quad z=cb,\quad
 Y=cX A/s^2=z^2/c-z+c u(1-u/s)/s .
\]
When \(s\ge8\), \(H>e^2\) by \(s<2(H-1)/\log H\), hence \(b>1\).
Set
\[
 g=\begin{cases}
  \max(.6,1+.72\log(S)/L)&S\le1,\\
  1+.65\phi(S)/L&S\ge1 .
 \end{cases}
\]
For \(s\ge8,\ H\ge10,\ \lambda>3\), use the regular calculation whenever there is no negative row or \(Y\ge g^2/.99\). The treatment of other rows is below. Here \(j=0,\ f=sg,\ d_s=g^2/Y\), except in the central region of Section 3 where we take \(f=s\).

### Large parameters

For \(S\ge16\), write \(x=\log S,\ F=\phi(S)\). First \(b>L/2\) by \(2b>\log s=L+x-\log L+\log(1-\nu^2)\), so \(2b>L+x-.694\). Hence
\[
 \frac Y{g^2}\ge
 \frac{.9988L}{4}
 \left(1-\frac{.694}{L+x}\right)
 \left(1-\frac{2.694}{L+x}\right)>1/.99 .
\]
This excludes any shift increase even at small prices. When \(\lambda\le3\), use \(j=14\) and (3), since \(I\ge .18s,\ d_s(W_0+j)\le18\), and \(\beta(s)B\le A_0 s/L\).

For \(\lambda>3\), the maximum at fixed \(s\) in Section 4 of [dual.md](dual.md) gives
\[
 \frac{\lambda+1}{sY}\le\frac1{c h_0},\qquad h_0-\log h_0=\log s-1,\qquad h_0>1 .
\]
By substitution \(h_0\ge L+x-1\ge L+F-1/16\). Since \(g\le1+F/L\),
\[
 \frac{g^2}{c h_0}-\frac{g^2}{1+F/L}
 \le1.012\left(\nu(1+F/L)+1/(16L)\right).
\]
On the other hand
\[
 2g-1-\frac{.82F}{L+F}-\frac{g^2}{1+F/L}
   =\frac{.18F/L+.8775(F/L)^2}{1+F/L}\ge.18F/L .
\]
Thus (3) follows from \(.18F-1.012(\nu(L+F)+1/16)>A_0\) at \(F\ge\phi(16)>1.835\).

For regular rows with \(S\le16,\ z\ge8\), use \((\lambda+1)/(sY)\le2/(z-c)\). Above \(S=1\) use \(g\le1.18,\ P(s)/s<.18\). Below one, \(P(s)/s\le.03\), and \(2g-1-.03-2g^2/(8-c)>0\) throughout \([.6,1]\). This proves (3) in both cases.

### Compact range

Write \(a=\lambda/B=S(2z/c-\log(k S z))-2/B,\ \omega=1/B\). Take
\[
 \alpha=\beta(s)+(d_s W_0-I)/B
\]
unless this is negative, when (3) suffices. At \(t=0\) the residual in (1) is \(P(0)>0\). For \(t>0\), after division by \(t\), the loss term enters as \(d_s(W_0-W_t)/t\). This secant decreases in \(t\) by convexity, so the test at \(t=B\) also handles \(0<t<B\). At \(T\ge1\) use
\[
 \frac{W_0-W_t}{t}=1-U_t+U_t^2/t\ \ge\ 1-E+\omega(1-h)E^2,\qquad E=e^{-a(1-h)}.
\]
Indeed \(U_t\le E\) and \(1-u+u^2/t\) decreases on \([0,1]\).

Multiply the resulting lower bound by \(Y/g^2\). The coefficient of \(Y\) is
\[
 S+M,\qquad
 M=\frac{\zeta+(1-S)\rho-S(g-1)^2-P(s)/B}{g^2}.
\]
It is positive by \(2g-1-P(s)/s\ge.17\) and \(\rho\le A_0/L\). Thus replace \(Y\) by \(Y_m=z^2/c-z\). Expanding gives the sufficient test
\[
 G=S(\phi(S)+\Psi(z)+C_1)+(1-S+(1-h)E^2)\omega+Y_m M-E>0 ,
 \tag{4}
\]
where \(\Psi(z)=(z-1)^2/c+\log z-(z-1)\) and \(C_1=\log(1+\nu)-\nu\omega\).

[regular.cpp](regular.cpp) verifies (4) outside
\[
 .9\le S\le1.06,\qquad .98\le z\le1.02.
 \tag{5}
\]
Here are details of the verification.

* The variables are \(S,z,L,h\) on \([2^{-9},16]\times[1/16,8]\times[6.8,10]\times[0,1]\). The lower cutoffs follow from \(s\ge8,\ b>1\). Discard boxes missing the conditions \(s\ge8,\ H=k S z\ge10,\ \lambda\ge3,\ b\ge1\). For boxes meeting both sides of \(a=0\) use the extension \(E=\exp[-a_+(1-h)]\), agreeing on the required range. For \(h\) above the last finite knot \(h_*=.999\) as represented in binary64, set \(h=1,\ E=1\) and replace \(D\) by \(D(h_*)\). This only lowers the expression since \(\rho\) is constant there and \((1-h)\omega E^2\ge0\).
* Try direct interval evaluation, tightening \(\phi,\Psi\) by monotonicity on either side of one when applicable. Otherwise evaluate at the midpoint and add the interval gradient times the displacement box. For the latter use the product and chain rules with convex hulls of the two branches at kinks, valid by line integration. To see the cancellations in the code, put \(v=1/c\) and \(U=1-\mathbf1_{a>0}(1-h)(E-2\omega(1-h)E^2)\). The \(z\) derivative is \((2v-1/z)(z(S+M)-S U)\). The \(S\) derivative uses \((S\phi(S))'=\log S\). The \(L\) derivative uses \(C_1'=\nu(\omega-\omega'-1/(1+\nu))\). In the \(h\) derivative the two terms from the exponential and its correction are \(-a_+(E-2\omega(1-h)E^2)-\omega E^2\). There is no \(h\) variation in the final tail test. If both estimates fail, bisect a coordinate and check both closed subboxes.
* The gap between (5) and the slightly smaller rectangle skipped in code is deliberate. Only strict positivity is used outside (5).

## 3. Central rectangle

In (5), \(f=s,\ j=0\). We have \(Y>.816 L,\ Y<.944 L\), by the formula for \(Y\) and \(s\ge.9B\). Hence neither the initial shift nor any clipping is required, using the following bounds
\[
 .948L\le V=2z/c-\log(k S z)\le1.062L,\qquad
 a=SV-2/B\ge.864L .
\]
For \(S\ge1\) use the stronger \(a\ge.959L\). Minimize \(SV\) first at the left \(S\) endpoint by its derivative \(V-1\), then at \(z=.98\).

As in Section 4 of [ten.md](ten.md) let
\[
 D_t=W_t-W_B+(t-B)\varphi(U_B),\qquad
 \mathcal G=Y R_s(B)/B,\qquad
 E_0=\frac cB u(1-u/s)-U_B+U_B^2/B .
\]
Then \(\mathcal G=S(\phi(S)+\Psi(z)+C_1)+(1-S)\omega+E_0\). For \(p=S-1,\ q=z-z_*\) with \(z_*=r/k\), the following bounds suffice
\[
 \mathcal G-Y P(s)/B\ge
 \begin{cases}
 .20p^2+.6Lq^2&S\le1,\\
 .05p^2+.6Lq^2&S\ge1.
 \end{cases}
 \tag{6}
\]
To verify them, write \(w=-\log U_t,\ \sigma=1/t,\ V_t=(\lambda+2)/t\) for \(t=s,B\). Then \(V_t\) equals \(V,SV\) respectively, and \(w=V_t-2\sigma U_t\ge.864L\). On the upper side \(S\ge1\) this improves to \(.959L\) at \(t=B\), and \(.947L\) at \(t=s\) by using \(U_s\le e^{-.864L}\) once. The function \(\sigma\) and its first two derivatives are bounded by .021. The first derivatives of \(V_t\) in \(S,z\) have absolute values at most \(.963L,2.123L\). The pure second derivatives are bounded by 1.24, and the mixed one by \(2.003 L\). Differentiating \((1-2\sigma U_t)w_i=(V_t)_i-2\sigma_i U_t\) gives bounds \(.97 L,2.13L\) for the first derivatives of \(w\), 1.35 for the pure second derivatives and \(2.04L\) for the mixed derivative. By \((U_t)_{ij}=U_t(w_iw_j-w_{ij})\), the absolute second derivatives in order \(SS,Sz,zz\) are bounded by \((.971,2.368,4.567)L^2U_t\), and those of \(\sigma U_t^2\) by \(.43 L^2 U_t^2\). Thus
\[
 (|(E_0)_{SS}|,|(E_0)_{Sz}|,|(E_0)_{zz}|)\le
 (1.02,2.45,4.7)L^2e^{-.864 L}<(.134,.32,.615).
\]
Above \(S=1\), use \(e^{-.959 L}\) and \((.071,.17,.322)\) instead, since \(U_s\le1.13e^{-.959L}\) and its terms in \(E_0\) have prefactor \(c/B=1/k<1/900\).

Subtract the zero linearization of \(\mathcal G\) at the center as in [dual.md](dual.md). Use \(\Psi''\ge1.846 L,\ |\Psi'(z_*)|<.016\). Below \(S=1\), \(S\phi(S)-Y P(s)/B\ge(.5-2(.944)L/B)p^2>.402p^2\) for \(p\ne0\). Above one, \(Y P(s)/B\le .82(.944)S\phi(S)\), leaving at least \(.106p^2\) since \(S\phi(S)\ge p^2/2.12\). The Taylor remainder from \(E_0\) costs at most half the pure second derivative bounds on \(p^2,q^2\), and the mixed derivative bound on \(|pq|\). These estimates give (6) by completing squares, using \(S\Psi''/2\ge .83L\) below and \(.923L\) above.

Set
\[
 Q=(D_0/B-.24Y/B)_+,\qquad
 \alpha=\beta(s)+(\varphi(U_B)+Q)/Y .
\]
Below \(B\), convexity gives \(D_t\le (1-T)D_0\), while
\[
 D_t/Y\le (1-T)^2 B^2 W''_B/(2Y)\le 2(1-T)^2
\]
by monotonicity of \(W''_t\) there as in Section 5 of [dual.md](dual.md). Indeed the coefficient is at most \(.864^2 e^{.136L}/(2(.816)(1-2/B))\). Thus the correction \(Q\) and \(P(t)\) absorb \(D_t\).

Above \(B\), inequality (1) follows if
\[
 D_t/t+Qh+(S-1)_+Y\rho(h)
 \le Y\zeta(h)+(1-h)(\mathcal G-Y P(s)/B).
 \tag{7}
\]
First \(Q=0\) on \(S\ge1\). Indeed \(D_0/B=U_B(a+(2-U_B)/B)\le (a+2/B)e^{-a}\), which is at most \(.24Y/B\) by \(a\ge.959L\), since \(.962e^{.041L}<.24(.816)L\). On \(S\le1\), compare with the bound at \(S=1\) for the same \(z\). The derivative of \((a+2/B)e^{-a}\) in \(S\) has absolute value at most \(.864L e^{-.864L}(.97L)<.11\), so \(Q\le.11|p|\) using the common lower bound \(.24(.816)L/B\).

For the other term put \(v=a+2/B\). As a function of \(h\), the quantity \(D_t/t\) is the remainder after subtracting the linearization at zero of \(\eta=U_t-U_t^2/t\). Indeed \(\eta'=U_t(v-U_t/B)\) and
\[
 \eta''=\frac{U_t(v-2U_t/B)^2}{1-2U_t/t}
 \le 1.024 a^2e^{-a(1-h)}.
\]
Thus
\[
 D_t/t\le1.024 e^{-a}(e^{ah}-1-ah).
\]
For \(h\le.45,\ a\ge5.875\), the right side divided by \(h^2\) decreases with \(a\) and increases with \(h\), by the integral remainder formula since \(a(1-h)>2\). The ratio is at most .08 through .2, and .15 through .45. We have \(Y\zeta\ge.334h^2\). On \(S\le1\) the remaining debit \(.11|p|h\) is absorbed by \(.184h^2+.11p^2\), with strict margin off center by (6). On \(S\ge1\) the remaining debit is at most \(.06(.944)(.525)(h-.035)_+\), bounded by \(.214h^2\) throughout and \(.124h^2\) for \(h\ge.2\).

For \(h\ge.45\), each of the two mutually exclusive extra terms on the left in (7) is below .013. On each interval \([i,j]\) with consecutive knots
\[
 .45,\ .55,\ .65,\ .74,\ .8,\ .86,\ .9,\ .93,\ .95,\ .98,\ 1
\]
use
\[
 .816(.82)\frac{-\log(1-i)-i}{1+(-\log(1-i)-i)/6.8}>
 1.024e^{-5.875(1-j)}+.013 .
\]
The smallest margin exceeds .011. This proves (7) with strictness away from the center.

## 4. Remaining rows

These are the small rows and any rows requiring a shift. In particular we need to address \(s<8\), \(H<10\), \(\lambda\le3\), and the signed case when the regular \(g\) would require an increased shift. The program [skew-small.cpp](skew-small.cpp) treats these cases, allowing overlapping domains. If \(s>90\), then \(H\ge10\) by the high equation.

### Shifts for \(s\ge90\)

Only \(S\le16\) remains, so \(s\le36000\). Take \(f=s g\), with the prescribed shift. For \(\lambda\le3\) and the initial shift, the loss is at most \(18g^2/[cb(b-1)]\). For the increased shift, put \(Y'=g^2/.99\). Then \(c b(b-1)\le Y'\) and
\[
 \frac{\lambda+j+1}{s}\le b+1-\log(sb)+Y'/[c(b-1/s)]-1/s .
\]
This decreases in \(b\) on the required range, as in Section 2 of [ten.md](ten.md). In both calculations the program verifies (3), by subtracting \(A_0/L\) from \(2g-1-P(s)/s\), comparing with \(18g^2/[s c b(b-1)]\) and with .99 times the displayed bound whenever \(cb(b-1)\le Y'\). It uses the lower \(s\) to iterate \(b\mapsto \log(sb)/2+1/s\) from one, obtaining a lower bound for \(b\).
### Small exceptions through \(s=90\)

Here \(S<1\). Use \(w=s+.24,\ f=yw,\ y>.5\), with \(y\) selected on the first row. Then \(I\ge (2y-1)w=V w\). Put \(x=H-1\). For \(x\ge500\), the price exceeds 3 and \(Y\ge c H(H-s)/s^2>2.5\) for \(s>0\). Thus \(s\ge8\) is regular. Below 8 take \(f=w\) and \(j=0\), since \(d_s\le.99\) and \(d_s W_0/w\le 2w/(cx)<1\) by \(\lambda+1\le 2A\).

The remaining test closely follows Section 1 of [ten.md](ten.md), using its \(Z,W,C,N\) bounds
\[
 d_s(W_t+jz_t)\le D_0=\frac{y^2w^2 C}c,\qquad
 d_s(W_t+jz_t)\le\frac{Q}{t-2}=\frac{y^2 w^2 N}{c(t-2)}\quad(t>2).
\]
Here \(Z,W\) are the cost-mate deficit and loss bounds, and
\[
 C=\frac{W+j Z}{X(A+j)},\qquad N=\frac{\lambda(\lambda/2+j)}{X(A+j)} .
\]
When \(D_0<Vw\), use \(\alpha=0\). This handles the actual partners, with no need for the bound \(W_0\) at an inadmissible zero. Otherwise set \(\tau=2+\max(1,\lambda)\) when \(j>0\). As in [ten.md](ten.md), this dominates \(2+Q/D_0\) for the original bounds, so on \([\tau,B]\) the loss lies below the chord from \(D_0\) to \(Q/(B-2)\). For \(j=0\) here we have \(\lambda>3\), and can take \(\tau=0\) by convexity of \(W_t\) itself. Require \(\tau<B\) and put
\[
 \alpha=\frac{D_0-Vw}{B-\tau},\qquad i=V-\frac{Q}{w(B-2)}>0.
\]
Use \(D_0\) through \(\tau\) and the chord to \(B\), with \(P(t)>0\) below \(B\). For \(T\ge1\) divide by \(wT\). The sufficient test is
\[
 i(1-h)-\frac{\alpha B}{w}h+
 \frac{B}{Lw}\left[
 \frac{.82D}{1+D/L}+(1-S)(.525)\min(.43,(h-.035)_+)\right]>0.
 \tag{8}
\]

Here are details of the small-row checker.

* For \(0<x\le1/128\) use the tiny-\(x\) argument of [ten.md](ten.md), now \(w\le2.25,\ j=14,\ Z/X<.754,\ W=Z(Z+\lambda)\), giving \(C<.76,\ N<.01\). The check takes \(y=.60\) there.
* For \(H<e\) the program covers \(1/128\le x\le1.72,\ 0\le\lambda/x^2\le1/3\), pruning by the equal-cost test as before. There is no negative partner so \(j=j_0\). For \(H\ge e\) it covers \(1.71\le x\le500,\ 0\le\lambda/(2x)\le1\). The upper bound on \(u\) tests the low-root residual at the lowest price and at least the highest multiplier, or simply uses one. The lower bound uses \(u\ge e^{-(\lambda+2)/s}\) when \(s>0\). As before \(A\ge X^2/[3(H+u)]\).
* Discard boxes known to have \(s>90\) or to admit the regular calculation. For each candidate \(y\) bound the possible shifts between \(j_0\) and an upper bound on the clipped shift. Using upper numerators and lower \(X,A\), test \(C,N\) at both shift endpoints since the ratios are fractional linear. These estimates work also in the unsigned case when there is no clipping. If a box crosses the price threshold, test both shift prescriptions. Acceptance requires a single \(y\) for the box.
* In (8) use upper bounds for \(D_0/w,Q/w,\tau,w,S\). Use lower endpoints for \(B,L,B/L\), all increasing in \(L\). The bracket is nonnegative, so one may divide the resulting lower bound by the lower bound on \(B/(Lw)\) used there. This is the normalization in the program. The term \(D/(1+D/L)\) is convex in \(h\) since the sign of its second derivative is that of \(1-2h^2/(L+D)\). On each of the three affine pieces the program tests positivity of a supporting line at both endpoints. A native bisection proposes the tangency point and the directed operations verify both endpoints. In some cases the rougher affine test dropping the positive convex term suffices.

This finishes the proof of (1). The averaging and equality argument of [dual.md](dual.md), Section 6, proves the theorem.

## Replay

The proof and checks are outside Lean. Both sources include [interval.hpp](../uniform-small/interval.hpp), with outward binary64 arithmetic and directed MPFR logarithms and exponentials. Use IEEE binary64, gradual underflow, round to nearest, no fast math and no floating contraction. The same programs accept a full MPFR arithmetic build using the preprocessor definition FULL_MPFR. From this directory use an MPFR and GMP installation and run

~~~sh
c++ -O3 -ffp-contract=off -std=c++17 regular.cpp -lmpfr -lgmp -o /tmp/high-regular
c++ -O3 -ffp-contract=off -std=c++17 skew-small.cpp -lmpfr -lgmp -o /tmp/high-small
/tmp/high-regular
/tmp/high-small
~~~

Here the fast version gave 95,680 boxes in the regular calculation, 55 for the large shift checks and 11,370 in the small-row calculation.
