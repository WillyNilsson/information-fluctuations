# A uniform comparison for saturated profiles without an all-low row

**Theorem.** Let \(k=d-1,\ r=k-1,\ L=\log r\ge20\). Suppose a reduced global optimizer of the limiting problem has \(k\) rare columns and every supported row has an entry above one. Its slope is
\[
 B=\frac{r-1/r}{L}.
\]
It is the uniform permutation law with high \(r\), lows \(1/r\), and common scale \(1/[(r-1)L]\).

This is conditional on the support pattern. It allows a repeated high column and a negative cost multiplier of arbitrary magnitude. No estimate for the relaxation gap is used. Below, [guard.py](guard.py) supplies rational checks including a two-variable estimate.

## 1. The count and a separable comparison

Use the compatible support and multiplier equations of [exact-large.tex](../all-d/exact-large.tex), Sections 2–3, as in [reduction.tex](../extreme/reduction.tex). In particular \(\bar s=\mathbb E s\ge B\), where \(s\) is the cost multiplier plus two, and there is exactly one high entry \(H>1\) on each row. Each column has a high and at most one column can repeat. The price \(\lambda>0\) is common to the highs in a column and
\[
 \lambda=2(H-1)-s\log H.
\]
Write \(U_t=U(\lambda,t)\) for the low root at multiplier \(t>0\), zero for \(t\le0\), \(z_t=1-U_t\) and \(W_t=\lambda+(2-t)z_t-z_t^2\). Put
\[
 u=U_s,\quad X=H-u,\quad A=H+u-s,\quad \Delta=XA,\quad
 c=B/k=(1-1/r)/L.
\]
Here \(A>0\) by the strict comparison of the arithmetic and logarithmic means when \(s>0\), and directly otherwise.

For each column fix \(j\ge0\), shared if the column repeats. The balance and gap identities give
\[
 \mathbb E_{\rm rows}\!\left[\frac{cX(A+j)}{\mathbb E_t(W_t+jz_t)}\right]=ck=B
\]
where the denominator uses the price of the first row and an independent partner. Indeed its denominator equals the sum of \(p_iX_i(A_i+j)\) over the high rows in that column. For coefficients \(f,\alpha\ge0\) depending on the first row define
\[
 d_s=\frac{f^2}{cX(A+j)},\qquad
 R_s(t)=2f-s+\alpha(B-t)-d_s(W_t+jz_t).
\]
Using \(a\ge 2f-f^2/a\) for the random variable inside the preceding expectation shows
\[
 B\ge \bar s+(\mathbb E\alpha)(\bar s-B)+\mathbb E_{s,t}R_s(t).
\]

We give a function \(P\) such that **on every ordered pair**
\[
 R_s(t)\ge P(s)-P(t).
 \tag{1}
\]
The right side averages to zero. This comparison spends a portion of the strictly positive estimate for a large partner on the first row, even when the first row has a small multiplier. It uses a correction coefficient depending on the actual high.

Set \(\phi(T)=\log T-1+1/T\) for \(T>0\). It differs from the original cost \(\varphi(T)=T\phi(T)\). Define
\[
 P(t)=\begin{cases}
 .9-.8t &t<0,\\
 .9(1-t/B)^2 &0\le t\le B,\\
 .8t\,\phi(t/B)/(L+\phi(t/B)) &t>B .
 \end{cases}
\]
For \(t\ge B\) put \(T=t/B,\ h=1-1/T,\ D=\phi(T)=-\log(1-h)-h\) and \(\zeta(T)=P(t)/t\). Then
\[
 \zeta(T)\ge .8h^2/(2L+1)
 \tag{2}
\]
since \(D\ge h^2/2\).

Use \(j=5\) for \(\lambda\le13\), zero above 13, with just the following modification. If any \(s<0\) occurs, raise \(j\) in each column as needed to make \(d_s\le.8\) on its nonnegative high, using the \(f\) given below. This includes the positive high paired with the negative one. There is only one nonnegative high in each column in this case, by the price argument and row count. The change is never required for \(s\ge B/L^2\), as proved below. Whenever all \(H\ge e\) on the rows being tested we can use \(W_0+j=\lambda+1+j\) as a simple upper bound at nonnegative partners. If a negative row occurs, all highs indeed satisfy \(H\ge e\) by [the negative-axis argument](../negative-axis.md). At a negative partner \(t=-w<0\) the left side in (1) increases from its value at zero by \((\alpha-d_s)w\), whereas the right side decreases by \(.8w\). Thus for a nonnegative first row the test at zero suffices in this case.

We write \(\nu=e^{-L}\). Useful estimates are \(B>24\,000\,000\), \(B/L^2>60\,000\) and \(1/c<1.00001L\). The numerical bounds in this note are uniform since \(L^m e^{-L}\) decreases here for each exponent \(m\le5\) used below.

## 2. Small and negative rows

First let \(0\le s<B/L^2\), put \(w=s+1,\ f=w\). Then \(2f-s-P(s)>w\). We use two estimates for the loss \(d_s(W_t+jz_t)\) on nonnegative partners. Denote an upper bound valid throughout by \(p w\), and one valid at \(t>2\) by \(Q/(t-2)\). The latter follows from
\[
 z_t\le\lambda/(t-2),\qquad W_t\le\lambda^2/[2(t-2)]
\]
by integrating the first estimate in price. Thus \(Q=d_s(\lambda^2/2+j\lambda)\) suffices.

* For \(H\ge e^2\) take \(p=d_s(\lambda+1+j)/w\). Since \(\lambda+1\le 2A\) and \(\lambda\le2X\), we have \(p\le 2w/(cX)\) and \(Q\le 2w^2/c\). For \(s\le100\), \(w/X\le 1+1/(H-1)\) gives \(p\le2.32L\). For \(s>100\) use the sharper \(p\le 2.03L/\log s\). To see it, \(p\) is a convex combination of \(w/(cX)\) and \(w(\lambda+1)/(cXA)\). The first uses \(X> s\log H/2\). For the second set \(b_1=H/s,\ Z=\log H\). Then
\[
 \frac{w(\lambda+1)}{XA}
 \le \frac{w H}{sX}\frac{2b_1-Z}{b_1(b_1-1)}
 \le \frac{1.03}{Z-2}\le\frac{2.02}{\log s}.
\]
Indeed \(H>s,\ Z>\log100,\ (2b_1-Z)(Z-2)\le b_1(b_1-1)\) by completing a square.
* For \(e\le H<e^2\), \(w<8\) since \(s\le2(H-1)/\log H\). Also \(\lambda<13,\ j\ge5\). The same choice \(p=d_s(\lambda+1+j)/w\) gives \(p\le10L\) using \(w/X\le2+1/(e-1)\) and \(1+14/5=3.8\). Here \(Q\le4.61Lw^2\).
* For \(H<e\), \(w<4.5\), and there is no negative partner. Put \(x=H-1\). The equal-cost switch gives \(\lambda\le x^2/3<1\) as in [the support audit](../support-audit.md). On actual low occurrences \(z_t\le\sqrt{3\lambda}\le x\) by the reverse switch, as in [reduction.tex](../extreme/reduction.tex). This applies also to the hypothetical low at a high occurrence. Indeed at \(t\ge2\) the series gives \(z_t\le\sqrt{\lambda}\), and at \(t<2\) a high must be at least \(e\) by the switch, forcing \(\lambda\ge2(e-2)>1\). We have \(W_t\le z_t^2+\lambda z_t\) on nonnegative partners by the low equation or \(\varphi(U_t)\ge0\). Thus \(W_t+5z_t\le8x,\ X\ge x\), and we can take \(p=8L,\ Q\le4.61Lw^2\).

In all cases,
\[
 \max(1,p)^2 wL/B<.86,\qquad
 Q/(B/5-2)<.51w,\qquad Q/(B-2)<.11w .
\]
For the first inequality above 100 use that \((s+1)/\log^2 s\) increases there and
\[
 1.01(2.03)^2L/(L-3\log L-.001)^2<.86.
\]
The last bound decreases from \(L=20\). The larger coefficient \(4.61\) for \(Q\) only applies below \(w=8\).

Take \(\alpha=1.25(p-1)_+w/B\). For \(t\le B/5\) the bound \(pw\) suffices, and for \(B/5\le t\le B\) use the second bound. At \(t\ge B\), divide by \(T\) and use (2). It suffices that
\[
 .89w(1-h)-1.25(p-1)_+wh+.8Bh^2/(2L+1)>0.
\]
This follows from the negative discriminant since \(1.25^2(.86)<4(.89)(.8)L/(2L+1)\).

For a negative first row \(s=-w<0\), take \(f=.7,\ \alpha=.5 L/B\). Its high \(H\ge e\) satisfies \(u=0,\ X=H,\ A=H+w,\ \lambda=2(H-1)+w\log H\). The intercept after subtracting \(P(s)\) is \(.5+.2w\). The loss at nonnegative partners, and also at the only negative partner \(t=s\), is at most
\[
 \frac{.49}{c}\frac{2H+w(1+\log H)+j}{H(H+w+j)}\le .37L,
\]
because \((1+\log H)/H\le2/e\). This handles \(t\le B/5\). For \(t\ge B/5\) use
\[
 d_s(\lambda^2/2+j\lambda)\le L(1+w).
\]
Indeed \(\lambda^2\le(H+w)(4H+w\log^2 H)\), and \(\log^2 H/H\le4/e^2\). The loss is then below \(.001(1+w)\). At \(t>B\), (2) also pays for \(\alpha(t-B)\), since \(.49(1-h)-.5Lh+.8Bh^2/(2L+1)>0\) by the negative discriminant. This proves strictness in (1) on every small or negative first row.

## 3. Normalized comparison

Take \(s\ge B/L^2,\ f=s\). Put
\[
 S=s/B,\quad z=cH/s,\quad
 Y=c\Delta/s^2=z^2/c-z+c u(1-u/s)/s.
\]
Here \(H>s\) by the entry equation. Initially \(\log H>\log s\ge L-3\log L-.001>.55L\). Using \(H>s\log H/2\) once more gives \(\log H>.63L\), so \(z>.31,\ Y>1.6\). Thus \(d_s\le1/Y<.8\), and no shift adjustment is needed. If \(\lambda\le13\), use \(\alpha=0\). Then \(P(s)\le.8s\) and \(d_s(W_t+5z_t)\le19/1.6\) for \(t\ge0\), sufficient for strictness. Otherwise \(j=0,\ d_s=1/Y\).

Write
\[
 a=\lambda/B=S[2z/c-\log(k S z)]-2/B,\quad
 \delta=a+1/B-Y(S-P(s)/B),\quad K=1-\delta .
\]
The identity \(\lambda\) uses \(H=k S z\). At nonnegative partners
\[
 \frac YB(R_s(t)-P(s)+P(t))=
 K+(Y\alpha-1)(1-T)-T U_t+U_t^2/B+Y P(t)/B .
 \tag{3}
\]
Unless the central box of Section 5 applies, use \(\alpha=\delta_+/Y\). If \(\delta\le0\), (1) follows immediately from \(W_t\le W_0\), strictly since \(W_t<W_0\) for positive \(t\) and \(P(0)>0\). If \(\delta>0\), then \(Y\alpha=1-K\). For \(t>0\), divide (3) by \(T\), use \(U_t\le e^{-a/T}\) and drop \(U_t^2/t\). At zero (3) is strictly positive. It therefore suffices to prove
\[
 \delta < 1-e^{-a/T}+Y\zeta(T)\qquad(T\ge1)
 \tag{4}
\]
since the bound at 1 handles \(0<T<1\).

Define
\[
 \Psi(z)=(z-1)^2/c+\log z-(z-1),\qquad C=\log k-1/c .
\]
Direct expansion yields
\[
 K=S[\phi(S)+\Psi(z)+C]+1/B+
       c u(1-u/s)/B-Y P(s)/B .                         \tag{5}
\]
We have \(0\ge C\ge-1.001L\nu,\ Y\le1.00001 Lz^2\), and \(\Psi(z)\ge .919L(z-1)^2\) by integrating \(\Psi'(z)=(z-1)(2/c-1/z)\). For \(S\ge1\),
\[
 Y P(s)/B\le .88 S[\phi(S)+\Psi(z)] .
\]
Indeed \(\phi+L(z-1)^2\ge L\phi z^2/(L+\phi)\) by completing a square, and \(.88(.919)>.8(1.00001)\). For \(S\le1\) the same bound holds with .0001 instead of .88, by \(S\phi(S)\ge(1-S)^2/2\), \(z^2\le2+2(z-1)^2\), and \(S\ge L^{-2}\). Consequently \(\delta>0\) requires \(S<10\), since \(.12(10\log10-9)>1.0001\) and \(\phi\) increases above one.

Outside the central box
\[
 |S-1|\le .1/L,\qquad |z-1|\le .1/L,                         \tag{6}
\]
these bounds imply
\[
 \delta \le 1-.0004/L^2.
 \tag{7}
\]
For the \(S\)-boundary use \(S\phi(S)\ge (S-1)^2/(2\max(1,S))\), minimized on the excluded ranges at their inner endpoints. For the \(z\)-boundary with \(S\) in range use the lower bound on \(\Psi\). The debit from \(C\) after multiplication by \(L^2\) is at most \(10(1.001)L^3\nu\). For \(S\le1\), (5) also gives the useful sharper upper bound
\[
 \delta\le1.001 S m,\qquad m=1-\log S.
 \tag{8}
\]
To see this use \(Y P(s)/B\le1.802 L(1+(z-1)^2)/B\), absorb the square term in \(S\Psi\), and note \(1.802L^3/B+1.001L\nu<.001\).

## 4. Controlling the normalized loss off center

For \(\delta>0\) put \(p=\delta/Y\). We first prove
\[
\begin{array}{lll}
 S\le1,\quad m=1-\log S: &
 \delta/a\le1.12m/L,&
 pL\le1.12S m/(1-1.12m/L),\\
 .9\le S<10: &
 \delta/a\le1.24/L,&pL\le1.31 .
\end{array}                                                     \tag{9}
\]
The important estimate is at fixed \(s\) with the high free. Let \(h_0>1\) solve \(h_0-\log h_0=\log s-1\). With \(b_1=H/s>1\),
\[
 \frac{a+1/B}{S Y}\le
 \frac{2b_1-\log(sb_1)}{c b_1(b_1-1)}
 \le \frac{1}{c h_0}.
\]
Indeed the derivative of the middle expression has sign \(\log(sb_1)-b_1-1\), and its value at the maximum is \(1/(c h_0)\).

When \(S\le1\), \(m/L\le(1+2\log L)/L<.35\). Testing \(h=L-1.1m\) gives \(h_0\ge h\), since \(-\log(1-1.1m/L)\le1.4m/L\) by convexity and the endpoint .35, and \(\log(1-\nu^2)>-.001\). When \(S\ge1\) use \(h=L+\log S-1.1\), since \(\log(1-1.1/L)>-.06\). Thus
\[
 \frac{\delta}{a+1/B}\le1-c h_0(1-P(s)/s).
\]
For \(S\le1\) this is at most \(1.11m/L\) by \(P(s)/s\le.9 L^2/B\). For \(S\ge1\) it is at most \(1.11/L\), using \(1-P(s)/s\ge L/(L+\log S)\). Since \(a+1/B>Y(S-P(s)/B)\ge .32 S\), replacing \(a+1/B\) by \(a\) raises either bound by a factor below 1.001. This proves the claimed price bounds. The bound on \(p\) below \(S=1\) follows since
\[
 p=S(1-P(s)/s)\frac{\delta/(a+1/B)}{1-\delta/(a+1/B)} .
\]
On \([.9,1]\) use \(S m\le1,\ 1.12m\le1.24\). For \(S\ge1,\ x=\log S\le\log 10\),
\[
 \frac{p L}{S}\le
 \frac{1.101-x}{1+(x-1.101)/L}+.8\phi(S)
 \le 1.18-x+.8\phi(S).
\]
The first term used \(c h_0\ge1+(x-1.101)/L\), and the second inequality uses \((x-1.101)^2/(L+x-1.101)<.079\). Thus \(p L\le.8+S(.38-.2\log S)\le .8+.2e^{.9}<1.31\), as required.

To prove (4), divide by \(\delta\). It suffices that
\[
 \frac{1-e^{-(1-h)a}}{\delta}+\frac{\zeta(T)}p>1 .
\]
For any fixed \(b>0\), \((1-e^{-b\delta})/\delta\) decreases with \(\delta\).

* On \(.9\le S<10\), use (7) and (9). With \(v=1-.0004/L^2\ge .99999\), a sufficient lower bound for the left side is
\[
 (1-e^{-(1-h)Lv/1.24})/v + (.8/1.31)D/(1+D/20).
\]
For \(h\le.1\), \(L^2e^{-.9L(.99999)/1.24}<.0004\) by testing at 20. For larger \(h\), set \(L=20,\ v=.99999\) in the exponential, drop the division by \(v\), and bound the exponential at the right and \(D\) at the left of the intervals with knots \(.1,.5,.75,.9,.95,1\). All five inequalities pass.
* On \(S\le.9\), use (8) and (9). Multiplying the lower bound by \(1.001S m\), it suffices to show
\[
 1-e^{-SL(1-h)/1.12}+.43D/(1+D/20)>1.001S m .              \tag{10}
\]
Here \(.8(1-.35(1.12))/1.12>.43\). For \(S\le.005\) and \(h\le.5\), use \(1-e^{-x}\ge x/(1+x)\), with \(x=SL/2.24\). Then \(1.001(2.24m/L+Sm)<1\) since \(m/L<.35\) and \(S m\le .005(1-\log .005)\). For \(h\ge.5\) the second term alone suffices on this small range.
* Finally on \(.005\le S\le.9\), replace \(L/1.12\) by 17.8 in (10). On a rectangle use the lower \(S\) and upper \(h\) in the first term, the lower \(h\) in the second and the upper \(S\) in \(S m\). The rational program checks 151 such closed rectangles by bisection. The exponential upper bounds use the reciprocal of the positive Taylor sum for \(e^x\) through degree 64. Logarithms use the rational series of [crossover.py](../all-d/crossover.py).

## 5. The central box

For (6) take \(\alpha=\varphi(U_B)/Y\). The partner loss from replacing \(B\) by \(t\ge0\), after subtracting the linear term, is
\[
 D_t=W_t-W_B+(t-B)\varphi(U_B).
\]
We have \(a\ge L-.32,\ Y\ge.93L\). For \(w=-\log U_t\) one has \(W''_t=U_t w^2/(t-2U_t)\), with the derivatives here in \(t\). On \(0<t\le B\), \(w\ge L-.32\), and \(W''_t\) increases since the derivative has sign \(w-3+2U_t w/(t-2U_t)\). Hence
\[
 D_t/Y\le (1-T)^2 B^2 W''_B/(2Y)
 <.75(1-T)^2 .
\]
Indeed \(w^2e^{-w}\le L^2 e^{.32-L}\), \(e^{.32}<1.38\). The estimate extends to zero by continuity. Above \(B\), \(tW''_t\le4/(e^2(1-2/B))<.542\). Integrating twice and also using \(W_t\le W_B\) gives
\[
 D_t/t\le\min(.542\phi(T),1).
\]
This is at most \(Y\zeta(T)\) because \(.8Y>.542L+1\). Thus in either case \(D_t/Y\le P(t)\).

It remains to show \(R_s(B)\ge P(s)\), strictly except at \(s=B,\ H=r\). Define
\[
 \mathcal G=\frac{Y}{B}R_s(B)
   =\frac{c\Delta}{sB}-\frac{W_B}{B}
   =S[\phi(S)+\Psi(z)+C]+1/B+
       E(S,z),\qquad
 E=\frac cB u(1-u/s)-U_B+U_B^2/B .
\]
At \(S=1,z_*=r/k\) the function and both derivatives vanish. Indeed \(u=U_B=1/r\); using \(H\) implicitly determined by \(s,\lambda\), \(\Delta_\lambda=X,\ \Delta_s=\varphi(H)-\varphi(u)\). At the center \(c X/B=1-1/r\) and \(s\Delta_s=\Delta\).

Here are explicit bounds on the small correction \(E\). On the entire central box, for either \(t=B\) or \(t=SB\), put \(V=(\lambda+2)/t,\ \beta=1/t,\ w=-\log U_t\). Then \(w=V-2\beta U_t\ge L-.32\). In fact \(V\) equals \(2z/c-\log(k S z)\), times \(S\) in the first case. Its first and second partial derivatives in \(S,z\) have absolute value at most \(3L\) by direct differentiation. The corresponding bounds for \(\beta\), including order zero, are \(3/B\). Differentiating \(w\) gives
\[
 (1-2\beta U_t)w_i=V_i-2\beta_i U_t .
\]
Thus \(|w_i|\le4L\), and one more differentiation gives \(|w_{ij}|\le5L\), using \(|(U_t)_i|\le4L U_t\) and \(B>24\,000\,000\). It follows that \(|(U_t)_{ij}|\le17L^2 U_t\), and the product rule gives \(|E_{ij}|\le100L^2e^{.32-L}<.001\). These estimates also hold on segments to the center.

Put \(p=S-1,\ q=z-z_*\). Subtracting the zero linearization of \(\mathcal G\) at the center gives the lower bound
\[
 \mathcal G\ge S\phi(S)+.995(.96L)q^2
             -3L\nu |pq|-.001(p^2+q^2).
\]
Indeed \(\Psi''=2/c-1/z^2\ge1.92 L\), \(|\Psi'(z_*)|\le3L\nu\), and the last debit bounds the remainder from \(E\). Here \(Y\le1.03L\). Above \(S=1\) we have \(Y P(s)/B\le .824S\phi(S)\); below 1 it is at most \(.001p^2\). Since \(S\phi(S)\ge p^2/(2\cdot1.005)\), this proves the required strictness away from the center.

## 6. Equality

Averaging (1) now proves the upper bound. Equality requires every high row to be central. At given price, \(s\) and \(H\) these rows have the same off-diagonal low, so repeated rows coincide and merge. The balance equations give mass \(1/k\) per column and subtracting the costs gives equal scales. The common cost then gives \(1/[(r-1)\log r]\). This proves the theorem.

The comparison is a written argument with some rational checks, outside Lean. Run the following in the directory containing the note.

~~~sh
python3 -B guard.py
~~~
