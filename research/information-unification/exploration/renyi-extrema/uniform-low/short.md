# A supported all-low row from 428 to 600

Write \(k=d-2,\ n=k+1,\ L=\log k,\ B_*=(k-1/k)/L\). This note excludes a reduced saturated optimizer with \(n\) columns and a supported all-low row for \(428\le k\le600\), using [the signed comparison](../uniform-signed/comparison.md), (1)–(2). It uses the first six bands of [the interval comparison](../uniform/bands.md). At a shared endpoint either of the adjacent bands in this range works.

## Inputs and notation

Use the saturated reduction in [the endpoint theorem](../low/endpoint.tex), Section 1. Its dimension-independent support statements are proved in [the support audit](../support-audit.md). Write \(p_i\) for the masses, with row zero the all-low row, and \(s_i\) for the shifted cost multipliers. Each of the \(n\) other rows has a high \(H_i\) in its own column. Put \(x_i=s_i-2,\ r_i=H_i-1,\ \gamma_i=p_i x_i,\ h_0=2-s_0\). Then \(x_i>0,\ h_0>0\). Prices \(\lambda_i\) are positive. Choose a column \(a\) with least price. Then \(\lambda_a\le x_a\). We have
\[
  B_* \le \bar s=\sum_i p_i s_i\le n^2/\varphi(n+1)\le1.21 B_*,
   \qquad 70.5<B_*<94.
\]
Use the permutation witness and the Jensen bound of the counting proof. For the last ratio one may use
\((429/428)^2 (1-428^{-2})^{-1}(\log428)/(\log428-1)\).

Use \(u=U(\lambda,s)\) for the low root, \(z_t=1-U(\lambda,t)\) and \(W_t=\lambda-(t-2)z_t-z_t^2\), with \(U(\lambda,t)=0\) at \(t\le0\). At each high suppress the row index, write \(X=H-u,\ A_H=H+u-s,\ \Delta=XA_H\). Then
\[
 2(H-1)-s\log H=\lambda,\quad P=\sum_jp_jW_{s_j}=p_i\Delta,
 \quad P'=\sum_jp_j z_{s_j}=p_iX,\quad A_H=P/P'.
\]
Here \(s>(H-1/H)/\log H\), \(x<r\), and \(\lambda\le r^2/3\), with \(\lambda\le H-2\) above \(H\ge\exp(1)\), by the low-row comparison in Section 3 of the endpoint theorem. In the origin case \(s_0=-w\le0\), all highs satisfy \(H\ge\exp(1)\) and all prices \(\lambda\ge\exp(1)-2>.718\).

Precisely the signed-comparison inputs needed are the following, in the notation of [the mass calculation](../low-support-review.md). Only pairs of high rows are used in the high-pair comparison. With the full law in each denominator, it gives
\[
 B_*\ge \bar s+\alpha_{\rm H}(\bar s-B_*)+
    p_0\left(-s_0+\sum_{i\ne0}p_i R_{s_i}(s_0)\right),\qquad \alpha_{\rm H}\ge0 .
\]
For \(s_0>0\) we require \(R_s(s_0)\ge-.12(B_*-s)-.68-.28s_0\).
For \(s_0=-w\le0\) we require \(R_s(-w)\ge-.12(B_*-s)-.68-.90w\).
These need only hold after averaging over the high rows with their actual weights. In particular a *larger* coefficient in place of .12, common to all rows in a given dimension, suffices since
\(\sum_{i\ne0}p_i(B_*-s_i)\le-p_0(B_*-s_0)\).

Substituting gives, with \(D=.68+.12B_*\ge9.14\),
\[
 p_0\le\begin{cases}
 (.68+.28s_0+s_0)/(D+.16s_0)&s_0>0,\\
 (.68-.10w)/(D+1.02w)&s_0=-w\le0.
 \end{cases}
\]
In particular \(p_0<.35,\ p_0 h_0<.24,\ s_0>-6.8\). In the second case \(p_0<.075\). The \(p_0\) bounds are checked by monotonicity and the two quadratic discriminants in [short.py](short.py).

## Admissible prices

Put \(J=A_H-\lambda\). If \(s_0\ge0\), then \(J\le1\) by the low quotient bound. In the origin case the argument of [range.md](../low/range.md) gives
\[
 J\le\frac{(1+w)p_0}{p_0+.855\lambda/(1.21B_*+.24+\lambda)}.
\]
This follows using \(P'\ge p_0+(1-p_0)^2\lambda/(\bar s+p_0w+(1-p_0)\lambda)\). To prove \(J<a'\) when \(\lambda\ge l\), test negativity of
\[
 (1+w-a')(.68-.10w)-\frac{.855a'l}{1.21B_*+.24+l}
        (.68+.12B_*+1.02w).
\]
The ratio multiplying \(.855a'l\) decreases with \(B_*\) for the tested \(l\le5\). The rational script tests the discriminant at 94. The resulting bounds are
\[
 \begin{array}{c|rrrrrr}
 l&.718&.79&1&1.5&3&5\\\hline
 a'&4&3.89&3.60&3.10&2.30&1.80 .
 \end{array}
\]
Thus \(J<4\) always. For \(s\ge9\), \(J\) increases with \(s\) and decreases with \(\lambda\) as in the range proof. In each of the first four price intervals the value at \(s=9\) and the upper price exceeds the listed bound for the lower price. The script proposes branch lower bounds by bisection and tests both residuals. For \(s_0\ge0\) the bound 1 suffices even for smaller prices. Hence \(s\ge9\) implies \(\lambda>3\).

At the least price \(u>1/\exp(1)\) and \(s\ge2H/(1+\log H)\). If \(H\ge18\), this gives \(J\ge H(\log H-3)/(\log H+1)+2+u>1.8\). At smaller prices \(\lambda\le l'\) with \(l'=1.5,3,5\) use
\[
 J\ge H-(2H-2-l')/\log H-l'+u
    > 4,\ 3.1,\ 2.3 \quad\text{respectively}.
\]
Each bound is tested at 18 and increases thereafter. Applying the table on the resulting three subintervals excludes this case. Thus \(H_a<18,\ s_a<12\). Finally \(H-s(\log H-1)=u+2-J>-2\) gives \(H>4.2s,\lambda>150\) for \(s\ge50\), and \(H>2.95s,\lambda>37\) for \(s\ge20\). Test the two ratios at 50 and 20 on the increasing branch \(H>s\), and improve \(J<4\) to \(J<1.8\) once the price exceeds 5.

## Additional high rows

Use the band parameters \(\theta,A,\tau\), \(b=B_*-\theta/L-2,\ c=b/k\), the nonnegative \(g\) and loss \(\ell\) in [the interval comparison](../uniform/bands.md). Put
\[
 e=\bar s-2-b\ge\theta/L,\quad
 M=\{i\ne0,a:s_i\ge9\},\quad J_0=\{i\ne0,a:s_i<9\},\quad N=|J_0|,
\]
\[
 q=1-\sum_M p_i,\quad
 \delta=\gamma_a+\sum_{J_0}\gamma_i-p_0h_0,\quad
 v=\sum_M\gamma_i=b+e-\delta,\quad \pi_i=\gamma_i/v\ (i\in M).
\]
Since \(\delta\le10(q-p_0)\), \(v>b-10>0\). Write \(G=\mathbb E_\pi g,\ I=\sum_M p_i/x_i\). At price \(\lambda_a\) put \(T(t)=W_t+d z_t\) where \(d=(x_aH_a+\lambda_a-r_a^2)/r_a\). The [charge lemma](../low/charge.md) and [support audit](../support-audit.md) give
\[
 \delta\le\sum_{J_0}p_i(x_i+T(s_i))+\begin{cases}
 .16 I& H_a\ge15/8,\\
 .125I+.02p_0& H_a<15/8 .
 \end{cases} \tag{1}
\]
In either case \(T(s_i)\le\min(.235,.16/x_i)\).

Let \(C=.154\) for the first five bands and \(C=.151\) for the sixth. We use the following estimate, with the same \(G\) as in the main comparison.
\[
 p_i[x_i+T(s_i)-G(b-x_i)]< C\qquad (i\in J_0). \tag{2}
\]
Here is the certificate for (2). Write \(R=1.315 b,\ d_0=\sum_{\rm high}p_i\min(1,x_i/R)\). As in Section 3 of the endpoint theorem, \(d_0\ge\mathbb E_\pi\min(1/1.315,b/y)\), with \(y=t-2\). Put \(\Lambda=11.30\) for the first five bands and \(13.4\) for the sixth. We have
\[
 b g(t)\ \ge\ \Lambda\,g_*(y/b).
\]
Here \(g_*\) is zero below its first knot, constant after its last, and piecewise linear through
\[
 \begin{array}{c|rrrrrrr}
 y/b &1.315&1.680&2.310&3.040&4.600&7.615&10.800\\\hline
 1000g_* &0&50&175&361&695&925&1000 .
 \end{array}
\]
Indeed the scale \(b(k)/k\) decreases. At either bracketing node \(n'\) of the interpolation the knot \(T_j\) is displaced to at most \(T_j(1+\rho)+1/b\) in these units, where \(\rho\) is the relative step bound. Also \(b/\log n'\ge b/(\log k+\rho)\ge\Lambda\) by evaluating the last ratio at the left endpoint of the band. Its increase follows from \(b=(k-1/k-\theta)/\log k-2\) by differentiation. All knot comparisons and ratio tests use the table in the rational script.

For the intercepts \(a'\) in the function **audit** of [additional.cpp](additional.cpp), a slope \(j'\) is certified by
\[
 \min(1/1.315,1/z)\ge a'-j'g_*(z)\quad (z>0).
\]
On each middle interval maximize the concave quadratic \(z(a'-j'g_*(z))\) by its vertex clipped to the interval. Use \(a'\le1/1.315\) and \(j'\ge a'\) on the exterior pieces. This gives \(d_0\ge a'-j'bG/\Lambda\).

For each price \(\lambda_i\) in (2) we use the chords in the endpoint theorem with \(R\) in place of 88. They give
\[
 P\le(1-d_0)W_2+d_0\lambda^2/(2R)+p_0(W_{s_0}-W_2),\qquad
 P'\le(1-d_0)z_2+d_0\lambda/R+p_0(z_{s_0}-z_2)
\]
where the second is only used for \(\lambda\le1.5\). Recall that \(W_t\) is convex and decreasing and \(z_t\) is convex on \(t\ge2\) for those smaller prices. Divide by \(\Delta\) or \(X\) respectively to bound \(p_i\). Use \(b\ge68.5\) or \(85\) in the sixth band, both for \(R\) and in the expression \(1-x_i/b\). Substituting each line when the coefficient of \(d_0\) is negative, the product in (2) is bounded by the maximum of a concave quadratic in \(bG\) whenever the factor \(x_i+T(s_i)-(1-x_i/b)bG\) is positive. For \(bG\ge9\) that factor is nonpositive.

The remaining price and high reductions are the ones in Section 3 of the endpoint theorem. In particular \(H<32\) here. If \(r\le1/32\) then \(p_i\le1/2\) and \(p_i(x_i+.235)<.134\). For larger \(r\) and \(\lambda\le2^{-18}\) the bound is below .029 by the switch \(z\le\sqrt{3\lambda}\). For the remainder use the rectangle \(1/32\le r\le31,\ 2^{-18}\le\lambda\le32\). On a price box use \(p_0(W_{s_0}-W_2)\le.24\) or the new bounds on \(p_0\) over \(s_0\) in steps of \(1/64\), from \(-7\) to 2. Negative multipliers are included only if the upper price is at least .718. If \(\sqrt{3\lambda_{\rm hi}}<1\), one can omit boxes of \(s_0\) below the minimum possible value of \((\lambda+2z)/(-\log(1-z))\) obtained from the lower price and the upper deficit. Root locations, line slopes and quadratic maxima are enclosed with directed endpoints. The two tests accepted 4,361 and 2,348 boxes. The case where the first factor in the product is nonpositive already gives (2). The proof works with the nonnegative majorant for the charge, so every upper substitution into (1) remains valid.

## Cost-weighted count

Use \(D_t=(W_2-W_t)/(t-2)\) with its continuous value at two and \(\bar D=\mathbb E_\pi D_t\). The secant \(D_t\) decreases from at most one to zero. At each retained price the error is
\[
 P-W_2+b\bar D=-e\bar D+p_0h_0(D_{s_0}-\bar D)
       +\sum_{j\in J_0\cup\{a\}}\gamma_j(\bar D-D_{s_j}).
\]
As in Section 4 of the endpoint theorem, the terms on \(J_0\) are nonpositive. If \(s_a>9\), then \(D_{s_a}\ge.7\bar D\), \(H_a>12\), and \(\gamma_a\le x_a/H_a<.7\). Otherwise the last term is nonpositive as well. This gives the bound \(.24(1-\bar D)+.21\bar D\le.24\). For \(\lambda>150\), put \(\rho_t=1-D_t\). Then \(\rho_{12}\le1.2\exp(-150/12)<.0000045\). If \(1-\bar D\le\rho_{12}\), use the nonpositive terms on \(J_0\) and \(\gamma_a<1\). Otherwise combine all removed terms with the \(p_0h_0\) term, using \(\rho_{s_j}\le\rho_{12}\) on removed highs. In both cases the error is bounded by
\[
 1.24(.0000045)+(-\delta)_+ .
\]
On \(s\ge50\), \(x^2/(c\Delta)\le1/(4.2\cdot3.2c)<.5\), since \(\Delta=H(H-s)+u(s-u)\).

Define \(S_2=\sum_M c(1-\gamma_i/c)^2,\ D_1=\sum_M \gamma_i\ell(s_i)\), and \(D_*=.12 v\pi([9,20])\pi([50,100])\), where intervals refer to \(s\). If the crossing penalty is available on a larger set we use only this subset. Put \(U_*=S_2+D_1+D_*\). Since \(|M|=k-N\),
\[
 b-Nc=2v-v\mathbb E_\pi[xP/(c\Delta)]+S_2.
\]
Use the band comparison with two independent \(\pi\)-distributed arguments. Its .24 covers \(s<50\), and the sum of errors on \(s\ge50\) uses the bound \(\sum p_i x_i^2/(c\Delta_i)<.5\) over that set. Thus
\[
 U_*+e+Nc+G(bq-\delta+e)
 \le\delta+.000003+.5(-\delta)_+ .
\]
The coefficient of \(G\) is at least \(\sum_{J_0}p_i(b-x_i)\). In particular \(\delta>0\) since \(e\ge\theta/L>.000003\). By (1) and (2),
\[
 U_*+e+N(c-C)\le .000003+\begin{cases}
 .16I& H_a\ge15/8,\\
 .125I+.02p_0& H_a<15/8 .
 \end{cases} \tag{3}
\]
All six bands have \(c>C\). Initially \(I\le1/7\) and \(p_0<.35\), hence \(U_*,e<.026,\ v-b\le.026\).

### An improvement in the small-high case

If \(H_a<15/8\), then \(p_a>p_0/3\). To see this write \(r=H_a-1,\ z=1-U(\lambda_a,s_0)\). We show \(z>r/3\), implying the assertion by balance. This is immediate when \(z=1\). Otherwise, as \(s_0\) is the smallest multiplier, the low quotient \(W_{s_0}/z\) bounds \(A_H\) above by its price-averaging identity, as in the support audit. At fixed \(z\), the quotient \(\lambda/z+2-z-(\lambda+2z)/(-\log(1-z))\) increases with \(\lambda\). Since \(s_0<2\), the price is at most \(2[-\log(1-z)-z]\). Using the series and the logarithmic mean inequality in the support audit gives
\[
 \frac{r^2}{3(2+r)}\le \frac{X^2}{3(H+u)}
 \le A_H\le \frac{2[-\log(1-z)-z]}z-z
 \le \frac{2z^2}{3(1-z)} .
\]
For \(r\le7/8\) this is impossible at \(z\le r/3\).

### Closing the inequalities

Let \([\ell_0,m]\) be a band, \(b_0=b(\ell_0),\ V_0=b_0-10\) and \(L_1=\log m\). Suppose \(U_*\le U\). The affine part of \(\ell\) gives
\[
 q\ge q_0=\max(0,1-\tau-U/(.004 V_0)-.026/V_0),\qquad
 I\le I_0=\tau(1-q_0)/b_0+U/(.004 b_0\cdot7).
\]
For the first inequality use \(D_1\ge.004[b(1-q)-\tau v]\). For the second, apply \(b/x\le\tau+\ell/.004\), multiply by \(p_i\), and sum, using \(x\ge7\). Jensen with the positive-part square in \(\ell\) yields
\[
 q\le 1-A+\sqrt{U L_1/(.16 V_0)}+10(q-p_0)/V_0.
\]
Indeed \(\mathbb E_\pi(b/x)=b(1-q)/v\) and \(b-v\le10(q-p_0)\). When \(H_a<15/8\), \(q-p_0\ge p_a>p_0/3\), so
\[
 p_0\le P_0=\frac{1-A+\sqrt{U L_1/(.16 V_0)}}{1+(1-10/V_0)/3}.
\]
It follows from (3) that
\[
 U_*+N(c-C)\le
 \max(.16I_0,.125I_0+.02P_0)+.000003-\theta/L_1 .
\]
Starting from .026, [short.py](short.py) iterates this bound twelve times, stopping if negative. It rounds the square root upward in units of \(10^{-6}\) and each output upward in units of \(10^{-7}\). The final upper bounds in order are
\[
 .0047398,\quad .0042720,\quad .0036520,\quad .0018960,\quad
 .0002405,\quad -.0013637 .
\]
Thus the sixth band is excluded. On the other five the checks give
\[
 N=0,\quad U_*<.005,\quad q>.09,\quad I<.015 .
\]
The minimum difference between \(c-C\) and the upper bound exceeds .00059.

## Deletion

Each \(\gamma_i\) on \(M\) exceeds .12 by the square remainder. A row in \([9,20]\) would pay at least \(.12(.1)/L_1\) through \(D_1\). Where this does not suffice, the script bounds the probability of \([50,100]\) from below by \(1-U/(\eta V_0)\), using
\[
 \eta=\min\{.004(b_0/48-\tau),\ (.16/L_1)(A-b(m)/98)^2\}>0
\]
off that interval, after checking \(A>b(m)/98,\ b_0>48\tau\). Then \(D_*\) alone exceeds the available budget if even one row is in \([9,20]\).

All retained rows therefore have \(\lambda>37\). As in Section 6 of the endpoint theorem, \(P'\ge\lambda/(\lambda+114)\) by Jensen since \(\mathbb E(s)_+\le1.21B_*+.24<114\). Thus \(a_i\le1/\varphi(H_i)\le p_i/[P'_i(\log H_i-1)]<1.33p_i\), improved to \(.41p_i\) at \(s\ge50\). The total mass of retained rows below 50 is at most \(U/[.004(b_0-48\tau)]<.05\), whence \(S=\sum_M a_i<.46\).

For clarity the resulting cost bounds for column \(a\) are as follows. Put \(r=H_a-1,\ z=1-U(\lambda_a,s_0)\), \(D_a=\varphi(1+r)-\varphi(1-z)\). Comparing costs on rows \(a,0\) gives \(a_a\varphi(1-z)\ge1-S>.54\) and \(0\le a_aD_a\le S(1+37/12)\exp(-37/12)<.19 S\). Thus \(H_a<3,\ s_a<4\). On \(0<t\le4\) the absolute derivative of each retained low cost is at most \(w^3e^{-w}/\lambda<.0021\) for \(w=-\log U(\lambda,t)\ge37/4\). Below zero the cost is constant. This gives \(D_a\le4(.0021)S/(1-S)\), hence \(H_a<2.73\). In fact \(z\le r\) by the cost comparison, and \(s_a-\max(s_0,0)\le3r\) by the entry equations. Since \(1/a_a\le r^2/1.08\), we have \(D_a\le3(.0021)(.46)r^3/1.08<.009r^3\).

By balance \(p_a r\le p_0 z+\lambda_a I\), so \(q=p_a+p_0\le2p_0+rI/3\). Thus \(p_0>.04\) and \(I/p_0<.54\). The [scalar deletion inequality](../low/deletion.md) now gives negative gain in column \(a\). Removing it leaves a law feasible for \(R(k)\) with gain strictly above the optimum at \(d=k+2\), impossible since a relaxed optimizer embeds there. This completes the exclusion.

## Replay

Run the following from this folder. The rational checks use the logarithm bounds of [crossover.py](../all-d/crossover.py). The scalar test requires C++17, MPFR and GMP.

~~~sh
set -eu
python3 -B short.py
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check"; rmdir "$tmp"' EXIT
c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
    additional.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
"$tmp/check"
~~~

