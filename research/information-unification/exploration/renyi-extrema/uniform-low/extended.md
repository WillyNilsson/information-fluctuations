# An all-low comparison with low prices allowed at larger multipliers

**Claim.** For \(601\le k=d-2\le22026\), the two sets of high-pair estimates below imply that a reduced saturated optimizer with \(k+1\) columns has no supported all-low row. This extends [the argument through 600](short.md). A new estimate charges some omitted high rows even when their multipliers exceed those on retained rows.

We use the setup and notation of [short.md](short.md), including the price and support equations there. In particular
\[
 L=\log k,\quad B_*=(k-1/k)/L,\quad
 B_*\le\bar s\le 1.21B_*,\quad x_i=s_i-2,\quad
 \gamma_i=p_i x_i,\quad E=p_0(2-s_0).
\]
Here \(s_0<2\), and each of the \(k+1\) other rows has a unique high in its own column. Row \(a\) has least price and \(\lambda_a\le x_a\). The functions \(W_t,z_t\) use the price of the first row in a comparison. The pressure identities are \(P=\sum p_iW_{s_i}=p_j\Delta_j,\ P'=\sum p_i z_{s_i}=p_j X_j\) at price \(\lambda_j\), where \(u=U(\lambda,s),\ X=H-u,\ A_H=H+u-s,\ \Delta=XA_H\). Use \(b=B_*-\theta/L-2,\ c=b/k\) and the parameters and functions \(A,\theta,g,\ell\) of [the interval comparison](../uniform/bands.md), beginning with its band at 600. At shared endpoints use the band within the range of the appropriate table row below.

## High-pair inputs and mass estimates

The high count includes every high as a first row and all rows as partners. As in [the mass calculation](../low-support-review.md), the denominators are computed with the full law. A nonnegative symmetrized residual on pairs of highs implies
\[
 0\ge -s_0+\sum_{i\ne0}p_i R_{s_i}(s_0) . \tag{1}
\]
Indeed the other terms are the square remainders and a nonnegative multiple of \(\bar s-B_*\), and \(p_0>0\). In (1) the residuals are those after the count corrections, before comparing to any antisymmetric function.

**First range, \(601\le k\le900\).** Use the [signed floors](../uniform-signed/comparison.md), (1)–(2), with
\[
 R_s(s_0)\ge -.10(B_*-s)-.64-
 \begin{cases}.28s_0&s_0>0,\\ .91w&s_0=-w\le0 .\end{cases}
\]
It suffices that this hold on averaging over the high rows. As in the preceding note, the bound is preserved if .10 is increased uniformly. Since \(.64+.10B_*>10\), (1) gives
\[
 p_0\le\begin{cases}
 (.64+1.28s_0)/(10+.18s_0)&s_0>0,\\
 (.64-.09w)/(10+1.01w)&s_0=-w\le0 .
 \end{cases}\tag{2}
\]
Thus \(p_0<.32,\ E<.24\), improved to \(p_0<.08,\ E<.17\) in the second case.

**Second range, \(901\le k\le22026\).** Use [the ordered comparison](../uniform-high/skew.md), (1)–(2), on high pairs and with an actual supported low partner. Its number of rare columns is one larger than our \(k\). The hypotheses on an origin partner follow from \(H\ge\exp(1)\) and \(\lambda\ge\exp(1)-2\), and the all-low case has no repeat. The comparison gives
\[
 R_s(t)\ge F(s)-F(t)+\beta(s)(B_*-t_+)-\beta(t)(B_*-s_+).
\]
The right side cancels on pairs of highs. The needed bounds are \(\beta(t)=0\) for \(t\le2\), \(F(t)\le.24\) for \(0<t\le2,\ F(-w)\le.24+.99w\) for \(w\ge0\), and for \(s>2\)
\[
 \beta(s)\ge0,\quad F(s)\ge\frac{.35s}L(1-B_*/s)_+^2,\quad
 F(s)+(B_*-2)\beta(s)\ge\frac{.4}L(.965s-B_*). \tag{3}
\]
For example above \(B_*\) put \(h=1-B_*/s,\ \phi=-\log(1-h)-h\). The functions \(F(s)=.82s\phi/(L+\phi)\), \(\beta(s)=.525(s/B_*)\min(.43,(h-.035)_+)/L\) suffice. Indeed \(\phi\ge h^2/2\) and \(L>6.8\). The capped linear term pays the last bound until \(h=.465\), then \(.35h^2+.51(.43)>.4(h-.035)\). Below \(B_*\) nonnegativity suffices for (3).

Set \(K=.4B_*/L>7.7\). The affine bound in (3) and \(\sum_{i\ne0}p_i s_i\ge B_*-p_0s_0\) yield
\[
 \sum_{i\ne0}p_i[F(s_i)+(B_*-(s_0)_+)\beta(s_i)]
 \ge K\big[(1-.965s_0/B_*)p_0-.035\big].
\]
For \(s_0>0\) this gives
\[
 p_0\le\frac{.24+s_0+.035K}{.24+(1-2/B_*)K}
     \le .07+(p_{\max}-.07)s_0/2 \tag{4}
\]
where \(p_{\max}\) is listed below. The endpoint bounds are checked at the smallest \(k\) in each range since \(B_*,K\) increase. Thus \(p_0<.32\) and \(E<.25\).

For \(s_0=-w\le0\), (1) and the nonnegative, affine and quadratic bounds respectively give
\[
 \begin{split}
 (\ .24+.99w\ )p_0 &\le .24-.01w,\\
 (\ .24+.99w+K\ )p_0 &\le .24-.01w+.035K,\\
 (\ .24+.99w\ )p_0+6.7p_0^2 &\le .24-.01w .
 \end{split} \tag{5}
\]
Indeed with \(Z=\sum_{i\ne0}p_i s_i\ge B_*\), the quadratic lower bound sums to at least
\[
 \frac{.35}{L}\frac{(Z-(1-p_0)B_*)^2}{Z}\ge\frac{.35B_*}{L}p_0^2>6.7p_0^2 .
\]
This uses Cauchy–Schwarz and monotonicity in \(Z\). In particular \(p_0<.08\). To show \(E<.25\), substitute \(p_0=.25/(2+w)\) in the last two inequalities. For \(w\le4.8\) the affine one fails already at \(K=7.7\) and the excess grows with \(K\). For \(w\ge4.8\) the quadratic one fails, since after multiplication by \((2+w)^2\) the cubic difference has positive coefficients in powers of \(w-4.8\). The [rational checks](extended.py) verify these tests and the numerical inequalities used below.

## Retained and omitted rows

Use the following constants for the first and second ranges, respectively.
\[
 \begin{array}{c|rrrrrr}
 &T&\kappa &X_{\max}&S_{\max}&E_{\max}&\epsilon\\\hline
 601\ldots900&7&2.6&10&14&.24&.000019\\
 901\ldots22026&10&3&22&24&.25&.0021
 \end{array}
\]
Retain in \(M\) all highs except \(a\) which satisfy **both** \(x_i\ge T\) and \(\lambda_i\ge3\). Call the other highs apart from \(a\) the set \(J_0\), of size \(N\). We will use the facts
\[
 x_j\le X_{\max}\quad(j\in J_0),\qquad
 s_a<S_{\max},\quad (x_a-T)_+/H_a\le E_{\max},\qquad
 H_i>4.2s_i,\ \lambda_i>150\quad(s_i\ge50).
 \tag{6}
\]

Here are the price checks for (6). Put \(J=A_H-\lambda\). This is at most 1 for \(s_0\ge0\). For the origin the [range proof](../low/range.md) gives
\[
 J\le\frac{(1+w)p_0}{p_0+.84\lambda/(D+\lambda)},\qquad
 D=162\text{ or }2668,
\]
because \(\bar s+p_0w\le1.21B_*+.25<D,\ (1-p_0)^2>.84\).
Substituting (2) or the first inequality of (5) gives the upper bounds in the following table, valid throughout each indicated price ray. The quadratic discriminants are checked in the function **Gtest**.

| Range | Price thresholds | Upper bounds in corresponding order |
|---|---|---|
| First | .718, 5 | 4.8, 2.5 |
| Second | .718, 3, 8, 12, 16, 100 | 19.5, 15, 12, 10, 9, 3.8 |

Since the origin forces \(\lambda>.718\), the first bound of each row holds at all actual prices in its range. For \(s\ge9\), \(J\) increases with \(s\) and decreases with price. At \(s=12\) or \(24\) respectively and price 3, testing \(H=s+3+a'\) with \(a'=5\) or \(19.5\) gives \(J>a'\). Thus on omitted rows with \(\lambda<3\) we have \(s<12\) or \(24\), as needed. On \(s\ge50\), \(H-s(\log H-1)=u+2-J>2-19.5\), so testing \(3.5s\) gives \(H>3.5s\), hence \(\lambda>100\). Now \(J<5\), which gives \(H>4.2s\) and \(\lambda>150\).

At the least price we have \(H_a<21\) or \(45\). Indeed if \(H_a\) is at least the relevant threshold, \(J\ge H_a(\log H_a-3)/(1+\log H_a)+2+.367\) exceeds 2.5 or 9. This rules out \(\lambda_a\ge5\) or \(16\). Below these prices use the lower bound \(H_a-(2H_a-2-l)/\log H_a-l+.367\) with \(l\) the next threshold in the table. Both tests increase on the high ray. These estimates give \(s_a<S_{\max}\). For \(H_a\le10\) we have \(x_a<7\). Otherwise bound \((x_a-T)_+/H_a\) by the positive part of
\[
  \frac{2(H_a-1)/\log H_a-2-T}{H_a}.
\]
It increases on the relevant interval since \(2H/(\log H)^2<T+2\) there. The upper endpoint gives (6).

Put, as before,
\[
 q=1-\sum_M p_i,\quad \delta=\gamma_a+\sum_{J_0}\gamma_j-E,\quad
 e=\bar s-2-b,\quad v=\sum_M\gamma_i=b+e-\delta,\quad \pi_i=\gamma_i/v.
\]
We have \(v\ge b-(S_{\max}-2)(q-p_0)>0\). Let \(G=\mathbb E_\pi g,\ I=\sum_M p_i/x_i,\ D_1=\sum_M\gamma_i\ell(s_i)\), with \(g,\ell\) from the band comparison. Use the function \(T_a(s)\) of the [charge lemma](../low/charge.md). The same charge identity as in (1) of the preceding note gives the convenient weaker bound
\[
 \delta\le\sum_{J_0}p_i(x_i+T_a(s_i))+.16I+.02p_0 . \tag{7}
\]
The strengthened omitted-row bound used here is
\[
 p_i\left[x_i+T_a(s_i)+\frac{(x_i-T)_+}{\kappa c}-G(b-x_i)\right]< c
 \qquad(i\in J_0). \tag{8}
\]
Its scalar certificate is described at the end. First we explain the extra term.

## Charging the larger omitted multipliers

At the pressure of each retained row write \(D_t=(W_2-W_t)/(t-2)\) with its continuous value at two and \(\bar D=\mathbb E_\pi D_t\). The error satisfies
\[
 \mathcal E=P-W_2+b\bar D=-e\bar D+E(D_{s_0}-\bar D)+
          \sum_{j\in J_0\cup\{a\}}\gamma_j(\bar D-D_{s_j}).
\]
Since \(D_t\) is decreasing and \((t-2)D_t\) is increasing, for every omitted high
\[
 \gamma_j(\bar D-D_{s_j})\le p_j(x_j-T)_+\bar D.
\]
Let \(U_*=\sum_{J_0}p_j(x_j-T)_+\). Using balance \(p_a\le1/H_a\) and (6) gives
\[
 \mathcal E\le E_{\max}(1-\bar D)+E_{\max}\bar D+U_*\bar D
      =E_{\max}+U_*\bar D. \tag{9}
\]
For \(s\ge50\), use \(\rho_t=1-D_t\). Then
\[
 \rho_{S_{\max}}\le \frac{S_{\max}}{S_{\max}-2}
       \exp(-150/S_{\max})\le\rho_*
\]
where \(\rho_*=.000027\) or .0022. If \(1-\bar D\le\rho_*\), the term at \(a\) is at most \(\rho_*\) since \(\gamma_a<1\). If \(1-\bar D>\rho_*\), all the omitted multipliers have \(\rho_{s_j}\le\rho_*\), and their combined term is at most \((E+\delta)(\rho_*-(1-\bar D))\). In both cases
\[
 \mathcal E\le(1+E_{\max})\rho_*+(-\delta)_+ + U_*\bar D. \tag{10}
\]

Write \(Y_i=x_i^2/(c\Delta_i)\). The crucial estimate on the price-dependent averages \(\bar D_i\) is
\[
 \sum_M p_i Y_i\bar D_i \ \le\ \frac{1-q}{v}
     \sum_M \gamma_i\frac{x_i\lambda_i}{c\Delta_i}
 \ \le\ \frac1{\kappa c}. \tag{11}
\]
Indeed \(D_t\le\lambda/(t-2)\) for \(t>2\) since \(0\le W_t\le W_2\le\lambda\), so \(\bar D\le \lambda(1-q)/v\). For the last bound put \(z=H/s>1\). Then
\[
 \frac{x\lambda}{\Delta}\le
 \left(1-\frac2s\right)
 \frac{2z-\log(sz)-2/s}{z(z-1)}
 \le \frac{1-2/s}{z_*},
\]
where \(z_*=\log(sz_*)-1+2/s\) on \(z_*>1\). The latter fraction follows by differentiating in \(z\) and testing the unique maximum. We have \(z_*>\kappa (1-2/s)>1\), since \(\log(\kappa (s-2))>(1+\kappa )(1-2/s)\) at \(s=T+2\), with increasing difference thereafter.

On \(s\ge50\), \(Y_i\le1/(4.2\cdot3.2c)<1\), and multiplying by \((1+E_{\max})\rho_*\) gives at most \(\epsilon\). On \(s<50\), (9) uses the .24 in the band comparison. In the second range only there is an extra .01. It costs less than \(.8D_1\) overall. Indeed for \(12\le s<50,\lambda\ge3\), testing \(1.71s\) gives \(H>1.71s\) since \(3.42-\log(1.71s)<5/s\). Thus
\[
 Y_i\le \frac{.96^2}{1.71\cdot .71\cdot .099}<7.8,\qquad
 .01Y_i<.078<.8\cdot .1x_i/L\le .8x_i\ell(s_i).
\]
The indicator applies since \(b\ge130\) and \(x<48\).

Use the count identity from [short.md](short.md) and average the pair estimate on retained rows. Retain the fraction \(\eta=1\) of \(D_1\) in the first range and \(\eta=.2\) in the second. Dropping nonnegative square terms, (9)–(11) give
\[
 \eta D_1+e+Nc+G(bq-\delta+e)
 \le\delta+\epsilon+(-\delta)_+ + U_* /(\kappa c).
\]
The coefficient of \(G\) dominates \(\sum_{J_0}p_i(b-x_i)\). By (7), the positive part of \(\delta\) is at most the right hand side of (7) with each term \(T_a(s_i)\) replaced by a nonnegative upper bound. The certificate for (8) uses exactly such an upper bound. Hence
\[
 \eta D_1+e\le \epsilon+.16I+.02p_0 . \tag{12}
\]

In both ranges \(I\le 2/b+D_1\). For \(x\le25\), \(x^2\ell(s)\ge1.3-.00025x^2>1\). For \(25\le x\le b/2\), \(x^2\ell(s)\ge.1x^2/L>1\). Sum with weights \(p_i/x_i\), and use \(1/x\le2/b\) on the rest. In the second range \(p_0\le.32\), so (12) gives
\[
 .2D_1+e\le .0021+.32/130+.16D_1+.0064,
\]
contradicting \(e\ge\theta/L>.015\).

In the first range \(v\ge b-12(q-p_0)>79\). By Jensen with the positive-part square in the band loss, as in the preceding note,
\[
 q\le 1-A+\sqrt{D_1L/(.16v)}+12(q-p_0)/v .
\]
Thus \(p_0\le.145+\sqrt{1.6D_1}\le .19+10D_1\). Now (12) yields
\[
 D_1+e\le .000019+.32/91+.16D_1+.02(.19+10D_1),
\]
contradicting \(e\ge\theta/L>.0076\).

## Certificate of (8)

[extended.cpp](extended.cpp) uses the chord and line proof of [short.md](short.md) with the following table. Here \(b_0,\Lambda,c_0\) are lower bounds on \(b,\ b/(\log k+\rho),\ c\) within each band of relative step \(\rho\). The checks of [extended.py](extended.py) include the extra endpoints \(600,22027\) for the numerical comparisons alone. At either common endpoint of adjacent rows the bands inside either row can be used.

\[
 \begin{array}{c|rrrrrr}
 k & b_0 & \Lambda & c_0 & r_1 & g_2 & p_{\max} \\\hline
 601\ldots700&91&14.2&.149&1.315&.050&.32\\
 700\ldots900&104&15.8&.143&1.210&.104&.32\\
 901\ldots1600&130&19&.134&1.210&.104&.32\\
 1600\ldots4000&214&28.7&.120&1.140&.122&.23\\
 4000\ldots22026&480&57&.099&1.090&.123&.14
 \end{array}
\]

Set \(R=r_1 b\) and \(d_0=\sum_{\rm high}p_i\min(1,x_i/R)\). The knot minorant from the preceding proof applies with the initial knot replaced by \(r_1\) and second value replaced by \(g_2\). The remaining knots and values are unchanged. Each knot comparison is checked in the rational script. Since every omitted high has \(x_i<R\) and \(\sum_{\rm high}\gamma_i\ge b\), the lower bound \(d_0\ge\mathbb E_\pi\min(1/r_1,b/y)\) still holds. Thus the same vertex test in **audit** certifies the lines \(d_0\ge a'-j'bG/\Lambda\).

For every additional omitted high at price \(\lambda\), use the nonnegative majorant
\[
 T_a(s_i)\le\min(.235,.16/x_i,\lambda+\sqrt\lambda).
\]
The last entry follows from \(d\le1\) in the formula \(T_a=W+d z\) of the charge lemma, \(W\le\lambda_a,\ z\le\sqrt{\lambda_a}\) on \(s_i>2\), and \(\lambda_a\le\lambda\). Adding \(x_i\) gives an increasing function of \(x_i\). On that branch we have \(H<64\), either by \(s>(H-1/H)/\log H\) for \(s\le12\), or by \(\lambda<3,\ s\le24\) in the high equation. The price is below 64. For \(H-1\le1/32\) the bound \(\lambda\le(H-1)^2/3\) gives \(x_i+\lambda+\sqrt\lambda<.06\). For larger \(H-1\) and \(\lambda\le2^{-18}\) the bound from the preceding note is below .029. In both cases \(x_i<T\).

The chord estimates for \(P,P'\) in the preceding note still hold. We extend use of the derivative chord to all \(0<\lambda\le8\). For this assertion put \(w=-\log U(\lambda,t)\). The function \(z_t\) first has nonpositive and then nonnegative second derivative on \(t\ge2\), allowing one of the pieces to be empty. Indeed
\[
 z_t''=\frac{Uw[(2-w)t-4U]}{(t-2U)^3}.
\]
The bracket is negative for \(w\ge2\), and nonnegative for \(w\le1.55\) by concavity of \(2-w-2\exp(-w)\) as in the endpoint proof. In the intermediate region \(w\) decreases with \(t\), and the bracket increases since its derivative is \(2-w-(t-4U)w'>0\). At \(t=2\), \(w\le5\), and
\[
 -z'_2=\frac{w}{2(\exp(w)-1)}
 \ge\frac{5}{2(\exp(5)-1)}>\frac1R.
\]
Thus at 2 the curve falls faster than the line from \(z_2\) to \(\lambda/R\) at \(2+R\). It ends at or below this line since \(z_{2+R}\le\lambda/R\). Subtracting the line, the difference decreases on the initial concave piece, then reaches its maximum on the convex piece at one of its endpoints. This proves the chord bound.

On \(0<s_0<2\) the pressure and deficit corrections are bounded as in the preceding note with (2) or (4). For the origin use \(p_0(W_{s_0}-W_2)\le E\le.17\) in the first range and \(.25\) in the second, and \(p_0(z_{s_0}-z_2)\le .08(1-z_2)\). The origin can occur only above price .718. At all multipliers the pressure correction is at most \(E_{\max}\).

The remaining tests are on \(1/32\le H-1\le63,\ 2^{-18}\le\lambda\le64\), with a cut at price 3. For the upper endpoint of \(x_i\) one may use \(X_{\max}\) below price 3 and \(T\) above it. For the quadratic in the variable \(bG\) use the larger surcharge \((x_i-T)_+/(\kappa c_0)\), and test against \(c_0\). The domain \(0\le bG\le112\) suffices since the first factor in the product is nonpositive above 112 by the bounds on \(x_i,b,c\). The square root proposal in the price majorant is explicitly checked by squaring. All decisive operations are directed as in [additional.cpp](additional.cpp). The five runs closed on \(1664,656,1353,488,304\) boxes respectively.

## Replay

Run from this directory with Python 3, C++17, MPFR and GMP installed.

~~~sh
set -eu
python3 -B extended.py
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check"; rmdir "$tmp"' EXIT
c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
    extended.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
"$tmp/check"
~~~

