# A negative shifted multiplier in the 424-column case

**Result.** In a reduced saturated optimizer at \(d=425\) with no all-low row, every pair involving a negative shifted multiplier passes the counting comparison strictly if its positive partners meet two scalar bounds below. The estimates are uniform in the magnitude and mass of the negative multiplier. The positive-pair comparison remains a separate requirement. This note uses the compatible prices in [interiority.tex](all-d/interiority.tex) and the notation of [counting.tex](unequal/counting.tex).

## Structure and an additional contact constraint

All columns are nonconstant, each has a high, and each row has at most one high. A negative shifted multiplier can occur only in a repeated column, since [the column price argument](all-d/exact-large.tex) requires some positive shifted multiplier in each column. Thus there are exactly 425 rows and one repeated column. Let its price be \(\lambda\), scale \(a\), smaller high \(X\) at \(s=-w<0\), and larger high \(Y\) at \(s_Y>0\). The high equation gives
\[
 \lambda=2(X-1)+w\log X=2(Y-1)-s_Y\log Y.
\]
Every other ratio on the \(X\) row is zero. We have \(X\ge e\). If \(1<X<e\), switching to the equal-cost low \(R>0\) would give a tested row and force \(\lambda\le X+R-2<2(X-1)\). We allow \(X=e\), for which the switched row could be the isolated origin. Consequently \(\sum a_j\le1\) and every high is at least \(e\) by saturation. Switching any of the zeros to \(e\) gives the other prices \(\mu_j\ge e-2>.718\).

Let \(U_j=U(\mu_j,s_Y)>0\) be the other ratios on the \(Y\) row. Comparing the priced squared deviations of the two supported rows gives
\[
 a(Y-X)(Y-X-w\log X)
    =\sum_{j\ne i} a_j U_j(\mu_j+2-U_j)>0.
\]
In particular \(w<(Y-X)/\log X\) and \(s_Y>(Y-X)/\log Y\). This estimate alone does not give a dimension-independent bound on \(p_X w\).

## A column coefficient and a row coefficient

Write \(B=B_{424}\) and \(c=B/424\). Use \(W(\lambda,t)\) for the low maximum as in the counting proof and \(z(\lambda,t)=W_\lambda=1-U(\lambda,t)\). The two identities in Section 2 of that proof can be added with any coefficient \(j\ge0\) fixed **per column**. Thus with \(P=\mathbb E W\) and \(P'=\mathbb E z\) at the column price,
\[
 T_i=\frac{c(H_i-u_i)(H_i+u_i-s_i+j)}{P+jP'},
 \qquad \mathbb E T=B.
\]
Use the same \(j\) on both occurrences of a repeated high. For the other columns it can be chosen independently. The limiting choice \(j=\infty\) means use only the derivative identity.

For a high row let \(f,\alpha\) be two coefficients selected **per row**, and put
\[
 D=c(H-u)(H+u-s+j),\quad
 R_s(t)=2f-s+\alpha(B-t)
    -\frac{f^2}{D}\big[W(\lambda,t)+j z(\lambda,t)\big].
\]
The labels on \(R\) include the row parameters even when two rows have the same multiplier. The square inequality gives \(B\ge\bar s+\mathbb E_{i,k}R_{s_i}(s_k)+(\mathbb E\alpha)(\bar s-B)\). Thus if \(\mathbb E\alpha>-1\), nonnegative pair sums everywhere and a strictly positive pair sum on one positive-mass pair contradict \(\bar s\ge B\).

## Two sufficient partner bounds

On the negative row take \(f=.47\) and \(\alpha=.13\), with whatever \(j\) is used on the \(Y\) row. On every positive row of shifted multiplier \(t\), it suffices to have
\[
 \frac{f_t^2}{D_t}\le .9+\alpha_t,\qquad
 R_t(0)\ge -.13(B-t)-
 \begin{cases}.13,&t<12,\\ .65,&t\ge12.\end{cases}
\]
Indeed \(W(\mu,-w)=W(\mu,0)+w\) and \(z(\mu,-w)=1=z(\mu,0)\), so \(R_t(-w)\ge R_t(0)-.9w\).

To estimate the opposite direction set \(Z=\log X\), \(r=X+w+j\), \(J=W(\lambda,t)+jz(\lambda,t)\), and let \(w\) vary from zero at fixed \(X,j,t\). Here \(\lambda=2(X-1)+wZ\). Since \(W\ge \lambda z/2\) by concavity of \(z\) in price and \(W(0+,t)\ge0\), and
\[
 0\le z_\lambda\le1/(e\lambda),
\]
we have
\[
 \frac{d}{dw}\frac{J}{Xr}
 =\frac{Z(z+jz_\lambda)-J/r}{Xr}
 \le
 \frac{X+w}{r}\,
 \frac{z[Z-\min(1-1/X,Z/2,1)]}{X(X+w)}
 +\frac j r\frac{Z}{Xe\lambda}.
\]
The derivative bound for \(t>0\) follows from \(z_\lambda=U/(t-2U)\) and, with \(v=-\log U\), \(t-2U\ge\lambda/v\) and \(v e^{-v}\le1/e\). For \(t=0\) the derivative is zero. The ratio \((\lambda/2+j)/r\) is the weighted average of \(1-1/X,Z/2,1\) with weights proportional to \(X,w,j\), so the minimum of those three numbers is a lower bound.

The two terms after their weights are bounded above by \(1/(2e^2)\). For the first use
\[
 \max\left(\frac{Z-1+1/X}{X^2},\frac{Z}{2X^2}\right)\le\frac{1}{2e^2}.
\]
Both functions decrease from \(e\), since \(3-2Z-3/X<0\) there and thereafter. For the second use \(Z/X\le1/e\) and \(\lambda\ge2(e-1)\). Hence the derivative of \((.47)^2 J/(cXr)\) is less than .091. The residual \(R_{-w}(t)\) increases at rate greater than .909.

At \(w=0\), \(J/(Xr)\) is a convex combination of \(W/X^2\) and \(z/X\). Both are at most \((2e-1)/e^2\) by \(W\le\lambda+1\) and \(z\le1\). If \(t\ge12\) they are both at most \(2/(t-2)\) by \(z\le\lambda/(t-2)\) and integration from zero. Using \(c>69.94/424\) and \(e>2.718\) gives
\[
 R_{-w}(t)\ge .13(B-t)+.909w+
 \begin{cases}.135,&0\le t<12,\\ .67,&t\ge12.\end{cases}
\]
Together with the partner bounds this proves strict positivity. For the negative row paired with itself,
\[
 \frac{W(\lambda,-w)+jz(\lambda,-w)}{Xr}
 =\frac{2X-1+w(1+Z)+j}{X(X+w+j)}
 \le\frac{1+Z}{X}\le\frac2e.
\]
Its residual is therefore positive as well.

## Choices to test on the positive rows

Here is a possible way to enforce both partner bounds. Begin with a base \(\alpha_0>-.9\), \(f\ge0\), and \(A=H+u-t\). Choose
\[
 j=\max\{0,f^2/[c(H-u)(.9+\alpha_0)]-A\},
\quad
 \alpha=\max\left\{\alpha_0,\frac{f^2(\mu+1+j)/D-(2f-t)-K}{B}\right\},
\]
where \(K=.13(B-t)+.13\) below 12 and \(K=.13(B-t)+.65\) elsewhere. The first choice enforces the derivative bound and the second enforces the intercept. In a repeated column these choices are made on the positive row, with its \(j\) carried to the negative row.

For exploratory samples I used \(\alpha_0=.13\) below \(8\), and \(d_*-\beta(t)(t-B)\) otherwise with the constants in [counting.tex](unequal/counting.tex). I used \(f=.63t+.47\) below 7, \(f=.75t+.30\) from 7 to 12, and \(f=t\) thereafter. For \(\mu<3,\ t<8\) I used \(f=.55t+.4\). For \(t<30\) and initial \(f^2>(.9+\alpha_0)c(H-u)A\), I first lowered \(f\) to \(\min(f,.72t+.3)\). A finite floating-point sample found no negative positive-row pair sums for these choices. This last observation needs a rigorous interval check before it can establish the remaining positive-pair hypothesis.
