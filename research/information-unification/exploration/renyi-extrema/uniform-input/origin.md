# Consequences of an exceptional origin in a full ordinary basis

Suppose \(\sigma=s_0\le0\) in the maximizing full independent ordinary basis of [the exceptional-row note](exceptional.md). Let \(h=2-\sigma\ge2\), \(w=h-1\), \(x_i=s_i-2>0\) for ordinary indices, \(I=\sum_{i>0} p_i/x_i\), and \(V=\sum p_i s_i\).

**Result.** Each ordinary row has \(s_i>e\). Choose its largest entry \(H\), which is necessarily a strong high with \(H>s_i\). If any of its strong highs has positive price, this choice has positive price. For a selected high of price \(-c\le0\), writing \(s=s_i, x=x_i, r=H-1\), one has
\[
\begin{gathered}
 4.92<s<H\le s+h-2,\qquad
 \varphi(s/2)<h-1,\qquad
 0\le c<\min\{2(h-1),s\log s-2s+2\},                       \tag{1}\\
 p_i r\le p_0,\qquad
 p_i\left[r(r-x)+c+cr/2\right]\le p_0(h-1-c/2),\qquad
 p_0>x I.                                                     \tag{2}
\end{gathered}
\]
In particular a missing positive-price owner must have \(p_i x_i<p_0\). For \(V\le70\) one also has \(h>2.12\) whenever a positive-price owner is missing. This note gives a necessary-condition reduction rather than an exclusion of all negative prices.

## The row identities

By Section 1 of the exceptional-row note, row 0 is zero in every column, so the positive scales \(a_j\) sum to one. The unit cost and common row value (3) there give
\[
 \sum_j a_j r_{ij}(\log r_{ij}-1)=0,\qquad
 \sum_j a_j r_{ij}(r_{ij}-s_i)=0.
\]
Indeed subtract row 0 from row \(i\) in that common value to get
\(\sum a_j r_{ij}(r_{ij}-2-\lambda_j)=0\), and use the stationary equation. Let \(b_i=\sum a_j r_{ij}>0\) and \(\mu_j=a_j r_{ij}/b_i\). Then
\[
 E_\mu\log r_i=1,\qquad E_\mu r_i=s_i,\qquad E_\mu\lambda=x_i.
\]
Jensen gives \(s_i\ge e\), and equality would force all entries on this row to be \(e\). Such a row would be the strong owner in every column, impossible since the other ordinary rows must have strong highs too. Hence the largest entry is strictly above \(s_i>e\), and prices increase strictly on the strong branch. Other useful identities are
\[
 V=1+\sum a_j\lambda_j,\qquad \sum_{i>0}p_i b_i=1,\qquad
 V-1=\sum_{i>0}p_i b_i x_i .
\]
The Hessian at one gives \(p_0\ge hI\). Also \(b_i\le e\) by Jensen applied to the first cost identity. Thus \(1\le e I(V-1)\) by Cauchy, and
\(h\le(e-1)(V-1)\) by \(p_0\le1-1/e\) from [the cone note](../uniform-cone/quadratic.md).

## Bounds at a nonpositive owner

Suppose \(H>s\) has price \(-c\le0\). The high branch is strictly increasing, so \(2(s-1)-s\log s<-c\le0\). This forces \(s>4.92\) by testing there and monotonicity on \([e,\infty)\). All other ordinary entries are at least one, proving \(p_i r\le p_0\).

Let \(H(c)\) be the larger root at price \(-c\), with \(r(c)=H(c)-1\), \(r_*=r(0)\). Define
\[
 G(c)=r(c)(r(c)-x)+c,\qquad D(c)=G(c)+c r(c)/2,\quad
 G_*=r_*(r_*-x).
\]
Then
\[
                 p_i G_*\ge p_0w,\qquad
                 p_i D(c)\le p_0(w-c/2).                      \tag{3}
\]
For the first inequality test the column with row 0 zero, other ordinary rows one and row \(i\) raised to balance. Its unpriced value is at least \(-G_*\) on row \(i\) by the minimum on \([1,\infty)\). For the second, apply (2) of the exceptional-row note at every positive entry. At row 0 the left side there is \(w-c/2\), at the high it is \(-D(c)\), and all other contributions are nonpositive. This proves \(c<2w\) since \(D(c)>0\).

For \(c>0\), \(G'=-r\) implies
\[
 w\ge\frac{cG_*}{2(G_*-D(c))}
 \ge\frac{r_*(r_*-x)}{2r_*-r(c)}
 \ge r(c)-x.
\]
The second step bounds the integral of \(r\) on \([0,c]\) by \(c r_*\). The last follows by expansion using \(r(c)\le r_*\). For \(c=0\), balance and (3) directly give \(w=r_*-x\). This proves \(H\le s+h-2\). Also \(H>s\) implies \(|r'(u)|<1\) for \(0\le u\le c\), so the useful zero-price estimate \(p_i(G_*-c^2/2)\le p_0 w\) follows by integrating and using (3) and balance.

If \(\varphi(s/2)\ge w\), then \(D(c)\) is defined throughout \([0,2w]\). It is concave by Section 4 of the exceptional-row note, and remains positive at the endpoint. Thus \(D(c)/G_*>1-c/(2w)\) for \(0<c<2w\), impossible by (3). For \(c=0\), \(r_*-x>\varphi(s/2)\) at the present \(s>4.92\). One quick proof sets \(t=s/2\) and uses \(H(0)>t(1+\log t)\), equivalent by the root test to \(\log(1+\log t)>1-1/t\). The latter holds at \(t=2.46\) and increases in difference thereafter. This gives the strict cost bound in (1).

Finally, at this column the Hessian on the mean hyperplane is nonpositive. With the exceptional zero held fixed, the high curvature is \(2-s/H>1\), the others strictly negative with absolute values \(s_j/U_j-2\) at weak entries \(U_j\ge1\). Minimizing the quadratic loss on those other entries under the balancing linear constraint gives
\[
    \sum_{j\ne0,i}p_j/x_j\le \sum_{j\ne0,i}\frac{p_j}{s_j/U_j-2}
       \le \frac{p_i}{2-s/H}<p_i.
\]
Consequently \(x I<(1+x)p_i<r p_i\le p_0\), as claimed.

## A uniform distance from zero for a missing owner

Take the largest \(H\) on an ordinary row without a positive-price strong high. At every positive price this row is low, with \(\lambda U\le -sU\log U\le s/e\). Thus \(b_i x_i=\sum a_j r_{ij}\lambda_j\le s/e\). For \(B=\{j:r_{ij}\le s/2\}\) we have
\(a(B)\ge1-2b_i/s\ge1-2/(ex)\).

Put \(T_j=H/r_{ij}\ge1\), \(\delta=H-s>0\), and let \(\rho\) use weights \(\mu_j(H-r_{ij})/\delta\). Then
\[
 \frac{H(\log H-1)}\delta
    =E_\rho\frac{\log T}{1-1/T}
    \le 1+E_\rho\log T\le1+E_{a\mid B}\log T .
\]
In the last inequality first condition \(\rho\) on \(B\), which contains the largest values of \(T\) and has positive \(\rho\) mass. There the density with respect to \(a\) is proportional to \(r_{ij}(H-r_{ij})\), increasing in \(r_{ij}\) and hence negatively correlated with \(\log T\). As \(E_a\log T=\log H+(V+1-2b_i)/s\), it follows that
\[
 h-2\ge\delta\ge
 \frac{H(\log H-1)}{1+[\log H+(V+1)/s]/(1-2/(ex))}.
\]
This last bound increases in \(H\) and \(s\) separately. At \(H=s=4.92\), \(V=70\) it exceeds .12, proving the stated restriction. The argument allows a second strong high in the same row.
