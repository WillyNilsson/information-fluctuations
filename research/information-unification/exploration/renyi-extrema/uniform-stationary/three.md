# Necessary inequalities for three ordered contacts

This note concerns a maximizing basis of the unlimited-output cone with all row multipliers at least two, as in the [contact proposition](../uniform-input/contacts.md). It gives restrictions on every such basis, without proving global optimality of the conjectured symmetric laws. Assume \(d\ge3\), positive probabilities \(p_i\), and \(d\) independent ordinary columns of positive scales \(a_i\), indexed by the unique rows where they are high. Write \(V=\sum p_i s_i\) and \(\varphi(r)=r\log r-r+1\).

At a row multiplier \(s\ge2\) and price \(l>0\), let \(H>1>U>0\) solve \(2(r-1)-s\log r=l\). Write
\[
 x=H-1,\quad z=1-U,\quad X=x+z,\quad A=H+U-s,\quad
 W=z^2-s\varphi(U)+lz,\quad G=lx-x^2+s\varphi(H).
\]
Then \(\Delta=G+W=XA\), \(\partial_l\Delta=X\), \(\partial_l W=z\), and
\[
 \partial_s\Delta=\varphi(H)-\varphi(U)=X L,\qquad
 L=\log H-1+2U/s>0.
\]
Indeed \(A,\Delta\) and their \(s\)-derivatives are positive by [the ordering proof](../uniform-input/exceptional.md#5-ordering-of-the-strong-contacts). Sort by increasing \(s_i\), then by increasing owner price \(l_i\). The prices are nondecreasing and the masses nonincreasing by that proof. Use \(W_i(l)=W(s_i,l)\), similarly for the other functions. A value with both indices suppressed is evaluated where indicated.

## Pressure and mass

The pressure inequalities and their tangencies are
\[
 P(l)=\sum p_j W_j(l)\le p_i\Delta_i(l),\qquad
 P(l_i)=p_i\Delta_i(l_i),\qquad P'(l_i)=p_i X_i(l_i).
\]
Thus at every \(l>0\), \(\sum W_j(l)/\Delta_j(l)\le1\). At an owner price \(l=l_i\) there is a second family
\[
 \sum_j\frac{z_j}{\Delta_j}\le\frac1{A_i},\qquad
 \sum_{j\ne i}\frac{W_j-cz_j}{\Delta_j}
 \le\frac{G_i-cx_i}{\Delta_i}
 \quad\text{if }c\le\min_{j\ne i}W_j/z_j.                    \tag{1}
\]
Indeed \(p_j\ge P(l)/\Delta_j(l)\), and \(\sum_{j\ne i} p_j(W_j-c z_j)=p_i(G_i-c x_i)\). The last inequality reverses when \(c\ge\max_{j\ne i}W_j/z_j\). One always has \(W_j>lz_j/2\), since \(z_j(0)=0\), \(W_j'=z_j\) and \(z'_j=U_j/(s_j-2U_j)\) decreases strictly. Thus \(c=l/2\) is admissible. In particular with \(l=l_1\) one may retain just terms \(j=2,3\) on the left of the second inequality, or just \(j=1,2,3\) on the left of the first.

Another cut at \(l_i\) is \(P''(l_i)\le p_i\Delta_i''(l_i)\) by the minimum test. For a method using upper bounds on \(p_i\) from weighted kernels, one may replace \(W_j(l_i)/\Delta_i(l_i)\) by any affine combination of itself and \(z_j(l_i)/X_i(l_i)\), with the same coefficients for every partner \(j\). One may also add any nonnegative multiple of
\(W_j(l_i)/\Delta_i(l_i)-W_j''(l_i)/\Delta_i''(l_i)\) or of
\(W_j(l_i)/\Delta_i(l_i)-W_j(v)/\Delta_i(v)\), \(v>0\).
These operations preserve or increase the average under the actual \(p\).

## The first two multipliers

At fixed \(l\), \(B(s)=W/z\) decreases strictly with \(s\) and \(C(s)=G/x\) increases strictly. To see the first assertion, write \(v=-\log(1-z)\) and \(b(z)=1/z-1/v\). Then \(B=lb(z)+z(2b(z)-1)\), and \(b\) increases from \(1/2\) by \(2\sinh(v/2)>v\). The low deficit \(z\) decreases with \(s\). For the second, \(C=x-(s-2)-l/x\), so with \(Z=\log H\),
\[
 (2H-s) C_s=H[Z\coth(Z/2)-2]+s[1-HZ^2/x^2]>0.
\]
At the first price \(l_1\), \(C(s_1)\) is a weighted mean of \(B(s_j)\), \(j\ge2\), with weights \(p_j z_j\). Hence
\[
 B(s_1)\ge B(s_2)\ge C(s_1)\ge C(2).                       \tag{2}
\]
Also \(A_1=(z_1B(s_1)+x_1 C(s_1))/X_1\le B(s_1)\), so \(l_1\ge x_1 z_1\). This last inequality is equivalent to \(H_1 U_1\le1\). Indeed substitute \(s_1=2X_1/\log(H_1/U_1)\) to obtain
\[
 \log H_1\,\coth(\log H_1/2)
 \le(-\log U_1)\coth((-\log U_1)/2),
\]
and the displayed scalar function increases strictly. Since \(H,U\) both increase with \(s\), the boundary \(H=e^v=1/U\) gives, with \(2(\cosh v-1)=l_1\),
\[
 2\le s_1\le2\sinh(v)/v\le2+l_1/3
\]
by the positive series. An optional strengthening of (2) uses the third multiplier. At \(l=l_1\) it gives
\[
 x_1(C(s_1)-B(s_3))\le z_2(B(s_2)-B(s_3))
 \frac{\Delta_1(l_2)}{\Delta_2(l_2)} ,
\]
since \(p_2/p_1\le\Delta_1(l_2)/\Delta_2(l_2)\).

## Tangents along the row multiplier

Set \(\sigma=s_1\) and
\[
 Q(r)=r-V+\sum_i a_i W(r,l_i),\qquad K(s,l)=A/L.
\]
At row \(i\), stationarity of the masses and unit row cost give
\[
 Q(s_i)=a_i\Delta_i(l_i),\qquad Q'(s_i)=a_i X_i(l_i)L_i(l_i).
\]
Here the first formula follows by subtracting \(s_i\) times the unit cost from the priced equality on that row. Since \(W_s=-\varphi(U)\) and \(W_{ss}=U\log^2 U/(s-2U)>0\), \(Q\) is strictly convex, increasing and positive on \([\sigma,\infty)\). In particular
\[
 J_i=K(s_i,l_i)-(s_i-\sigma)
\]
decreases strictly whenever \(s_i\) increases, by differentiating \(Q/Q'-(r-\sigma)\).

Here is a quantitative version requiring only two or three columns. At \(r=s_j\) put
\[
 C_i=\varphi(U(\sigma,l_i))-\varphi(U(r,l_i)),\quad
 D_i=W(\sigma,l_i)-W(r,l_i)-(r-\sigma)\varphi(U(r,l_i)).
\]
Both are nonnegative by convexity. Integrating \(Q''\) once, and once with weight \(t-\sigma\), gives
\[
 1-\frac{J_j}{K(\sigma,l_1)}
   =\sum_i \frac{a_i}{Q(\sigma)}(D_i+J_j C_i).
\]
If \(J_j\ge0\), for any subset \(I\) of columns this implies
\[
 J_j\le
 \frac{1-\sum_{i\in I}b_i D_i}
      {1/K(\sigma,l_1)+\sum_{i\in I}b_i C_i},\qquad
 b_i=\frac{1+(s_i-\sigma)/K(\sigma,l_1)}{\Delta_i(l_i)} .   \tag{3}
\]
Indeed \(a_i/Q(\sigma)\ge b_i\) by the tangent bound on \(Q\). Taking just \(I=\{1\}\) simplifies this to
\[
 J_j\le\frac{G(\sigma,l_1)+W(r,l_1)+(r-\sigma)\varphi(U(r,l_1))}
                  {\varphi(H(\sigma,l_1))-\varphi(U(r,l_1))}.
\]

A complementary bound uses the mass of the first two rows. At price \(l_1\), balance gives
\[
 \frac{p_1+p_2}{1-p_1-p_2}
 \le R:=\frac{(1+q) z_3(l_1)}{x_1(l_1)-q z_2(l_1)},\qquad
 q=\Delta_1(l_2)/\Delta_2(l_2)\le1 .
\]
The denominator is positive since \(x_1>z_1\ge z_2\), by \(H_1+U_1>s_1\ge2\). At price \(l_3\) the corresponding necessary inequality is
\[
 A_3(l_3)\le
 \frac{R W_1(l_3)+ W_3(l_3)}{R z_1(l_3)+z_3(l_3)}.         \tag{4}
\]
Care is needed here. Although \(B(s)\) decreases, the deficits on rows \(j>3\) can be smaller than \(z_3(l_3)\). To prove (4), use the same balance at the first price together with
\[
 \frac{z_j(l_3)}{z_j(l_1)}\ge\frac{z_3(l_3)}{z_3(l_1)}
 \qquad (j\ge3).
\]
Indeed \(\partial_l\log z=U/[z(s-2U)]\) increases with \(s\). Its reciprocal is
\(s(e^v-1)-2(1-e^{-v})\), where \(v=-\log U\). At fixed \(l\) substitute \(s=(l+2z)/v\). The reciprocal becomes
\(l(e^v-1)/v+2z[(e^v-1)/v-1]\), increasing with \(v\), which decreases with \(s\).
Therefore
\[
 \sum_{j\ge3}p_j z_j(l_3)
 \ge p_1[x_1(l_1)-qz_2(l_1)]\,z_3(l_3)/z_3(l_1).
\]
Bound the weighted mean \(P(l_3)/P'(l_3)\) of the \(B(s_j)\)'s by using \(B(s_1)\) on the first two rows, \(B(s_3)\) on the rest, and the resulting upper bound \(R z_1(l_3)/z_3(l_3)\) on the odds of the first group. This proves (4).

The bounds (1)–(4) are necessary tests. No numerical exclusion or classification of asymmetric bases is asserted here.

