# Nonpositive strong highs must be part of a mixed-price repetition

Use the full ordinary basis of [the exceptional-row note](exceptional.md). All input masses and all \(d\) basis scales are positive. Assume \(0\le\sigma=s_0<2\), and no quadratic is selected.

**Proposition.** If the basis contains a nonpositive-price strong high on an ordinary row, there is exactly one such column. Its owner is a minimum of the ordinary multipliers. It must own a second column of strictly positive price, and all other ordinary rows have a single strictly positive-price strong high each. Row 0 has no high.

Thus a nonpositive strong high is impossible in particular if there is an extra weak-only column, an exceptional high column, or simply no repeated ordinary owner. This argument permits an ordinary contact with every ordinary entry on the weak branch. Such a column can only be the extra column.

## 1. Row comparison required at an owner

Call a column strong if some ordinary entry exceeds half its row multiplier. Use the identities from Sections 1 and 5 of the exceptional-row note. Every ordinary row needs a strong column with that row as owner. In any column of price \(\lambda\), set
\[
 f_i(v)=(v-1)^2-\lambda(v-1)-s_i\varphi(v).
\]
Every ordinary row \(i\) must have some strong column of its own with
\[
                  f_i(H)< f_i(U),                           \tag{1}
\]
where \(U\) is the actual row-0 entry in this column. Indeed in every column which it does not own it strictly beats row 0 in this comparison. The proof in Section 1 applies unchanged, with the strict inequality in at least one such column since \(d\ge3\). The row sums agree.

Suppose there is a nonpositive strong column. By the ordering result the minimum ordinary multiplier \(s\) then has a nonpositive strong column. We will prove that at this minimum, (1) is impossible at a nonpositive strong column. Thus its owner also needs a positive strong column. There is only one extra column. A nonpositive strong column at a strictly larger multiplier is impossible by ordering, and another nonpositive strong column at the same multiplier would also need a distinct second column. This proves the proposition once the claimed exclusion is established.

## 2. Bound on the high multiplier

Let \(s=2t>2,\ \sigma=2u,\ \lambda=-c\le0\) and take a strong high \(H>t\). Write \(U\) for the exceptional entry. If \(u>0\), we have \(U<u\), and the exceptional-row note proves \(\varphi(t)<\varphi(u)\). When \(u=0\), we have \(U=0\) and the analogous bound \(t<e\). In fact (4) and (5) there hold with \(D_-(c)=1-c/2, W=1\), so \(c<2\). At \(t=e\), \(D_+(c)\) is strictly concave, with \(D_+(2)>0\), hence \(D_+(c)/G>1-c/2\) for \(0<c\le2\). The same holds for \(t>e\) by the monotonicity at the end of Section 4 there. For \(c=0\), (7) would require \(H(0)+1-2t=1\), whereas \(H(0)>2t\) for \(t\ge e\) by testing at \(2t\).

Use the high equation to rewrite (1) as
\[
 s<J(H,U):=\frac{(H-U)^2}{H-U-U\log(H/U)}.                 \tag{2}
\]
Use the continuous value \(J(H,0)=H\). This function increases in both variables by its reciprocal integral
\[
  1/J=\int_0^1 \frac{1-v}{H-v(H-U)}\,dv .
\]
At fixed \(t,u\), it decreases as \(c\) increases on the indicated roots. For \(u=0\) this is immediate. Otherwise
\[
 \frac{U'}{-H'}=\frac{U(H-t)}{H(u-U)}<\sqrt{U/H}
           <\frac{J_H}{J_U}.
\]
Indeed
\[
 \frac{(H-t)^2}H < 2\varphi(t)-c
       <2\varphi(u)-c < \frac{(u-U)^2}U,
\]
using \((r-1)^2/r < 2(r-1-\log r)\) above one with its reverse below one. For the other derivative comparison put \(U/H=e^{-2v}\). Direct differentiation reduces it to
\(\sinh(2v)-2v>2(v\cosh v-\sinh v)\),
which follows from \(2^{2n+1}>4n\) for \(n\ge1\).

We claim (2) requires \(t>2.4\). It suffices to check at \(c=0\) and at the matched choice \(\varphi(t)=\varphi(u)\), since increasing \(u\) increases the low root. For \(a=t-1\le.1\), writing \(b=1-u\), we have \(b>.9a\) since otherwise
\(
 \varphi(u)\le b^2/(2u)<a^2/(2t)\le\varphi(t).
\)
At zero price, \(H\le t^2\le1+2.1a\) by the geometric versus logarithmic mean inequality. Also \(U\le1-1.6a\), since at \(y=1.6a\) we have
\(y/[-\log(1-y)]\ge 1-y/(2-y)>1-.9a\)
by the log series. Hence \(J\le(4H+2U)/3<2t\) by the reciprocal integral.

For \(1.1\le t\le2.4\) run [low-check.py](low-check.py) using Python 3. It proves \(J<2t\) on 25 closed rational intervals. Roots at zero price increase with their parameter. On each interval the code upper-bounds \(H\) at the upper endpoint and \(u\), then \(U\), at the lower endpoint. Native values only propose rational endpoints verified by directed residual signs. Every logarithm is reduced by powers of two to \([1,2]\), where nine terms of the positive atanh series leave a remainder at most \(18/(8\cdot19\cdot3^{19})\). This proves the claim.

## 3. Final contradiction

Now \(2.4<t<e\) gives \(u<.09\) by \(\varphi(2.4)>\varphi(.09)\). We must have \(c<.5\). In fact at \(c=.5\), \(U<.001\) by testing the low equation, and \(H<s-.01\) by testing the high equation there. Its residual
\(2(s-.01-1)+.5-s\log(s-.01)\)
is decreasing and positive through \(s=5.44\). For \(2.4<H<6,\ 0\le U\le.001\), we have \(J-H<.01\) by the formula in (2), using \(U\log(H/U)\le .001\log 6000\). Thus (2) fails there and at all larger \(c\).

For the remaining \(0\le c<.5\) the same low test gives \(0\le U<.001\). Every other ordinary entry is weak, of the form \(1+y_j\), with \(0\le y_j<.25\) since \(s_j\ge s>4.8\) and \(4.8\log(1.25)-.5>.5\). Put \(x_j=s_j-2\). The weak entry satisfies
\[
 c=s_j\log(1+y_j)-2y_j\ge (11/14)x_j y_j.
\]
Here use \(s_j/x_j\le12/7\) and \(\log(1+y)\ge y-y^2/2\). Its priced value \(W_j=f_j(1+y_j)\) is at most \(c y_j/2\), since it is the integral from zero to \(c\) of the convex function \(y_j(c)\), which vanishes at zero. Consequently
\[
 \sum_{j\ne 0,i}p_j(y_j+W_j)
 \le \frac{35}{22} c \sum_{j\ne0,i}p_j/x_j
 \le \frac{35}{22}\frac{p_0c}{2-\sigma}
 \le p_0 c
\]
by the second-order condition at one.

The high has priced value \(-c-(H-1)(H+1-s)\) and the exceptional entry has priced value \(-c+(1-U)(1-\sigma+U)\). Use their weighted equality together with balance to get
\[
 p_i(H-1)(H-s)=p_0[(U-\sigma)(1-U)-c]-p_i c
                +\sum_{j\ne0,i}p_j(y_j+W_j).
\]
Since \(p_i(H-1)\le p_0(1-U)\), this implies \(s-H\ge\sigma-U\). At \(\sigma=0\) this contradicts (2). For \(0<\sigma<.18\), the low equation gives
\[
 U\le e^{-1.49/\sigma}<\sigma^2/100.
\]
The latter inequality follows by testing .18 and differentiating the ratio. Also \(H<6\) by the zero-price equation at \(t=e\). Thus \(\log(H/U)<2+2/\sigma\) and
\(
 J-H<2U(2+2/\sigma)<\sigma-U
\)
by the same formula as above. This again contradicts (2).
