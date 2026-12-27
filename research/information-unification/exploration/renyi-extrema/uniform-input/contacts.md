# A contact test preventing repetitions

Work in the conic problem with \(d\) used inputs of masses \(p_i>0\). A column has entries \(r_i\ge0\), \(\sum_i p_ir_i=1\), and scale \(a>0\). The row constraints are \(\sum_j a_j\varphi(r_{ij})=1\), where \(\varphi(r)=r\log r-r+1\). Maximize \(V=\sum_{ij}p_i a_j(r_{ij}-1)^2\) over all finite families and \(p\). This section assumes a maximizer represented by \(d\) nontrivial ordinary columns whose cost vectors are independent. There are no quadratic columns in this statement.

Solve uniquely for \(s_i\) so that each selected column gives equality in
\[
 \sum_i p_i [(r_i-1)^2-s_i\varphi(r_i)]\le0.                 \tag{1}
\]
This holds for every balanced column by adding it with a sufficiently small positive scale and readjusting the old scales using the invertible cost matrix. In particular \(V=\sum_i p_i s_i\).

**Proposition.** If all \(s_i\ge2\), every used row has a high, every selected column has a single high, and no row has a high in more than one selected column.

A nonconstant column giving equality in (1) has positive entries, since the right derivative of each summand at zero is infinite. Its derivatives \(2(r_i-1)-s_i\log r_i\) are all a common \(\lambda\), positive by evaluating at any entry below one. At fixed \(\lambda>0\) the low entry \(U(s_i,\lambda)\in(0,1)\) is unique, as is the high root \(H(s_i,\lambda)>1\). A high is on the strictly increasing branch of this derivative. Two highs are impossible by positive second variation transferring mass between them.

Write
\[
 W_i(\lambda)=(U-1)^2-s_i\varphi(U)-\lambda(U-1),\qquad
 G_i(\lambda)=\lambda(H-1)-(H-1)^2+s_i\varphi(H).
\]
Here \(U,H\) use the indicated row. The high minimizes \((r-1)^2-s_i\varphi(r)-\lambda(r-1)\) over \(r\ge1\). In (1) use the lows on rows other than \(i\), then balance with a trial high on \(i\). By the minimum property,
\[
 F_i(\lambda)=p_iG_i(\lambda)-\sum_{b\ne i} p_b W_b(\lambda)\ge0
 \quad(\lambda>0).                                             \tag{2}
\]
At any selected high on \(i\), \(F_i=F_i'=0\). Thus
\[
 T_i=\frac{\lambda G_i'-G_i}{\lambda^2}
 =\frac{(H-1)^2-s_i\varphi(H)}{\lambda^2}
\]
equals \(\sum_{b\ne i}(p_b/p_i)(\lambda W_b'-W_b)/\lambda^2\) there. The latter sum is strictly decreasing. Indeed \(W_b(0)=0\), \(W_b'=1-U\), \(W_b''=U/(s_b-2U)\) decreases strictly, and its contribution before weighting is \(\int_0^1 u W_b''(u\lambda)\,du\). The integral at \(s_b=2\) is interpreted as an improper integral, using continuity of \(W_b,W_b'\) at zero.

Since \(G_i''=1/(2-s_i/H)>1/2\),
\[
 \lambda T_i'=G_i''-2T_i,\qquad
 \lambda^2(T_i-1/4)\ \text{is strictly increasing}.
\]
It follows that any high with \(T_i\le1/4\) is the only possible contact price for row \(i\). To its left \(T_i\) increases strictly, and to its right \(T_i\) stays strictly above the contact value, while the other side of the equation decreases. Identical prices and the same high row would give identical columns, violating independence.

Here is a simple sufficient condition for that contact test. With \(Z=\log H,\ x=H-1\), suppose
\[
 x^2-2\varphi(H)-\lambda x\ge0.                               \tag{3}
\]
Then \(s_i\ge(x-2)/Z+2H/x>4(x-Z)/Z^2\). The strict step is equivalent to
\[
 Z\sinh Z+Z^2-4(\cosh Z-1)
   =\sum_{n\ge3}\frac{(2n-4)Z^{2n}}{(2n)!}>0 .
\]
Expanding \(\lambda=2x-s_i Z\) now gives
\[
 \lambda^2/4-x^2+s_i\varphi(H)
   =s_i[s_i Z^2/4-(x-Z)]>0,
\]
as required.

For the row comparison we use first variation of \(p\). Perturb the positive masses preserving their sum, rebalance each column by changing its high, and solve for all scales again. The cost matrix remains invertible and the solution positive for sufficiently small changes of either sign. Differentiating the objective, subtract the row-cost constraints with weights \(p_i s_i\) and the column means with weights \(a_j\lambda_j\), frozen at the original point. The coefficients of the scale and entry derivatives vanish by (1) with equality and column stationarity. Thus
\[
 \sum_j a_j[(r_{ij}-1)^2-\lambda_j(r_{ij}-1)]=V               \tag{4}
\]
on every row, with the common value obtained by averaging.

If there is a row \(b\) without a high, it has low entries throughout. In (4) subtract \(s_b\) times the unit row cost on each row. Row \(b\) attains each individual maximum on \([0,1]\), and each such maximum is positive by the negative derivative of the priced expression at one. Thus any other row carrying highs has at least one high for which \(x^2-s_b\varphi(H)-\lambda x>0\). This implies (3), so this row has exactly one high. A row without highs would therefore leave at most \(d-1\) places for the \(d\) selected columns. This contradiction proves the proposition.
