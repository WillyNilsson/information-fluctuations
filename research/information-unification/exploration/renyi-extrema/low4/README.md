# Shell saturation and an exact low-capacity line

Proposed proof conditional on the [shifted deletion argument](../low3/README.md), the [fixed-dimension profile classification](../uniform/classification.tex) and the elementary support machinery indicated below. No explicit starting dimension is claimed.

Let $k=d-1$, $L=\log(k-1)$ and $h=20\exp((L-15)/6)$. Write $\phi(t)=t\log t-t+1$ and $B_k=(k-1-1/(k-1))/L$. For **any** sequence $\varepsilon_d\to0$ of positive numbers, consider $k$ columns, scales $a_j>0$, any finite law on nonnegative rows $r$ with all coordinate means one, and
$$
 1-\varepsilon_d\le F(r)=\sum a_j\phi(r_j)\le1.
$$
I claim that for sufficiently large $d$,
$$
 h+E\sum_j a_j[(r_j-1)^2-h\phi(r_j)]\le B_k ,
$$
and every maximizing row must saturate its upper budget. Consequently the equality classification is the old saturated one.

## Compactness and prices

The permutation witness reaches $B_k$. Any contender reaching this value has shifted gain $v_j=a_j E[(r_j-1)^2-h\phi(r_j)]>.6/L$ on **each** column, by deleting it and using the shifted relaxation for $k-1$ columns. In particular with $H_j$ the column maximum we have $H_j>h/2$, $a_j\le1/\phi(H_j)$ and $v_j\le a_j H_j$. For fixed $d$ these force the scales away from zero and infinity, and all entries are bounded. Linear programming on the masses gives at most $k+1$ rows. Thus a maximum exists. As in the deletion argument, $A=\sum a_j=O(1/L)$ since $v_j\le c_j H_j/(\log H_j-1)$ for $c_j=a_j E\phi(r_j)$ with $\sum c_j\le1$.

We may prove saturation on an extreme maximizing law. Any other optimizing law at the same scales decomposes into such laws. There is a high entry $>1$ on every row because $A<1-\varepsilon_d$. The mean is interior to the convex hull of feasible rows. Indeed the axis rows $R_j e_j$ of cost $1-\varepsilon_d$ satisfy $\sum1/R_j\ge1$ by strict convexity at the origin and axis vertices, using that all feasible rows lie outside the open simplex. Equality forces all rows to be these vertices. Scaling every $a_j$ by $1/(1-\varepsilon_d)$ would then improve the positive shifted gain. With strict inequality, these vertices give a convex combination below one in every coordinate, and the feasible one-coordinate highs with all other entries one give the opposite directions.

The [compatible price argument](../all-d/interiority.tex) therefore applies. Use the same nonnegative chart $z=1-\phi(r)$ at zero, with shifted derivative $h$. Each active bound can be moved strictly inward by a high entry, independently for each row, and the test weights restore normalization and means, as in the cited proof. This gives prices $\lambda_j$ and row multipliers $s_i$ such that
$$
 \sum_j a_j[(r_j-1)^2-h\phi(r_j)-\lambda_j(r_j-1)]\le V=\sum_j v_j
$$
throughout the shell with equality on supported rows,
$$2(r_{ij}-1)-s_i\log r_{ij}=\lambda_j\quad(r_{ij}>0),
 \qquad E[(r_j-1)^2-s_i\phi(r_j)]=0.$$
At any zero $s_i\le0$. If $F_i<1$ then $s_i\le h$ by complementary slackness. The price is positive by switching a supported low to its high cost mate, and units are impossible by perturbing down and adjusting a high. The strict convexity of the priced high reward in its cost rules out two highs in one row. Consequently at most one column repeats a high. As in [the signed price proof](../all-d/exact-large.tex), $\lambda_j<2(H_j-1)$ since the low priced maximum at $s_i$ is strictly more than $\lambda_j(1-U)/2$ for the low root $U$, forcing at least one positive high multiplier per column. This proof uses only the entry and scale equations.

Every high $H$ in column $j$ has $a_j\phi(H)=1-o(1)$ by the shell and $A=o(1)$. Thus $H/H_j=1+o(1)$ uniformly, $|s_i|=O(H/L)$, and
$$
 \tfrac17L<\log H_j\le (2+o(1))L,\quad
 t_j=\sum_{i\text{ high in }j}p_i r_{ij}\in[c,1],\quad
 a_j=O(P_j/L)
$$
for some absolute $c>0$, with $P_j$ the total high-row mass of column $j$. Indeed $v_j\le a_j H_j\le1/(\log H_j-1)$, and more sharply $v_j\le a_j H_j t_j$ since low gains are nonpositive. In particular $E|s_i|=O(k/L)$ by summing $p_iH$ over high entries.

## Concentration of the high-row masses

Put $M=k/L$. A column with $H_j< k^{.99}$ needs $P_j\ge c k^{-.99}$, so there are $O(k^{.99})$ such columns. More generally the same count holds with any fixed exponent below one. Since $v_j\le t_j/(\log H_j-1)$ and $V\ge B_k-h\sim M$, it follows that $\sum_j(1-t_j)=o(k)$ by taking the exponent arbitrarily close to one. Thus $\sum_j E[{\bf1}_{\rm low}r_j]=o(k)$.

Here is the second-order argument. Fix $R\ge 4$ and let $\mathcal B$ be columns with $P_j\le R/k$, apart from the one possible repeated column. Let $m=\sum_{\mathcal B}P_j$. On $\mathcal B$, $H_j=t_j/P_j\ge ck/R$, and
$$
 \sum_{\mathcal B}a_j\ge(m-o(1))/L.
$$
Indeed columns with $H_j>k^{1+\gamma}$ have total high mass $o(1)$ for any fixed $\gamma>0$, and on the rest $a_j\ge(1-o(1))P_j/((1+\gamma)L)$ by the high budget. Let $\gamma\downarrow0$. Also $\max_{\mathcal B}a_j=O_R(1/(kL))$.
Write $z_j=kP_j$, and let $\langle\cdot\rangle$ denote uniform average over columns. Set $f(t)=1/(\log(1/t)-1)$. For $H_j\ge k^{.99}$, $v_j\le t_j/(\log(t_j/P_j)-1)\le f(P_j)$ since this quotient increases in $t_j$ on this range (for repeated columns simply omit them and use $O(1/L)$). For $1/R\le z_j\le R$,
$$ f(P_j)=1/L+(1+\log z_j)/L^2+O_R(L^{-3}).$$
For $z_j<1/R$ use this same bound with $z_j$ replaced by $1/R$. For $z_j>R$ in the regular range use $f(P_j)\le1/L+2(1+\log z_j)/L^2$ since $P_j\le k^{-.99}$ for singleton highs. These large-index correction terms average to $O((1+\log R)/R)$ since $\langle z\rangle=1$. The excluded small columns and the repeat cost $o(k/L^2)$ even after accounting for the bounded truncated logarithms. Hence, putting $z'_j=\min(R,\max(1/R,z_j))$,
$$
 0\le L^2(V/k-1/L)+o(1)\le1+\langle\log z'\rangle+O((1+\log R)/R)+o_R(1).
$$
Here and below $o_R(1)$ tends to zero as $k\to\infty$ at fixed $R$. In particular the fraction of $z_j<1/R$ is $O(1/\log R)+o_R(1)$ since the positive logarithms average at most one.

For the central singleton rows $1/R\le z_j\le R$, the loss relative to the preceding upper estimate has a further term. Each such row has budget for its high at most $1-b_j$, where $b_j$ is its sum of low costs over $\mathcal B$. Thus $v_j\le (1-b_j) f(P_j)$ by the same estimate, using $a_j\phi(H_j)\le1-b_j$. The sum of $b_j$ over these rows divided by $k$ is at least
$$ (m-O(1/\log R)-o_R(1))/L.$$
Indeed their fraction is $1-O(1/\log R)-o_R(1)$. Replacing all low costs $\phi(u)$ by one loses $o_R(1/L)$ on average since the uniform average over these rows is dominated by $R$ times the prior, $\sum E[{\bf1}_{\rm low}r_j]=o(k)$, $1-\phi(u)$ is bounded and continuous at zero with value zero, and each scale in $\mathcal B$ is $O_R(1/(kL))$. Omitting the row's own column costs $O_R(1/(kL))$. We obtain
$$0\le1+\langle\log z'\rangle-m+O(1/\log R)+o_R(1).$$
But $\langle z'\rangle\le m+1/R+R\Pr(z>R)+O(R/k)$, whose last probability term need not be small. For Jensen instead change $z'$ to one on $z>R$ and on the repeat. This costs $O(\log R/R)+o_R(1)$ in the averaged logarithm and gives mean at most $m+2/R+o_R(1)$. Thus $1+\log(m+2/R)-m\ge-O(1/\log R)-o_R(1)$. Letting $R\to\infty$ after the dimension forces $m\to1$ in this iterated sense. The average of $z'-1-\log z'$ with the same replacement tends to zero as well. Thus $z_j\to1$ in uniform-column probability, and also in prior mass by $\langle z\rangle=1$ and convergence of the bounded negative part $(1-z)_+$. In particular almost all columns in count and high-row mass are singleton with $H_j\sim k$ and $t_j\to1$.

## Saturation

Use $U_i(\lambda)$ for the low root at multiplier $s_i$, or zero for $s_i\le0$. The low priced maximum of $(r-1)^2-s_i\phi(r)-\lambda(r-1)$ is $W_i$. At each price set $P=EW_i$, $P'=E(1-U_i)$. Column stationarity and balance give
$$
 \frac P{P'}=\operatorname{avg}_{\rm high}(H+U_i-s_i),\qquad
 \lambda-\frac P{P'}=\frac{E[s_i\phi(U_i)-(1-U_i)^2]}{P'},
$$
with weights proportional to $p_i(H-U_i)$. Here $P'\ge c/2$ uniformly, since the total high-row mass of any one column is $o(1)$ and $t_j\ge c$. Thus $\lambda_j/H_j\to1$ on the typical columns $H_j\sim k$ by $E|s|=O(M)$. Their high multipliers satisfy $s_i\sim M$. The exceptional rows have $E[|s|{\bf1}_{\rm exceptional}]=o(M)$ by their column count and $|s_i|\lesssim H/L$. Typical columns at their own price then have $U_i\to0$ on typical rows, so $P'\to1$ and $\lambda_j-P/P'=M+o(M)$ there. On a typical singleton the first identity now yields $\lambda_j-H_j=o(M)$.

All prices obey $\lambda_j\gtrsim M$ since $P'\ge c/2$ and $1-U_i\le(\lambda_j+2)/s_i$ on typical rows. Therefore $\lambda_j-P/P'\gtrsim M$ uniformly by the second identity, as $U_i\le\exp(-\lambda_j/s_i)$ on typical rows and the exceptional contribution is $o(M)$.

To compare the row contacts, let $b_j$ be the low maximum at reference multiplier $h$ and price $\lambda_j$, and put $\Omega=V-\sum a_j b_j$. A typical singleton row has high contribution to $\Omega$ equal to $a_j H_j[H_j-\lambda_j+O(1+hL)]=o(M/L)$, since $b_j\le\lambda_j$, $\lambda_j=O(H_j)$ and $a_jH_j=O(1/L)$. Its low losses are at most $\sum a_j[O(h+1)+\lambda_j U_i(\lambda_j)]$. The typical columns have $\lambda_j\sim k$ and $U_i\le k^{-1+o(1)}$. On the rest use $\lambda_j U_i\le s_i/e$ and $\sum_{\rm exceptional}a_j=o(1/L)$ by their total high mass. Thus $\Omega=o(M/L)$.

Every high satisfies $a_j H[H-\lambda_j+O(1+hL)]\ge\Omega$ since all low losses are nonnegative. By $a_jH\asymp1/L$ this implies $\lambda_j-H\le o(M)$ uniformly. The first column identity therefore gives a weighted high multiplier at least $c'M$ in every column. If $H_j=O(M)$ this contradicts $|s_i|=O(H_j/L)$, so uniformly $H_j/M\to\infty$. Now
$$s_i=(2H-2-\lambda_j)/\log H\ge (1-o(1))H/\log H\gg h$$
on every row. Hence all costs are exactly one, proving the shell claim by the saturated profile theorem.

## Transfer

By [the fraction argument](../low3/fraction.md), at $0<C\le\zeta L$ for any fixed $\zeta<1/120$ one output has mass bounded below, and the remaining $k$ columns have normalized costs in $[1-o(1),1]$ uniformly on all rows of any competitor reaching the line. The removed likelihoods are bounded by the reciprocal output mass, so their squared deviations cost at most $h$ times their entropy costs for large $d$. Apply the shell result. Equality forces the removed column to be independent and the remaining ratios and scales to form the unique permutation witness. Thus the exact line holds uniformly over this growing low-capacity region.
