# Square channels at growing deficits

Working extension of [the bounded proof](../square3/bounded.md). With $d$ inputs and outputs allowed, $L=\log d$ and $\delta=L-C$, the same two-formula envelope and equality cases hold along **every sequence $\delta=o(L)$**, eventually. In particular there exists an absolute $\varepsilon>0$ such that they hold throughout $C\ge(1-\varepsilon)L$ for sufficiently large $d$. Otherwise select failures with $d\ge j,\delta/L\le1/j$. No explicit fraction is claimed.

Use the notation of the bounded proof and its dependencies. By subsequences assume $\delta\to\infty$, $\delta=o(L)$. Then $x_i\le e^\delta=d^{o(1)}$. Consider a full-support contender meeting the reduced line. As before
$$ D-D_0\le1-\mu(1+\delta)+o(\mu),\quad D=O(d\delta/L),\quad D_0\sim d\delta/L.$$
The symmetric design has deficit $d-M_s\sim2d\delta/L$ since the entropy term in $\delta=H_2(\eta)+\eta\log(d-1)$ is bounded. The reduced line is attainable.

## Deleting heavy inputs

Fix a large absolute constant $M>2$, to be chosen. Delete all rows with $x_i>M$ and any further set of bounded size. Denote the union by $I$, $m_I=|I|$, $s=\sum_I u_i$, $R=1-s$, $S=\sum_{i\notin I}a_i^2$. Apply the bounded proof's tilt only outside $I$. Its reserve there is still at least $c_M\mu S$. For $x\le1$, if $D_i/\mu-\delta$ is bounded above then $D_i=o(1)$ and Jensen gives
$$ (1-D_i)(-\log x)\le D_i L-\delta+D_i(1-\log D_i),$$
so $-\log x\le D_i/\mu-\delta+o(1)$. For diverging positive difference use bounded $H$. The reciprocal tilt for $1<x\le M$ is unchanged.

The complement column contribution, after multiplying by $d$ and averaging, is bounded below by
$$ -\mu dE(s-c s^2)-o(\mu)S-O((m_I+\sum_I x_i)/d) \tag{1}$$
for absolute $c=.01$. We also retain a positive multiple depending on $M$ of
$$\frac{\log L}{L}dE[R\epsilon\,{\bf1}_{\max_{i\notin I}u_i\ge\tau,\ \epsilon\ge\sqrt L/d}],\quad
 \epsilon=1-\max_{i\notin I}u_i/R,\quad \tau=L^{-1/4}.$$

* At $R=0$ the complementary contribution is nonnegative without normalization. For $0<R<.01$ use scaling as in [the strip proof](../square-next/strip.md), normalizing the complement and padding with zeros. The entropy cost $2\mu h(R)$ is below $.1\mu s$. The padding loss is at most $m_I|m|$ per column. For $R\ge.01$ with a complementary entry at least $\tau$, the positive scaling term $Rs\sum\beta_i(u_i/R)^2\ge s\tau^2/M$ dominates $2\mu h(R)\le2\mu s$. Apply the bounded proof's normalized column estimates on these two sets. The first moments of the padded vector under the $R$-weighted restricted measure are at most $M/d$. Its expected impurity is at most $M D/d=o(1)$ by $R b(u_i/R)\le b(u_i)$, so the diffuse tilt loss there is $o(\mu)S$ after integration. The retained term follows from the same vertex and mixed bounds.
* In the remaining columns $R\ge.01$ and every complementary entry is below $\tau$. Expand **without normalizing**, at $1/d$. The common slope is $\gamma=g'(1/d)=\mu+O(1/d)$, so the unweighted linear part is $\gamma(m_I/d-s)$. Quadratic losses are uniformly $o(\mu J)$ as in the exact comparison. Write $J_i=J(u_i,1/d)$. Keep half of $\mu\sum\beta_i J_i$ and spend $.4$ times the same sum on tilts, costing $O_M(\mu S/d)$ per column. These columns have probability $O_M(D/d)=o(1)$ by the complementary impurity bound. To obtain an absolute constant, use only coordinate deficits. Cauchy and $(1/d-u_i)_+^2\le2J_i/d$ imply
$$(s-m_I/d)_+^2\le(\sum_{i\notin I}(1/d-u_i)_+)^2\le4\sum_{i\notin I}\beta_i J_i$$
since $\sum 1/\beta_i\le\sum(1+x_i)\le2d$. The linear correction $\gamma m_I/d$ covers replacing this square by a smaller absolute multiple of $s^2$. The slope error after integration is $O(\sum_I x_i/d)$.

Adding the exact deleted terms gives
$$D-D_0\ge \sum_I[D_i-\mu(1+\delta)+c\mu x_i(1-D_i)-o(\mu)]+c_M\mu S,\tag{2}$$
using $dE s^2\ge\sum_I x_i(1-D_i)$ and $x_i\le d^{o(1)}$. For heavy rows each bracket is at least $\mu$ once $M$ is large. Indeed for $D_i\ge1/2$ this is immediate. Otherwise Jensen gives $D_i L\ge\delta-\log x_i-O(1)$, so use $cx_i/2-\log x_i-O(1)$. Fix such an $M$. There are $O(L)$ heavy rows and $S=O_M(L)$ for the deletion of just those rows. Any bounded number of selected rows have total $D_i$ at most $1+o(1)$ by (2).


## Locating the pair

With only heavy rows deleted their total scaled prior is $d^{o(1)}$. We have $D\sim d\delta/L$ by (2), and $\sum x_iD_i=D+O_M(\sqrt{LD})+O(d^{o(1)})$ by Cauchy. The retained term shows that columns with a complementary entry at least $\tau$ contribute $O_M(L/\log L+\sqrt L)+O(d^{o(1)})$ to scaled impurity, since total impurity is at most $2(R\epsilon+s)$. Columns with a deleted entry at least $\tau$ have scaled mass at most $d^{o(1)}/\tau$. Thus truly diffuse columns have total scaled mass asymptotic to $d\delta/L$.

The [collision argument](../square-next/exact.md) now gives exactly one diffuse output 0. Indeed two missing outputs in the first assignment cost $2-o(1)$ on at most four rows. With $Y_0\sim d\delta/L$, every posterior there is $u_{i0}\le x_i/Y_0=d^{-1+o(1)}$. Assign every row to its largest informative posterior $r_i$. There is exactly one doubled group, the two peaks there sum to $1-o(1)$, and all other rows have $D_i=o(1)$ uniformly, by (2) with the worst additional row. All other columns have peaks $1-o(1)$ uniformly.

Every informative column has $Y_j\ge d^{-o(1)}$ uniformly. For singleton rows Jensen and $D_i=o(1)$ imply $-\log x_i\le o(L)$, and the row concentrates on its own column since other columns have vanishing posterior there. For a member of the pair with peak bounded away from zero the same argument applies after dividing its posterior by its maximum: $T_i=1-E_i u_i/r_i=o(1)$ and rescaled Jensen gives $\log(r_i/x_i)\le o(L)$. It concentrates at the shared output. Now $H(W_i)+\sum W_{ij}\log Y_j=\delta$ implies $W_{i0}=o(1)$ uniformly since $\log Y_0\sim L$.

## Recovering the full price of deleted priors

Delete precisely the heavy rows and the pair. Every informative column has either $s=o(1)$ with a complementary peak $1-o(1)$, or $s=1-o(1)$, uniformly. In the first case the positive scaling term dominates the entropy cost. In the second $2\mu h(R)=o(\mu)s$. Thus on informative columns the complement estimate loses only $o(\mu)dE s$, besides padding and tilt errors. At output 0 the diffuse expansion or direct scaling applies and loses $O(\mu)Y_0s_0=O(\mu)\sum_I x_i W_{i0}=o(\mu)\sum_I x_i$ besides tilt and padding errors. We obtain
$$D-D_0\ge \sum_I[D_i-\mu(1+\delta)+\mu(1-o(1))x_i-o(\mu)]+c_M\mu S.$$
Heavy rows outside the pair still contribute at least $\mu$ each.

For either pair member now take $r_i$ to be its actual maximum including the diffuse column. This changes it by at most $d^{-1+o(1)}$. We have
$$D_i\ge1-r_i+\mu r_i(\delta+\min(\log(r_i/x_i),2))-o(\mu).$$
Indeed rescaled Jensen gives $(1-T_i)w_i\le T_i L-\delta+T_i(1-\log T_i)$ with $w_i=\log(r_i/x_i)$ and $T_i=1-E_i u_i/r_i$. Replace $w_i$ on the left by $\min(w_i,2)$, multiply by $r_i$ and use $r_iT_i=o(1)$, $r_i T_i(1-\log T_i)=o(1)$. The upper truncation makes this valid even for tiny members, since $T_i\min(w_i,2)\le2T_i$.

With $r$ the sum of the actual maxima the resulting lower bound for the pair is
$$2-r+\mu[(r-2)\delta-2+r]+\mu\sum_{\rm pair}[(1-o(1))x_i-r_i+r_i\min(\log(r_i/x_i),2)]-o(\mu).$$
The first part is at least $1-\mu(1+\delta)-o(\mu)$ since $r\le1+d^{-1+o(1)}$. Each term in square brackets in the sum is bounded below by $-o(1)$, and approaching zero forces $x_i-r_i\to0$: use $y-1-\log y$ with $y=x_i/r_i$, the cap for $y<e^{-2}$, and linear growth for large $y$. Thus no other heavy row remains, $S=o(1)$ and all informative masses are uniformly $1+o(1)$. A vanishing pair member may be reassigned to its largest informative row probability.

The merged reserve and every splitting estimate in the bounded proof now apply. They require $Z_0/n=o(1)$, $\log Y_0\sim L$, $W_{i0}=o(1)$ and $H(W_i)=o(L)$, all proved here (use the row identity for entropy). In particular the mass of dispersed coordinates below $n^{-\xi}$ is $o(1)$ for fixed $\xi>0$. This finishes the proposed extension.
