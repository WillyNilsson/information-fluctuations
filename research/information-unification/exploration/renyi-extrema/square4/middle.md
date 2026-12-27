# Bridging the middle by averaging the row costs

Proposed proof. Let $L=\log d$, $\rho=C/L\to r\in(0,1)$, $d\to\infty$. Suppose the square contender has $M_2\ge1+B_{d-1} C=\rho d+O(1)$. Write $W_{ij}$ for transition probabilities, $q_j$ for output mass, $p_i$ for the capacity-achieving input law and $u_{ij}=p_i W_{ij}/q_j$ for posterior weights. Pad to $d$ outputs. Omit zero input masses. Let $m_j=\sum_i u_{ij}W_{ij}$, zero on unused columns. Then $\sum m_j=M_2$.

Write $z_j=dq_j$ and use uniform averages over all $d$ columns. On each row
$$C=\sum_j q_j\phi(W_{ij}/q_j),\qquad \phi(t)=t\log t-t+1.$$
Thus for positive $z_j$ and $w=W_{ij}$,
$$ (w-\rho)L\le w\log z_j+w(1-\log w). \tag{1}$$
The positive part of the left side is at most $1+\log_+z_j$. Since $\langle z\rangle=1$, the lower bound on $M_2$ implies the posterior-weighted mean absolute deviation of $W_{ij}$ from $\rho$, averaged over columns, is $O(1/L)$, counting unused columns as value zero. For fixed large $R$, columns with $z_j<1/R$ have fraction $O_r(1/\log R)+o_R(1)$: the posterior mass where $w<\rho/2$ averages $O_r(1/L)$, and otherwise $(\rho-w)L\ge(\rho/2)\log R-1$ there. Here $o_R(1)$ denotes convergence at fixed $R$.

## Second order

Let $\mathcal B=\{j:1/R\le z_j\le R\}$, $\nu=|\mathcal B|/d$, $m=\sum_{\mathcal B}q_j$. For $j\in\mathcal B$ improve (1) by subtracting
$$b_{ij}=\sum_{\ell\in\mathcal B\setminus\{j\}}q_\ell\phi(W_{i\ell}/q_\ell)$$
from its right side. We claim
$$d^{-1}\sum_{j\in\mathcal B}\sum_i u_{ij} b_{ij}\ge\nu m-o_R(1).$$
Indeed $d^{-1}\sum_{j\in\mathcal B}u_{ij}\le R p_i$ by row normalization. The total $q$-mass of central entries with $W_{i\ell}\ge\rho/2$ on any row is at most $2R/(\rho d)$. On the other central entries,
$$\sum_i p_i\sum_{\ell\in\mathcal B}W_{i\ell}{\bf1}_{W_{i\ell}<\rho/2}
=\sum_{\ell\in\mathcal B}q_\ell\sum_i u_{i\ell}{\bf1}_{W_{i\ell}<\rho/2}=o_R(1).$$
Thus the average loss in replacing $\phi$ by 1 from below there tends to zero: split at likelihood $\eta>0$, using continuity at zero below $\eta$ and at most $1/\eta$ times the last display above it. Excluding $j$ itself costs at most $R/d$ in that replacement.

On central columns replace $w$ by $\rho$ in $w\log z_j+w(1-\log w)$ after averaging, by first-order concentration and uniform continuity. Outside them the upper contributions in (1) average at most $O_r(1/\log R)+o_R(1)$ using the small-column count and $\langle(1+\log z){\bf1}_{z>R}\rangle\le(1+\log R)/R$. Jensen for the central logarithms now gives
$$-o(1)\le L(M_2/d-\rho)\le\nu[\rho\log(m/(\nu\rho))+\rho-m]+O_r(1/\log R)+o_R(1).$$
Since $\nu\to1$ in the iterated limit, every limit of $m$ as $d\to\infty$ then $R\to\infty$ equals $r$ by strictness of $\log y\le y-1$. Zero is excluded by the logarithm. Equivalently $\lim_{R\to\infty}\limsup_{d\to\infty}|m-r|=0$.

## One exceptional output

The central columns account for asymptotically all the normalized divergence. Indeed for $c_j=q_j\sum_i p_i\phi(W_{ij}/q_j)/C$ one has $\sum c_j=1$, and
$$C\sum_{\mathcal B} c_j=\sum_{\mathcal B}q_j\sum_i u_{ij}\log(W_{ij}/q_j)=mL+O_R(1).$$
In the aggregate the negative log of $W_{ij}$ on $W_{ij}\ge\rho/2$ is bounded, that on $d^{-2}\le W_{ij}<\rho/2$ costs $O_R(1)$ by the first-order deviation, and smaller entries contribute at most $2L/d$ by summing $p_i W_{ij}|\log W_{ij}|$ over at most $d$ columns. Hence the exterior cost tends to zero in the iterated limit.

By the [two-column deletion estimate](../low3/README.md) all but at most one column satisfy $q_j/C\le O(c_j/L)$, with any unused column exceptional. The proof of this estimate does not need the small-capacity assumption: normalize by $C$, delete any two columns and bound their complement by the shifted relaxation. Thus good exterior mass tends to zero in the iterated limit. Since $1-r>0$, a unique exceptional column must exist eventually and its mass tends to $1-r$. It lies outside every fixed central set for large $d$. In particular no unused column remains.

Delete it. Its likelihoods are uniformly bounded, hence its cost on each row divided by $C$ is $O_r(1/L)$, and its squared deviations are at most a bounded multiple of its entropy costs. The remaining $d-1$ scales $a_j=q_j/C$ satisfy the [shell theorem](../low4/README.md). Its slack credit $h\to\infty$ more than pays for the exceptional column. Therefore $M_2\le1+B_{d-1}C$ and equality requires an independent exceptional output and the reduced permutation construction. This last inference is conditional on the shell proof and its inputs.
