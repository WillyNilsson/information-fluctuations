# Arbitrary bounded deficits in the square problem

Research draft. Use [the strip proof](../square-next/strip.md), [its collision and merger argument](../square-next/exact.md) and [the column estimates](../square-next/README.md). Here is a stronger quantifier: **for every fixed finite $K>0$**, the same envelope and equality cases hold for $0\le\delta=\log d-C\le K$ once $d$ is sufficiently large depending on $K$. There is no effective dimension estimate. This includes capacities a fixed number of bits below maximum, however large that fixed number is.

By the strip result and subsequences it suffices to take $\delta\to b\in(0,K]$. Write $L=\log d$, $\mu=B_d/d$, $D_0=d-1-B_d C$. The line for $n=d-1$ is feasible. A full-support rival reaching it satisfies
$$D-D_0\le(B_d-B_n)C=1-(1+\delta)\mu+o(\mu),\qquad D=O(d/L).$$
The symmetric design has $d-M_s\sim2d\delta/L$ since $\eta\sim\delta/L$, whereas $D_0\sim d\delta/L$. Smaller supports are covered by the input theorem.

## Altering the tilt

Keep the tangency notation of the strip proof. For $x=dp_i$, $a=x-1$, set
$$\beta=\begin{cases}1-a&x\le1,\\1/x&x>1.\end{cases}$$
Thus $e^{-K}\le\beta\le2$, $|\beta-1|\le |a|$. Use $F=g-m$. The exact row contribution to $D-D_0$ is
$$D_i+\mu a-\mu\delta-\theta-dm(1-a)=dE\beta F(u_i)+P_i,$$
$$P_i=(1-\beta x)(D_i-\mu\delta-\theta)+\mu(a-\beta x\log x)+dm(\beta-1+a).$$
Summing uses $\sum a_i=0$. Uniformly $P_i\ge c_K\mu a_i^2$. Above one this follows from $x-1-\log x\gtrsim_K a^2$ and $\beta-1+a=a^2/x$. Below one it follows as in the scaling proof: for $D_i/\mu$ bounded, row Jensen gives $-\log x\le D_i/\mu-\delta+o(1)$ and $H(a)\ge1/2+(2/3)\log x$. Thus $P_i/(\mu a^2)\ge1/2+(D_i/\mu-\delta)/3-o(1)$, with $D_i/\mu-\delta\ge-o(1)$. For diverging $D_i/\mu$ use boundedness of $H$.

Remove any bounded set $I$ as in the strip proof. The same column lower bound holds with constants depending on $K$. Here are details where uniformity matters.

* For the normalized complement $w$, $dE'w_i\le e^K$, $dE'\sum b(w_i)=O_K(d/L)$ (here $b(t)=t(1-t)$). Set $\beta=1$ on pads. The scaling penalty is at most $2\mu h(R)$ as before.
* Near a vertex $j$ the adverse tilt divided by the off-coordinate weight is at most $1-e^{-K}/2$ times the absolute common slope, since it is adverse only for $\beta_i>\beta_j$. Choose $s=e^{-K}/10$. For $\epsilon\le c_K'\mu$, with $c_K'$ sufficiently small, the squared errors use at most $s\mu\sum_{i\ne j}\beta_i J_i$ by the two Cauchy bounds in the scaling proof and the bounded weight ratio. Keep another $s\mu$ times that sum. The tilt expenditure $(1-2s)\mu$ gives exponent at most $(1-s)L$ for large $d$. The integrated cost is $O_K(dl d^{1-s}/\mu)\sum_{i\notin I}a_i^2=o(\mu)\sum_{i\notin I}a_i^2$.
* For $c_K'\mu<\epsilon<\tau$ the large term supplies at least $(e^{-K}-o(1))\epsilon$, against $o(\epsilon)$ losses. In mixed columns the peak supplies at least $(e^{-K}-o(1))\tau(1-\tau)$ against $o(\tau)$ losses. The diffuse expansion costs $O_K(\mu/d)\sum_{i\notin I}a_i^2$ per column because the slope is $O(\mu)$ and the weights are bounded away from zero.

Consequently
$$D-D_0\ge \sum_I[D_i+\mu(a_i-\delta)]-2\mu dE h(R)+c_K\mu\sum_{i\notin I}a_i^2-o(\mu).$$
For empty $I$ the retained term also controls $dE[\epsilon\,{\bf1}_{\max u\ge\tau,\epsilon\ge\sqrt L/d}]$ by $O_K(L/\log L)$. Thus $D\sim d\delta/L$, $\sum a_i^2=O_K(L)$ and $\sum x_iD_i=D+O_K(\sqrt{LD})$. Diffuse scaled mass is asymptotic to $d\delta/L$.

## Collision

The counting argument of the exact comparison gives one diffuse column and one colliding pair. Its first localization only needs bounded $x_i$, $x_i\le e^K\max_j u_{ij}$ and $\tau/Y_0=o(\mu)$. Thus $dE h(R)=o(1)$ for that pair. For a member with informative peak $r_i$ bounded below, put $w_i=\log(r_i/x_i)\ge-\delta$. Rescaled Jensen gives
$$D_i\ge1-r_i+\mu(r_i\delta+r_i-x_i)-o(\mu).$$
Indeed when $T_i/\mu$ is bounded, $T_i/\mu\ge\delta+w_i-o(1)$, and $w_i-(1-e^{-w_i})$ is strictly positive off zero, including negative $w_i$. Otherwise there is strict slack. For vanishing peaks $x_i=o(1)$ and the bound follows from $D_i\ge1-r_i-o(\mu)$. With $r$ the sum of the two peaks, their contribution is at least
$$2-r+\mu[(1+\delta)r-2-2\delta]-o(\mu)\ge1-(1+\delta)\mu-o(\mu).$$
Equality to this order forces $x_i=r_i+o(1)$ on the pair and $x_i=1+o(1)$ uniformly elsewhere. All informative masses tend uniformly to one. Each nonvanishing member concentrates on its output, as do the singleton rows. A vanishing member need not concentrate. Assign it to its largest **row probability** among informative outputs, moving the doubleton if necessary. Its scaled prior is negligible, so merged peaks are still $1-o(1)$ uniformly. The entropy identity gives $W_0=O_K(1/L)$ for every row since $\log Y_0\sim L$.

## Sharp merged reserve

Use the merged notation of the exact comparison. At dimension $n$ choose $\beta_i=1/(1+a_i)$ for every group, now possible since all $a_i=o(1)$. The preceding exact identity with row divergence $C-k_i$ adds $\lambda k_i$ to the reserve, where $\lambda=B_n/n$. The row reserve excluding this addition is at least $(1/2-o(1))\lambda a_i^2$. In the column expansion the squared errors are $o(\lambda\sum J)$ as in (3) there. Spend just $.04\lambda\sum J$ on tilts. The informative loss remains $n^{o(1)}O(nl/\lambda)S=o(\lambda)S$ and diffuse loss $O(\lambda Z_0/n)S=o(\lambda)S$. Therefore
$$1+B_n C-M'\ge .3\lambda S+.9\lambda\left[\sum k_i+\sum_j Z_j\sum_i J(U_{ij},w_{ij})\right].$$
For the doubled group write $x=1+a_i$, let $P,Q$ be its original rows with conditional shares $p,1-p$, and $V=pP+(1-p)Q$. Put $A_j=Z_j w_{ij}/x$. Homogeneity and the entropy chain rule give
$$p\sum J(P_j,A_j)+(1-p)\sum J(Q_j,A_j)=k_i+x^{-1}\sum_j Z_j J(U_{ij},w_{ij}).$$
Since $x\to1$, the reserve thus pays at least $.85\lambda$ times the left side in addition to the prior term. Splitting gains exactly $xp(1-p)\sum_j(P_j-Q_j)^2/Z_j$.


## Cost of a dispersed row

Let $E$ be the informative outputs away from the doubled group's assigned label $i$, and $e_P=P(E)$, $e_Q=Q(E)$. Take subsequences with both masses convergent. At least one row concentrates at $i$, say $Q$. For $P$ with nonvanishing limiting $e_P$, the choice of assignment ensures $P_j\le P_i$ on informative outputs. Hence
$$\sum_j(P_j-Q_j)^2/Z_j\le 1-2P_i+P_i+o(1)=e_P+o(1).$$
For any fixed small $\xi>0$, the mass of coordinates in $E$ below $n^{-\xi}$ is $O_K(1/(\xi L))$ by the bounded row entropy. On the other coordinates $A_j=(1+o(1))n^{-2}$, so $\lambda\sum_E J(P_j,A_j)\ge(2-\xi-o(1))e_P$. Choosing $\xi=.1$ more than pays the gain, even if $p$ is arbitrarily tiny.

Suppose now $e=\max(e_P,e_Q)=o(1)$. Write $f_j(t)=t\log(Y_j/t)$. Both rows obey $\sum f_j=\delta$. On their main coordinates $f_i$ has bounded derivative, whereas $f_0'\ge(1-o(1))L$ on the range of their diffuse entries, using one-sided limits at zero. Thus
$$L|P_0-Q_0|\lesssim |e_P-e_Q|+\left|\sum_E[f_j(P_j)-f_j(Q_j)]\right|.$$
If $e\ge n^{-1/4}$, the sum on either row is $O(eL)$ by entropy concavity. Thus the squared distance is $O(e^2)$. The row with off-mass $e$ has $\lambda\sum_E J\ge\lambda J(e,O(1/n))\ge .6e$ by log-sum. Its share dominates $p(1-p)$.

If $e<n^{-1/4}$, put $H^2=\sum_E(\sqrt{P_j}-\sqrt{Q_j})^2$. The gradient of $\sum_E f_j(z_j^2)$ on the straight segment of square roots has norm $O(L n^{-1/8})$: the squared norm is bounded by a constant times $\sum t_j(1+\log^2 t_j)$ for $t_j=z_j^2$, bounded by $O(n^{-1/4}L^2)$ by concavity on this small interval and $\sum t_j\le n^{-1/4}$. Also $\sum_E|P_j-Q_j|\le2n^{-1/8}H$. Hence the squared distance including main and diffuse entries is $O(n^{-1/4})H^2$. By $J(t,a)\ge(\sqrt t-\sqrt a)^2$ and the triangle inequality, $p(1-p)H^2$ is at most twice the weighted off-coordinate deviance. The gain is therefore absorbed strictly unless the rows coincide, including the case $H=0$ by the displayed derivative inequality.

Thus no genuine split can tie. The input theorem classifies equality after merging identical rows. This establishes the bounded-deficit extension subject to the earlier proofs. The argument does not cover deficits growing arbitrarily with dimension or give a starting dimension.
