# A fixed-width interval below full capacity

Working extension of [the exact comparison](exact.md), with the same notation. There exist absolute constants $c_0>0,d_0$ such that for $d\ge d_0$ and $0\le\delta=\log d-C\le c_0$ the two-formula envelope and equality classification in that comparison hold. Neither constant is effective here. In particular there is only one crossover in this whole interval.

It suffices to treat sequences $d\to\infty$, $\delta\to0$: otherwise choose a failure with $d\ge j$ and $\delta\le1/j$ for each $j$. By the exact comparison and passage to a subsequence we need only consider
$$T=d\delta/L,\qquad T/(L/\log L)\to\infty.$$
Indeed bounded ratios force $A=O(L/\log L)$ by the entropy formula. The reduced-input line is attainable since its join is within $O(L/d)$ of $\log d$. Symmetry is strictly below it here by the derivative test in the exact comparison: $\eta\le\delta/\log(d-1)=o(1/L)$, and for $z=v/l$ the required inequality is $z-1>d v\log z$ (equivalently $(1-dl)/(vl)>d\log z$), which holds since $z/(d\log z)\to\infty$.

Consider a full-support contender meeting the reduced line (smaller support is settled by the input theorem). Then
$$D-D_0\le (B_d-B_{d-1}) C=1-\mu+o(\mu),\qquad D_0\sim T,$$
by differentiation of $B_d$ and $\delta=o(1)$. In particular $D=O(T)=o(d/L)$.

## Weighted bound with deleted rows

Use the [scaling proof](README.md) at the **reference** error $1/d$, with actual deficit $\delta$ in the row terms. Thus $l=1/[d(d-1)]$, $v=1-1/d$, $\lambda=\mu=B_d/d$, $m=-vl$, $\theta=dl+\mu\log v$, $F=g-m$. The identity is
$$D-D_0=dE\sum_i\beta_i F(u_i)+\sum_i a_i^2 B_i',\quad B_i'=D_i+\mu H(a_i)-\mu\delta-\theta.$$
Its row reserve proof still gives $B_i'\ge c(\mu+D_i)$ since $\delta=o(1)$ and $H$ is bounded. For a bounded set $I$ the exact contribution of each selected row (both terms together) is
$$D_i+\mu a_i-\mu\delta-\theta-dm\beta_i=D_i+\mu a_i+o(\mu).$$
For the complement put $R=1-\sum_I u_i$, normalize its coordinates to $w_i=u_i/R$, pad selected coordinates with zero, and set $a_i=0,\beta_i=1$ there for the column estimate only. Use measure $E'=E[R\,\cdot]$, ignoring $R=0$. Since $b(Rw)=Rb(w)+R(1-R)w^2$ and $h(Rw)=Rh(w)+w h(R)$,
$$\sum_{i\notin I}\beta_i F(u_i)\ge R\sum_i\beta_i F(w_i)-2\mu h(R)-|I||m|.$$
Here $dE'w_i\le1+o(1)$ and $dE'\sum b(w_i)\le\sum x_iD_i=O(T)$. Write $S=\sum_{i\notin I}a_i^2$, $\epsilon=1-\max w_i$ and $\tau=L^{-1/4}$. We claim
$$dE'\sum_i\beta_i F(w_i)\ge -o(\mu)S+c\frac{\log L}{L}dE'[\epsilon\,{\bf1}_{\max w_i\ge\tau,\ \epsilon\ge\sqrt L/d}].$$

* In the vertex calculation of the scaling proof retain $.1\mu\sum_{i\ne j}\beta_i J_i$ and spend $.8\mu$ times the weighted sum on the linear terms. The adverse exponent is at most $.7L$ because $(a_j-a_i)/(1-a_i)\le.5+o(1)$. The integrated cost is $O(dl d^{.7}/\mu)S=o(\mu)S$ by the first moment bound on $w_j$. After padding, use $\sum_i(a_j-a_i)^2\le2S+2da_j^2$ since the modified coefficients need no longer sum to zero. The retained unweighted sum of off-vertex $J_i$ dominates $J(\epsilon,1/d)$, hence at least $\epsilon(\frac12\log L-1)$ above the indicated threshold.
* For $\mu/100<\epsilon<\tau$ the scaling proof gives at least $\epsilon/2$, and for mixed columns at least $\tau/3$ by its (4). Both suffice.
* For diffuse columns expand at $1/d$, where $F=0$, $F'=O(\mu)$. The squared errors are uniformly $o(\mu J)$ by the split at $d^{-1/2}$ in the exact comparison. The common slope cancels except for the tilt $-a_iF'(1/d)$, which by the same exponential minimization costs $O(\mu/d)S$ per column. The scaled diffuse mass is $O(T)$ since $\sum b(w_i)\ge1-\tau$ there. Thus the loss is $o(\mu)S$.

This proves the claim and gives
$$D-D_0\ge\sum_I(D_i+\mu a_i)-2\mu dE h(R)+c\sum_{i\notin I}a_i^2(\mu+D_i)-o(\mu).$$
In particular $dE h(R)\le\sum_I x_i=O(1)$. Taking $I$ empty gives $D\sim T$, $\sum a_i^2 D_i=O(1)$, and $dE\sum b(u_i)=D+O(\sqrt D)$ by Cauchy. The retained column term shows that nondiffuse columns contribute only $O(L/\log L+\sqrt L)=o(T)$ to this last sum, since $\sum b(u_i)\le2\epsilon$. Thus diffuse columns have total scaled mass asymptotic to $T$.

## Recombination

Apply the collision argument in the exact comparison. The new row inequality has a factor two on the entropy penalty, harmless because it is bounded before localization and $dE h(R)=o(1)$ for the collision pair afterwards. There is exactly one diffuse output with $Y_0\sim T$. The exceptional maximum estimate is still $o(\mu)$ since $\tau/T=o(1/L)$. All informative masses tend uniformly to one and every row concentrates on its assigned output after the possible reassignment. In (3) of the merged comparison the diffuse tilt now costs $O(\lambda Z_0/n)S=o(\lambda)S$ since $Z_0\sim T=o(n)$. Thus (4) still holds.

Here is the necessary change in the splitting argument. For $Z_0\le n^{1/4}$ the total off-diagonal reference is $O(n^{-3/4})$, so the former $.6r\log n$ lower bound becomes $.4r\log n$, sufficient. Otherwise $\log Y_0\ge(\log n)/4$, so the row entropy identity and $\min_j\log Y_j\ge-o(1)$ give $W_0=o(1/L)$ uniformly for every row. Thus $(W_0-V_0)^2\le o(\lambda)J(W_0,V_0)$.

Apply the remaining argument just to informative off-diagonal coordinates. Write $e$ for their sum in an original row and $r=Ee$ for their merged sum. Their squared differences plus $(e-r)^2$ have expectation $o(r)$ for $r\ge n^{-1/4}$, while their reference sum is $O(1/n)$, so (4) pays at least $cr$. For $0<r<n^{-1/4}$ the two ranges $e\ge n^{-1/8}$ and $e<n^{-1/8}$ in the exact comparison give expected cost $o(\lambda)k_i$ for these same squares, using log-sum on the restricted coordinates. For $r=0$ they vanish. The diagonal square is at most $2(e-r)^2+2(W_0-V_0)^2$. Hence all gains are absorbed strictly unless the split is identical. This proves the claimed extension subject to the companion proofs.
