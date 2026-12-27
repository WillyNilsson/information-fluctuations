# One unassigned output of scaled mass at most 1.6

Assume [the distinct-locations comparison](owner.md) and its estimates. Let $d\ge425$, $4\le A=dr\le .955\log d$. In a square channel with full input support at a capacity-achieving prior, assign each input to an output attaining its largest posterior entry. Suppose all but one output are assigned, and the unassigned output has mass at most $1.6/d$. Then the symmetric second moment cannot be met or exceeded. A zero-mass output can be padded with arbitrary posterior for weighted formulas.

Use the notation of owner.md. In particular $W, G, \Delta$ and all parameters are evaluated at the **actual** symmetric error $r$, and $w=L/6.052$, $Q=1/\lambda$. Let $P$ denote the unique pair of inputs sharing one assigned output $j_*$, and let $m_i$ denote each input's maximum posterior. Put $T=1-\sum_{i\in P}m_i\ge0$.

## Removing the pair while keeping the other assignments

Assume $M_2\ge M_s$. Write $t=\sum_{i\in P}u_i$, and $z_j=u_j/(1-t)$ off the pair, zero on it, using any off-pair probability vector for $t=1$. The argument of [the deletion estimate](four.md), retaining the weighted posterior term, gives
$$\begin{aligned}
(M_s-M_2)/\lambda\ge {}& d E(1-t)W(z)/\lambda\\
 &+\sum_{i\notin P}a_i^2[H(a_i)-\delta-Q\theta+QD_i]\\
 &+\sum_{i\in P}[(Q-x_i)D_i-1-\delta-Q\theta].
\end{aligned}$$
Indeed expand $W$ at the removed coordinates and use $\beta_j\le2$, $-(1-t)\log(1-t)\le t-t^2/2$, $dEt^2\ge\sum_{i\in P} x_i(1-D_i)$, as in four.md.

Apply the smaller-coordinate estimate (2) of owner.md to the posterior $z$. Since $(1-t)V(z)\le V(u)$, its total cost in this inequality is at most $.134 a_i^2$ per nonnegative $a_i$, and $.186 a_i^2$ per negative $a_i$. For every output except the unassigned output and $j_*$ the largest-coordinate term of $W(z)$ is covered by the remaining prior budget of its **originally assigned** input $i$, exactly as in owner.md. To check all hypotheses, put $Y'=d q_j(1-t)$ on this output. When $Y'>0$ we have
$$ m_i\le z_i,\quad x_i\le e^\delta m_i,\quad D_i\ge1-m_i,\quad
Y' z_i\le x_i,\quad Y'\le e^\delta.$$
No claim that $z_i$ is still maximal over the normalized posteriors is needed. When $Y'=0$ there is nothing to pay. These assigned inputs are distinct.

The remaining pair budget is at least
$$\sum_{i\in P}[(Q-x_i)(1-m_i)-1-.214-.186]\ge Q(1+T)-3.384,$$
by $x_i\le1.168 m_i$, $\sum_{i\in P}m_i(1-m_i)\le.5$ and $a_i^2\le1$. The two remaining columns have total residual scaled mass at most $1.6+1.168T$, since $dq_{j_*}\le e^\delta$ and $1-t=T$ there.

## A sharper broad-output bound

On **every** posterior $z$ with largest index $j$, the largest-coordinate part satisfies
$$ (G-a_j\Delta)/\lambda\ge -R,\qquad R=1.04+.5\log w.$$
Indeed for $\epsilon=1-\max z_i\le.5$ the largest-coordinate analysis of owner.md gives a loss below $.21$ even before averaging. For $e=\epsilon\ge.5$, $y=1-e$, $s=e/n$ use $p=.168$ in place of $a_j$, with possible loss at most $.004$ by the negative-$\Delta$ bound there. The exact formula is
$$\begin{aligned}
(G-p\Delta)/\lambda={}&Q[2e-ce^2-2r+cr^2-p(y-s)(1-\theta-y-s)]\\
&+(1-p)y\log y+(n+p)s\log s+\delta .
\end{aligned}$$
We have $\delta-Q(2r-cr^2)=-\log v-cQr^2>0$. Also $\theta\ge0$ by $Q dl\ge-\log v$, and $(y-s)(1-\theta-y-s)\le ye$. Dropping positive terms and using $s\le 1/n$, $h(s)\le L/n$ gives
$$ (G-p\Delta)/\lambda\ge
-(L-Q)e+(1-p)Qey-H_2(y)-(Q+pL)/n,$$
where $H_2(y)=-y\log y-(1-y)\log(1-y)$. Since $H_2(y)\le y(1-\log y)$, the middle two terms together are at least $-\exp(-(1-p)Q/2)>-.118$. The final cost is less than $.018$. Finally
$$L-Q\le\tfrac12\log A-\tfrac12\log((1-1/d)(1-r))<.886+.5\log w.$$
This proves the claim, including the $.004$ allowance.

Combining, the normalized deficit is bounded below by
$$ Q-3.384-1.6 R+T(Q-1.168R)>0.$$
In fact $Q\ge5.16w$, $w\ge1$, and both expressions are positive at one and increasing. This contradiction proves the assertion. This argument depends on the earlier weighted comparison estimates and does not address the larger unassigned column case.
