# Locating the last global switch for square channels

Working proof. All logarithms are natural. We optimize $M_2$ over at most $d$ inputs and at most $d$ outputs at fixed Shannon capacity $C$ and a Shannon-optimal prior. Write $L=\log d$. Parameterize capacity by the symmetric channel's error probability $\eta$,

$$C=L-\delta,\qquad \delta=H_2(\eta)+\eta\log(d-1),\qquad 0\le\eta\le1-1/d.$$

Here $H_2$ is binary Shannon entropy. Write $M_s$ for the symmetric value and $M_{\max}$ for the optimum. Let $C_*$ be the supremum of capacities where $M_{\max}>M_s$.

**Theorem.** For any fixed $0<k<1$ and all sufficiently large $d$, the symmetric channel uniquely maximizes up to relabeling throughout
$$0\le d\eta\le kL/\log L.$$
For every fixed $K>0$, uniformly when $1\le A=d\eta\le KL/\log L$,
$$
 M_{\max}=M_s+\left(\frac{A\log A}{L}-1\right)_++o(1).
$$
Consequently
$$
 \log d-C_* \sim \frac{2(\log d)^2}{d\log\log d}.
$$

The result uses the [existing full-curve theorem](../uniform-transition/full.tex) only for the region $d\eta\le1$. The argument in the scaling window is self-contained. In particular it uses neither the Hessian computation nor an assumption about the number of global switches. It gives an asymptotically sharp location of the last one. It leaves the exact finite-dimensional location open. There is no numerical cutoff on “sufficiently large” here.

## Proof in the scaling window

In the rest of the proof $1\le A=d\eta\le KL/\log L$, with $K$ fixed. All asymptotic statements are uniform over this range. Put
$$
 n=d-1,\qquad v=1-\eta,\qquad l=\eta/n,\qquad
 \lambda=\frac{2(v-l)}{\log(v/l)},\qquad \kappa=(\lambda L-1)_+ .
$$
Elementary expansion gives
$$
 d\delta=A(2L-\log A+1)+O((A^2+A)/d),\qquad
 D_*=d-M_s=2A-A^2/n,
$$
$$
 \lambda L=1+\frac{\log A}{2L}+O((\log L)^2/L^2+A/d),\qquad
 \kappa D_*=\frac{A\log A}{L}+o(1).
$$

Consider any channel with $D=d-M_2\le D_*$. Pad the input alphabet by unused letters to size $d$. For a random output let $u$ be its posterior on the inputs. Put $x_i=dp_i$, $a_i=x_i-1$, $\beta_i=1-a_i$, and $D_i=\mathbb E_i(1-u_i)$ on active rows, where $\mathbb E_i$ denotes conditioning on input $i$. Use $D_i=1$ on absent rows. Equal row divergences imply
$$
 \mathbb E_i[-\log u_i]=\delta-\log x_i,\quad
 x_i\le e^\delta,\quad \sum a_i=0,\quad
 D=\sum_i D_i.
$$
Indeed $u_i=p_i W_{iY}/q_Y$ and the derivative of mutual information along prior transfers equalizes active row divergences. In particular $1-o(1)\le\beta_i\le2$. Put $h(t)=-t\log t$, $b(t)=t(1-t)$, continuously at zero. Then $d\mathbb E h(u_i)=x_i(\delta-\log x_i)$ and $d\mathbb E b(u_i)=x_iD_i$ with the usual zero conventions.

We reuse the exact loss identity of the full-curve proof. Define
$$
 \theta=dl+\lambda\log v,\quad
 g(t)=b(t)-\lambda h(t)-\theta t,\quad m=-vl,\qquad
 W(u)=\sum_i\beta_i(g(u_i)-m).
$$
Here $|\theta|=O(\eta)$ and
$$g(l)=g(v)=m,\quad g'(l)=g'(v)=\lambda-v-l,\quad D_*/d=dm+\lambda\delta+\theta.$$
For $H(a)=[a-(1-a^2)\log(1+a)]/a^2$ with continuous extensions $H(0)=1/2$, $H(-1)=-1$, the exact identity is
$$
 D-D_* =d\mathbb E W(u)+\sum_i a_i^2 B_i,\qquad
 B_i=D_i+\lambda H(a_i)-\lambda\delta-\theta .
 \tag{1}
$$
This follows by expanding the expectation using $\beta_i x_i=1-a_i^2$.

### Row reserve

Uniformly $B_i\ge\lambda/4$ for large $d$, and $B_i=D_i+O(\lambda)$.
The function $H$ is bounded on $[-1,e^\delta-1]$, is increasing and satisfies $H(e^{-w}-1)\ge1/2-2w/3$. Indeed $H'(a)=2\int_0^1 t^2/(1+at)\,dt$ and $(1+a)H'(a)$ lies below $2/3$ for $a\le0$ and above it for $a\ge0$. If $D_i\ge 2\lambda$, use $H\ge-1$ directly. Otherwise the row is active. Write $w=-\log x_i$. Splitting $-\log u_i$ into $(1-u_i)$ and $u_i$ weighted parts, then using Jensen and $\mathbb E_i[1/u_i]\le d/x_i$, gives
$$
 \delta+w\le D_i(L+w-\log D_i)+D_i .
$$
Here $-t\log t\le 1-t$ and $0\log0=0$. Since $D_i\le2\lambda$, this implies $w\le D_i/\lambda+o(1)$ uniformly, after moving $D_iw$ to the left. Hence $B_i/\lambda\ge1/2+D_i/(3\lambda)-o(1)$.

### Near a vertex

Write $j$ for a largest coordinate, $m_0=u_j$, $\epsilon=1-m_0$ and $\tau=L^{-1/4}$. First suppose $\epsilon\le\lambda/100$. Set $w_j=v$, $w_i=l$ for $i\ne j$, $\Delta_i=u_i-w_i$, $J_i=u_i\log(u_i/w_i)-u_i+w_i$. Taylor's identity gives
$$
 W=\sum_{i\ne j} c_i\Delta_i+\sum_i\beta_i(\lambda J_i-\Delta_i^2),
 \qquad c_i=(\lambda-v-l)(a_j-a_i).
$$
For $i\ne j$, $\Delta_i^2\le2\max(u_i,l)J_i$, and Cauchy gives $\Delta_j^2\le2(\epsilon+\eta)\sum_{i\ne j}J_i$. Thus for large $d$ the sum of weighted squares is at most $.1\lambda\sum_{i\ne j}\beta_i J_i$, using $\eta=o(\lambda)$. Keep $.9\lambda\beta_i J_i$ for each linear term. With $t_i=.9\lambda\beta_i$, exact minimization over $u_i\ge0$ gives
$$
 t_iJ_i+c_i\Delta_i\ge -l t_i(e^{-c_i/t_i}-1+c_i/t_i)
 \ge -\frac{l c_i^2}{2t_i}e^{(-c_i/t_i)_+}.
$$
Crucially, when $c_i<0$, the ratio $(a_j-a_i)/(1-a_i)$ is at most $(1+e^\delta-1)/2$ by $a_j\le e^\delta-1$ and $a_i\ge-1$. Therefore $(-c_i/t_i)_+\le .65L$ for large $d$. Writing $S=\sum a_i^2$ yields
$$W\ge -O(l d^{.65}/\lambda)(S+d a_j^2).$$
The probability of this case with winner $j$ is at most $p_j/(1-\lambda/100)\le 2/d$. Consequently
$$d\mathbb E[W\,\mathbf1_{\epsilon\le\lambda/100}]\ge-o(\lambda)S,\tag{2}$$
since $d l d^{.65}/\lambda^2=O(A L^2 d^{-.35})=o(1)$. For uniform input, the original remainder estimate gives strict positivity unless the posterior is the symmetric vector with high coordinate $j$.

For $\lambda/100<\epsilon<\tau$ the high term $\beta_j g(1-\epsilon)$ is at least $(1-o(1))\epsilon$, since $h(1-\epsilon)\le\epsilon$ and $|\theta|=o(\lambda)$. Use
$$
 g(t)=t[1-t-\lambda L-\theta]+\lambda t\log(dt)
 \tag{3}
$$
on the remaining entries. The total weighted linear part is at least $-2(\tau+\kappa+|\theta|)\epsilon$. The sum of the negative parts in absolute value of $t\log(dt)$ is at most $\epsilon\log(1/\epsilon)$, since the total mass $b$ with $dt<1$ among these entries is at most $\epsilon$ and Jensen bounds this sum by $b\log(1/b)$. After weighting, the resulting loss is at most $2\lambda\epsilon\log(100/\lambda)=o(\epsilon)$. Hence $W>0$ here.

### Mixed and diffuse posteriors

Call a posterior mixed if $m_0\ge\tau$ and $\epsilon\ge\tau$. On entries $u_i\ge\tau^2$, $g(u_i)\ge(1-o(1))b(u_i)$ since $\lambda\log(1/\tau^2)+|\theta|=o(\tau)$ and $1-u_i\ge\tau$. On the rest use (3) and $t\log(dt)\ge-1/(ed)$. The total negative contribution is at most $2(\kappa+\tau^2+|\theta|)+2\lambda/e=o(\tau)$. The largest coordinate alone contributes $\beta_j b(m_0)\ge(1-o(1))\tau(1-\tau)$. Hence
$$
 W\ge (1-o(1))\sum_{u_i\ge\tau^2}\beta_i b(u_i)>0
 \qquad\text{on mixed posteriors}.\tag{4}
$$

The remaining posteriors, with $m_0<\tau$, are called diffuse. For $L^{-2}\le u_i<\tau$, $g(u_i)\ge0$. Use (3) on the smaller entries to obtain
$$
 W\ge-(\kappa+L^{-2}+|\theta|)\sum_i\beta_i u_i-2\lambda/e .
$$
On this event $u_i\le b(u_i)/(1-\tau)$. Thus
$$
 d\mathbb E[\mathbf1_{\rm diffuse}\sum_i\beta_i u_i]\le
 \frac{\sum_i(1-a_i^2)D_i}{1-\tau}\le\frac{D}{1-\tau}.
$$
Also $d\Pr({\rm diffuse})=O(D)$ since $\beta_i\ge1-o(1)$. Now $\lambda D=O(1/\log L)=o(1)$ and $\kappa D=O(1)$. Consequently
$$
 d\mathbb E[\mathbf1_{\rm diffuse}W]\ge-\kappa D-o(1).\tag{5}
$$

### The missing column costs at least one unit

Without a diffuse posterior, (1), (2), (4) and the row reserve force $D\ge D_*$, strictly unless all $a_i=0$ and all posteriors are symmetric vectors. In that case the mean condition forces equal total output mass for each high index, so the square budget gives precisely the symmetric optimizer.

Suppose a diffuse posterior occurs with positive probability. Let $r_i$ be the maximum posterior on row $i$ among used outputs. If some $r_i\le\tau$ then $x_i\le e^\delta r_i$ by $\mathbb E_i\log u_i=\log x_i-\delta$ on active rows, and trivially on absent ones. Thus $a_i^2D_i\ge 1-O(\tau)$ since $D_i\ge1-r_i$. The single corresponding term in (1) after absorbing (2) is at least $1-o(1)$. All other prior terms after absorption are nonnegative.

Otherwise all $r_i>\tau$. Each of the $d$ rows has a maximizing column among at most $d-1$ nondiffuse outputs. Select two rows $i,i'$ sharing such a column. Then $r_i+r_{i'}\le1$. For either selected row, its contribution in (4), after averaging and multiplying by $d$, is at least
$$
 (1-o(1))(1-a_i^2)\mathbb E_i[(1-u_i)\mathbf1_{\rm mixed}\mathbf1_{u_i\ge\tau^2}]
 \ge (1-a_i^2)D_i-o(1).
$$
Indeed, a missed observation either has $u_i<\tau$, or lies at a near vertex where $u_i$ is the high coordinate and $1-u_i<\tau$. The weighted probability of the first case is bounded by
$$
 (1-a_i^2)\Pr_i(u_i<\tau)
 \le \frac{x_i(2-x_i)(\delta-\log x_i)}{\log(1/\tau)}=o(1)
$$
uniformly, since the numerator is bounded. Adding its prior term after absorbing (2) gives $D_i-o(1)\ge1-r_i-o(1)$. Summing just these two rows gives at least $1-o(1)$.

It follows in either case that a competing channel with a diffuse output must obey
$$
 D-D_*\ge1-\kappa D-o(1)\ge 1-\frac{A\log A}{L}-o(1).\tag{6}
$$
This is where the simultaneous output budget matters. If an extra output is permitted the two maximizing columns need no longer collide.

### Sharpness and the last switch

For $1\le A\le kL/\log L$ with fixed $k<1$, (6) excludes all diffuse competitors. The nondiffuse case proves exact uniqueness. For smaller $A$ use the upper branch of the [full-curve theorem](../uniform-transition/full.tex), which fits the square budget for $\eta\le1/d$. This proves the claimed exact regime.

In the whole stated scaling window, the earlier channel with $d-1$ inputs and independent erasure is feasible since $\delta>\log(d/(d-1))$ for large $d$. It gives $M_e=1+(d-2)C/\log(d-1)$, whence
$$
 M_e-M_s=\frac{A(\log A-1)}L-1+o(1)
         =\frac{A\log A}L-1+o(1).
$$
This and the symmetric construction match (6) up to $o(1)$, proving the uniform formula. For $A=kL/\log L$ at any fixed $k>1$ the gain over symmetry tends to $k-1>0$. Taking fixed $k$ on either side of one and using $d\delta\sim2kL^2/\log L$ yields the asymptotic location of $C_*$. The [existing coexistence argument](../square-stability/all.md) identifies a second maximizer there. No claim is made here that the independent erasure channel realizes that maximizer exactly.
