# An explicit fraction of log capacity, with $L\ge200$

This argument replaces the last threshold in [wide.md](wide.md) by **200**. It uses a different, much wider shell and enforces the lower cost through a joint Jensen estimate.

Use $k=d-2,\ n=k+1,\ L=\log k\ge200,\ B=(k-1/k)/L$. For $0<C\le L/200$ the largest square-channel moment under a capacity-achieving prior is $1+BC$, with the independent-erasure permutation optimizer and the equivalences in [transfer.md](transfer.md). No condition on the marginals is imposed.

## The shell

We prove the claim of [shell.md](shell.md) at $h_0=3,\ \epsilon=.7$. The deletion shift $h=20\exp((L-15)/6)$ still applies and the proof of existence is unchanged. For each column its gain at $h$ is greater than $.6/L$. With the notation of transfer.md the same argument gives
$$ a_j/c_j<60/L,\qquad A=\sum a_j<60/L\le.3 .$$
In fact the constant $.3$ used in the deletion transfer is replaced by $.6$ here. Thus no row can be all-low, since all row costs are at least $.3$. There is no need for the retained count.

For the ordered count use [fifteen.md](../../uniform-high/fifteen.md) with the following changes. Write $P$ for the comparison potential there, using $P(-w)=.9+.1w$ on the negative axis. In the presence of a negative row clip $d_s$ to at most $.1$ by increasing the initial shift where needed on every small nonnegative first row $s<B/L^2$. No adjustment is needed for $s\ge B/L^2$, since $b=H/s>.27L$ gives $Y\ge cb(b-1)>10$, with $c=(1-e^{-L})/L$. Thus the ordered residual against a negative partner is at least that at zero for any nonnegative first row, since $\alpha+.1-d_s\ge0$. Every high is at least $e$ if a negative row is present, by the switch and its row cost $.3$.

All rows with $s>3$ use the original formulas in fifteen.md, including the small-row bound with shifts allowed to increase as above. The corresponding $\alpha$ are at most $.1$. Indeed the small-row choice satisfies $\alpha^2\le(7/6)^2(.96)(s+1)/(LB)$, while the large-row choices are bounded by $1/Y$. The potential is unchanged for nonnegative partners.

On every row with $s\le3$ take
$$ f=4,\qquad \alpha=100L/B<.1,\qquad w=(-s)_+.$$
We need the bound
$$ R_s(t)-P(s)+P(t)\ge.8(3-s)_+ $$
with strictness at $s=3$. The starting intercept $2f-s-P(s)$ is at least $4.1$ at $0\le s\le3$ and is $7.1+.9w$ at $s<0$.

For $0\le s\le3$ the loss $d_s(W_t+jz_t)$ at admissible nonnegative partners is at most $60L$. Indeed at $H<e$ use $j\ge200,\ z_t\le H-1,\ W_t\le2z_t$, and $X\ge H-1$. At $e\le H<e^2$ use $j\ge200,\ W_t\le14,\ X\ge e-1$, and above that range $\lambda+1\le2A_H$ suffices in the notation of shell.md. The second loss bound for $t>2$ is $2.07 L f^2/(t-2)$ exactly as in fifteen.md. For $s<0$, the estimates of [dual.md](../../uniform-high/dual.md) scale by $16/.49$ since only $f^2$ enters the loss. This gives a loss below $13L$ even against the negative self-partner, and a bound $34L(1+w)/(t-2)$ for $t>2$.

Through $t=B/5$ the term $\alpha(B-t)\ge80L$ suffices. Above $B/5$ the loss is at most $.001(1+w)$. Above $B$ we may spend a further one from the intercept since
$$ 1-u-100Lu+.8Bu^2/(2L+1)>0,\qquad u=1-B/t , $$
by the negative discriminant $(1+100L)^2<4(.8)B/(2L+1)$ for $L\ge200$. This uses the original lower bound on $P(t)/t$. The claimed slack follows.

The count thus gives $B\ge\bar s+E\alpha(\bar s-B)+.8E(3-s)_+$, and $.8>(1+.1)(.7)$ forces $s>3$ everywhere. This proves the shell claim by the same saturation and classification argument.

## Joint Jensen transfer

Use the deletion of any two outputs from transfer.md, so the sum of the $n$ selected scales satisfies $A<120/L\le.6$. The remaining mass is $q_0=1-CA\ge.4$, hence $0\le r_0\le2.5$. Put $\delta=(q_0/C)\phi(r_0)$ and $Z=\sum_{\rm selected}a_j(r_j-1)$. Then
$$ \delta\le (q_0/C)|r_0-1|=|Z|,\qquad 1-\delta\ge A\phi(1+Z/A). $$
The first inequality follows by convexity separately on either side of one on $[0,2.5]$, and the second by Jensen. If $\delta>.7$ then $Z>.7$ since $Z\ge-A\ge-.6$. Hence
$$ 1-\delta\ge .6\phi(1+.7/.6)>.30 $$
by decrease in the scale, a contradiction. Thus the enlarged shell always applies, and the remaining likelihood pays at most three times its cost by the Taylor bound. Equality and the witness are as in transfer.md.
