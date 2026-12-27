# Explicit transfer to the unrestricted square problem in large dimensions

For $d\ge3$ write $k=d-2$, $n=k+1$, $L=\log k$, $B=(k-1/k)/L$. Here assume $L\ge15$. Define
$$ a=120/L,\quad z=1/3+\sqrt{1/9+2a},\qquad C_0=\frac{.003}{z^2+.003a}.$$
Then at capacity $0<C\le C_0$ the exact optimum over all channels with at most $d$ outputs at a Shannon-optimal prior is $1+BC$, with the independent-erasure permutation design as the only optimizer up to duplicate rows, inactive rows and relabeling. There is no condition on the marginal probabilities. The assertion holds in particular with both alphabet sizes at most $d$. It uses the [near-saturation comparison](shell.md).

Indeed use the shift $h=20\exp((L-15)/6)$ of that note. Take a contender at least as good as the proposed optimum, write $q$ for its output probabilities, and use likelihoods $r$ with scales $a_j=q_j/C$ on used outputs. Pad unused columns with zero scale and likelihood one. The total cost is one on each row by the divergence equality. The sum of the shifted gains $v_j=a_j E[(r_j-1)^2-h\phi(r_j)]$ is at least $B-h$. Deleting **any two** columns and applying the sublevel bound in shell.md leaves total shifted gain below $B-h-.6/L$. Hence at least $n$ columns have $v_j>.3/L$. Select any $n$ of these. Put $c_j=a_j E\phi(r_j)$ and $H=\max r_j$ in such a column. The increasing ratio $(x-1)^2/\phi(x)$ is below $h$ at $x=\exp(1+L/6)$ since it is at most $6\exp(1+L/6)/L$ there. Thus $Z=\log H>1+L/6$, and
$$v_j\le c_j H/(Z-1),\qquad a_j\le1/\phi(H)\le1/[H(Z-1)],$$
giving $a_j/c_j\le L/[.3(Z-1)^2]\le120/L$. Consequently $A=\sum_{\rm selected}a_j\le a$ and $q_0=1-CA\ge1-Ca>0$ for the remaining output.

On any row write $Z_0=\sum_{\rm selected}a_j(r_j-1)$. Jensen gives $A\phi(1+Z_0/A)\le1$, so $|Z_0|\le z$ by $\phi(1+t)\ge t^2/(2+2t/3)$ for $t\ge-1$. The last bound follows from Jensen for the reciprocal in the integral Taylor remainder. The remaining likelihood $r_0=1-CZ_0/q_0$ thus satisfies
$$|r_0-1|\le .003/z\le .0045.$$
By Taylor expansion with $\phi''(u)=1/u$, its normalized cost $\delta=(q_0/C)\phi(r_0)$ is at most $Cz^2/(1.99q_0)<.002$. Its normalized moment excess $(q_0/C)(r_0-1)^2$ is at most $3\delta$ with strict inequality unless $r_0=1$. The selected columns meet the hypotheses of shell.md, giving the desired upper bound and equality classification. The usual witness with selected output probabilities $C/[(k-1)L]$ and remaining independent output fits since $C_0<.007<(k-1)L/n$.

A larger admissible threshold is obtained by replacing $z$ with any smaller verified upper bound on the positive root of $a\phi(1+z/a)=1$, since the negative displacement is no larger. In the displayed formula with that root require also $.003/z\le.0045$ or check the Taylor estimates separately. No finite-dimensional conclusion below $L=15$ follows from this argument as written.


## A growing explicit alternative

The same proof works with
$$z_1=\min\{z,\,2.5/\log(1+1/a)\},\qquad C_1=.0019/(z_1^2+.0019a).$$
For the positive root test put $b=\log(1+1/a)$. We have
$$1+2.5(e^b-1)/b\ge e^{b/2}(2.5+e^{-b/2})\ge e^{1+.4 b}.$$
The first step uses $2\sinh(b/2)\ge b$. For the second use $2.5>e^{.9}$ if $b\ge1$ and $2.5+e^{-.5}>e$ otherwise. This validates the bound on $Z_0$. Also $z_1^2\ge 2a$ by the same root test and the upper Taylor bound at a positive displacement. Thus $q_0\ge1-.0019/2$ and $r_0\le 1/q_0$ guarantees $(r_0-1)^2\le3\phi(r_0)$ by the increasing ratio. Use $\phi(t)\le(t-1)^2$ to obtain $\delta\le .0019$ without a lower bound on $r_0$. As $C_1\le.0019/(2a)$ the construction fits. Hence the larger of $C_0$ and $C_1$ is certified, with $C_1$ growing as a constant times $\log^2 L$.
