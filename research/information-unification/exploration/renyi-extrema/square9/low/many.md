# Deleting several columns improves the effective fraction to $1/62$

Let $L=\log(d-2)\ge105$, and keep $k=d-2,\ n=k+1,\ B=(k-1/k)/L$. For $0<C\le L/62$ and no restrictions on marginals, the exact square-channel optimum is $1+BC$ with the equality classification in [transfer.md](transfer.md). This strengthens [fraction.md](fraction.md) in both parameters.

## A sharper total scale bound

The same argument applies to two laws. The first is a contender in the shell claim of [shell.md](shell.md), with $n$ columns and objective $3+E(G-3F)\ge B$. The second is a square-channel contender with $d$ columns, normalized scales $a_j=q_j/C$, total cost one on every active row and $EG\ge B$. In either case
$$ \xi+E(G-\xi F)\ge B\qquad(\xi\ge3). $$
At $\xi=h=20\exp((L-15)/6)$ delete one column from the first law or two from the second. The deletion estimate in shell.md implies that **each** of the $n$ columns of the first law, or **at least** $n$ of the second, has $v_j(h)=a_jE[(r_j-1)^2-h\phi(r_j)]>.3/L$. Select $n$ of them. As in transfer.md, each selected column has maximum $H_j>\exp(1+L/6)$ and
$$ a_j<6 e^{-1-L/6}/L.$$

Set $k'=k-398$, $L'=\log k'>100$, $B'=(k'-1/k')/L'$ and $h'=20\exp((L'-15)/6)>3$. Now delete **any** 399 columns from the first law or 400 from the second, leaving $k'$ columns. Use the same sublevel estimate at $k'$ to obtain
$$
 \sum_{\rm deleted}v_j(h')>B-B'+.6/L'>
 \frac{398(.99)+.6}{L}>\frac{400(.986)}{L}.
$$
Indeed the derivative of $(x-1/x)/\log x$ is greater than $(1-1/\log x)/\log x$ on this range. Thus at most 399 selected columns can have $v_j(h')\le .986/L$. The rest have
$$ \frac{a_j}{c_j}\le \frac{L}{.986(\log H_j-1)^2}\le\frac{36}{.986 L},\qquad c_j=a_j E\phi(r_j),$$
by the same proof as in transfer.md using $v_j(h')$. Combining the estimates gives
$$
 A=\sum_{\rm selected}a_j<\frac{36/.986+399(6)e^{-1-L/6}}L<37/L .
$$

## Combination

For the first law use the proof in fraction.md with $\epsilon=.64$, replacing $.1$ by $.15$ in the negative-axis potential slope, clipping level and upper bound on $\alpha$. Indeed $A<37/L<.36$ excludes an all-low row and $Y\ge cb(b-1)>.27(.27L-1)(1-e^{-L})>1/.15$ on large rows. The intercept of the negative row becomes $7.1+.85w$, still leaving the required $.8(3+w)$ after subtracting $1+.001(1+w)$. The other scalar inequalities there hold already at $L=105$ and improve thereafter by the exponential bounds. Since $1.15(.64)<.8$, the shell conclusion holds.

For the second law, $q_0\ge1-37/62>.4$ and $A<.353$. In the joint Jensen argument $\delta>.64$ would give $Z>.64$ and
$$ 1-\delta\ge .353\phi(1+.64/.353)>.36,$$
a contradiction. The selected columns therefore meet the shell bound and the remaining likelihood pays at most three times its cost. This proves the claimed extension. Its dimension threshold is still extremely high.
