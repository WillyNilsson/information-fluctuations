# Extending the comparison down to a mass ratio of 1.5

With the notation of [one.md](one.md), its conclusion holds for **every real $m\ge1.5$**. Thus the distinguished probability need only be $3/(2d+1)$ or greater. We still require equality of the other output masses. Write $M_2=E\sum_j q_j(W_j/q_j)^2$, with expectation over active inputs. Capacity uses natural logarithms.

It remains to consider $1.5\le m\le n/8$. Write $b=m/k$, $\rho=(T+\Delta)/k$. Use these constants.

| range | lower endpoint $j$ | upper bound $B_0$ for $b$ | upper bound $r$ for $b+1/k$ | $c$ | $h$ | $D_0$ |
|---|---|---|---|---|---|---|
| $3\le m\le n/8$ |3|.126|.129|.55|.361|1.01|
| $1.5\le m\le3$ |1.5|.008|.010|.18|.130|.34|

Suppose the line is met or exceeded. As before some reduced row has $H>.75k$ since $V\le1+n/1.5$. Let $ak$ be the largest $H$. Jensen's inequality for the other entries of that row gives
$$\rho\ge f(a)=a(L+\log a)+(1+b+1/k-a)\log\frac{1+b+1/k-a}{1+b}.$$
On averaging, $E m(V-1)^2\le n$ since $EV=1$ and $0\le V\le1+n/m$. Also $U\le1.13$, so
$$ (1-k^{-2})\rho\le L(a^2+(2-2a)/k+2/k^2) $$
by bounding the three quadratic terms by $(ak-1)^2,k,n$ respectively.

We claim $a>1-c/L$. Otherwise set $x=1-a\in[c/L,.25]$. Since $a\log a\ge-x$,
$$ f(a)-La^2\ge x(1-x)L-x-(x+r)\log((1+B_0)/(x+r)). $$
Indeed $y\log((1+B_0)/y)$ increases up to $(1+B_0)/e>.25+r$. The derivative of the right side is $(1-2x)L-\log((1+B_0)/(x+r))$, positive for $x\le.1$ by $.8L>\log((1+B_0)/r)$ and for $x\ge.1$ by $.5L>\log((1+B_0)/.1)$. At $c/L$ the right side exceeds $c(1-c/6)-c/6-h>.014$ using $(r+c/6)\log((1+B_0)/(r+c/6))<h$. But the quadratic upper bound gives $\rho-La^2<.009$ using $L/k<.015$, a contradiction. Since $f$ increases from $.75$ onward on its domain, evaluation at $1-c/L$ yields
$$\rho>L-c-c/6-h\ge L-D_0.$$

Now put $s=(H+kU)/k$ on any row. If $s\le.6$, concentrating the entire informative mass at one point gives
$$\rho\le s(L+\log s)+(1+1/k+b-s)\log((1+1/k+b-s)/b).$$
The right side decreases in $b$ by $\log t\le t-1$, and is convex in $s$. At $b=j/k$ the endpoint values for $s=0,.6$ are at most
$$ L-\log j+.0175(j+1),\qquad L-.673-.4\log j+.0175(j+1) $$
respectively. Indeed replacing $1-s$ by $1-s+(j+1)/k$ in $y\log(ky/j)$ costs at most $(j+1)(L+1)/k<.0175(j+1)$. Both contradict the lower bound. Thus $s>.6$, $P>.597k$, $V\le1+.269k$.

For $H\le.26k$ one has $\phi(H)/k\le.26(L-2.34)+1/k$ and $\phi(U)\le1$. When $V\le1$, $m\phi(V)/k\le s-n/k\le.39$. Otherwise $\phi(V)\le(V-1)\log V$ gives $m\phi(V)/k\le.404(L-1.30)$ since $1+.269k<e^{-1.30}k$. Summing gives strictly less than $L-D_0$ for $L\ge6$. Thus $H>.26k$ and the low-coordinate proof in one.md applies unchanged.

Finally the increasing ratio $(V-1)^2/\phi(V)$ (value 2 at 1) times $L$ is bounded above by
$$ L(1+.269k)/(\log(1+.269k)-1)<.272kL/(L-2.32)<.597k<P.$$
This pays the common term in the exchange identity strictly unless $V=1$, completing the same equality argument. The low-coordinate Taylor ratio at $U=l$ is interpreted by continuity as $1/(2l)$.

This comparison is uniform in capacity and dimension over the stated family. It does not resolve the unrestricted 425 question.
