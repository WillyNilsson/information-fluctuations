# More heavy outputs and an obstruction to unrestricted extension

Use [the several-heavy-output theorem](../square7/agent.md), including its notation. We can replace $m\le k/(4L)$ by
$$m\le k/(2L),\qquad k\ge404,\quad L=\log k.$$
All conclusions including the neighborhood exclusion persist. For $d=425$ this includes two through eight heavy outputs. A separate construction below shows why one cannot simply drop the restriction on $m$ in the sharper bound $M_2\le1+B_n C$.

## Joint quadratic bound

As in the previous proof take a contender, reduce the informative part, and write $b=m/k\le .084$, $r=b+1/k\le .515/L<.086$. We have $V_j\le (1+r)k/4<.272k$ and $U\le1+r$, so the maximum $H=ak$ exceeds $.75k$ by the same ratio test. On a row put $w=H/k$. Since $m_j\ge4$,
$$\sum m_j V_j^2\le(\sum m_j V_j)^2/4\le k^2(1+r-w)^2/4.$$
Thus
$$Q/k^2\le w^2+(1+r-w)^2/4+(1+r-2w)/k,$$
using $k(U-1)^2\le k$ and dropping $-2\sum m_jV_j$. This convex upper bound is largest on $[0,a]$ at $a$, since its value at zero is below $.30$ while at $a$ it exceeds $.55$. Consequently
$$(1-k^{-2})\rho\le L\big(a^2+(1+r-a)^2/4+(1+r-2a)/k\big).$$
The final term inside parentheses is below $-.41/k$, absorbing the $k^{-2}$ correction since $a\le1+r<1.086$ and $k\ge404$. In particular
$$\rho<L(a^2+(1+r-a)^2/4).$$

Suppose $a\le1-.47/L$ and put $x=1-a$, $y=x+.515/L$. Jensen on the other coordinates of the maximizing row still gives
$$\rho\ge f(a)=a(L+\log a)+(1+r-a)\log\frac{1+r-a}{1+b}.$$
Hence
$$0>x(1-x)L-x-y\log(1.084/y)-Ly^2/4,$$
using $a\log a\ge-x$ and $y\le.336<1.084/e$. The derivative of the right side in $x$ is $(1-2x-y/2)L-\log(1.084/y)$. For $x\le.15$ the first term exceeds $.58L$ and the logarithm is at most $\log(1.084L/.515)<.43L$ for $L\ge6$. For $.15\le x\le.25$ the first term is at least $.332L$ and the logarithm is below $1.98$. Thus the minimum is at $x=.47/L$, where $y=.985/L$ and $y\log(1.084/y)<.311$. The value there exceeds
$$.47(1-.47/6)-.47/6-.311-.985^2/24>0,$$
a contradiction. Since $f$ increases above $.75$, we have $\rho>L-.47-.47/6-.311>L-.86$.

## Finishing the exchange

Put $s=(H+kU)/k$. For $0\le s\le.5$ use the same split mass estimate
$$\rho\le s(L+\log s)+(1+r-s)\log(k(1+r-s)/4).$$
The derivative in $r$ is less than $L$. At $r=0$ the expression is convex in $s$, with both endpoints equal to $L-\log4$. Hence $\rho\le L-\log4+.515<L-.86$, impossible. Thus $s>.5$, $P>.497k$. In particular $\sum m_j V_j/k<.586$ and each $V_j<.147k$, giving $\sum m_j\phi(V_j)/k\le .586(L-1.91)+.084$. If $H\le.26k$ then
$$\rho\le .26(L-2.34)+1/k+1+.586(L-1.91)+.084<L-.86.$$
Therefore $H>.26k$. The [low-coordinate estimates](../square6/one.md) apply since $P/k>U+.257$. The increasing ratio bound at $.147k$ gives
$$L(V_j-1)^2/\phi(V_j)\le .147kL/(L-2.92)<.497k<P$$
by $\log .147>-1.92$. This proves the claimed extension by exactly the previous exchange, equality and compactness arguments.

## A counterexample to removing the mass restriction

Take $t=2$. Choose $x>4$ uniquely by
$$(n+x)\exp(-T/(n+x))=4,\qquad T=(k-1)L.$$
The left side increases to infinity. At $x=4$ it equals $(1+5/k)\exp(6L/(k+5))<4$.

Start with the reduced symmetric design and independent erasure of weight $x$, so its capacity is $c=T/(n+x)$ and moment $1+B_n c$. Adjoin a deterministic singleton input with its own new output on a disjoint support. Give that input probability $p=4/(n+x+4)=1/(1+e^c)$, preserving the old conditional prior. The new output weights are $n$ ones, $x$ and $4$. The new divergence of an old row is $c-\log(1-p)=-\log p$, equal to the divergence of the singleton, so the new prior attains capacity $C=-\log p$. The moment is $M_2=2+B_n c$, since each disjoint block's prior factor cancels against its marginal factor. Therefore
$$M_2-1-B_n C=1-B_n\log(1+4/(n+x))>1-4/L>0.$$

For example $k=422$ yields $d=425$, $x\approx99.3560$ and excess over the sharper line about $0.46746$. This does **not** refute the full-curve conjecture. The construction uses only $n+1=d-1$ inputs, so the [input-budget theorem](../uniform/unrestricted.tex) already bounds it by the proposed global line with slope $B_{d-1}$.
