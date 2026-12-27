# A global comparison over a family of output laws at every d from 425

Working result extending [fixed-marginal rigidity](../square5/fixed.md). Put $d=k+2$, $n=k+1$, $k\ge423$, $L=\log k$, $l=1/k$, $T=(k-1)L$, $B=(k-l)/L$, $G=(k-1)^2/k$. Consider any channel at a Shannon-optimal prior of positive capacity $C$ whose output law, up to permutation, is
$$q=(m,1,\ldots,1)/(n+m),\qquad m\ge n/8.$$
There is no input bound. In particular the distinguished probability may be **any** value in $[1/9,1)$, independently of $C$. Then $M_2\le1+BC$ with equality only at $C=T/(n+m)$ for the reduced symmetric design with independent erasure, up to inactive and duplicate rows. At the limiting degenerate output law the claim about positive capacity is vacuous.

## Exchange identity

Condition on an active input. Maximize its squared likelihood at fixed common entry and fixed row divergence $C$ as in the entropy reduction in the fixed-marginal proof. The conditional likelihoods on the other outputs may then be taken as $H\ge U$ with multiplicities one and $k$ respectively. Let $V$ denote the common likelihood. Include the case $H=U=0$. This operation need not preserve all column means. It preserves the common one, which suffices. With $\phi(t)=t\log t-t+1$ and $J(t,y)=t\log(t/y)-t+y$, write
$$H+kU+mV=n+m,\quad \phi(H)+k\phi(U)+m\phi(V)=(n+m)C=T+\Delta.$$
Put $X=H-k$, $Y=U-l$, $P=H+kU-1-l$, $J_*=J(H,k)+kJ(U,l)+m\phi(V)$. Then $\Delta=L(X-kY)+J_*$. Define
$$D=(H-1)^2+k(U-1)^2+m(V-1)^2-B(T+\Delta)-G(X+kY).$$
The average of $X+kY=m(1-V)$ vanishes. Thus $E D\ge (n+m)(M_2-1-BC)$. Expansion at the permutation entries gives $D=X^2+kY^2+m(V-1)^2-BJ_*$. Subtracting a second centered term gives the identity
$$LD-\Delta(X+kY)=knL Y^2+mL(V-1)^2-PJ_*.\tag{1}$$
Crucially $\Delta$ is common to all rows even when the distinguished probability is far from the erasure prescription. It suffices to show the right side is nonpositive.

## Bounds from a contender

Assume $M_2\ge1+BC$. The ratio $(x-1)^2/\phi(x)$ is increasing (use the integral remainder for $\phi$) and at $.75k$ is below $B$, since $\log(.75)>-.29$ and $.75L<(1-k^{-2})(L-1.29)$ for $L\ge6$. Thus some likelihood after the reduction exceeds $.75k$. Since $V\le1+n/m\le9$, it is an informative likelihood. Consequently every row satisfies
$$ (T+\Delta)/k>.75(L-1.29).$$


Here are uniform lower bounds for the high on each row.
* For $U\le2$, $H>.26k$. Otherwise $\phi(H)/k\le .26(L-2.34)+1/k$, $\phi(U)\le1$, and $m\phi(V)/k\le1.49$. Indeed for $V\le1$ it is at most $(H+kU-n)/k\le1.26$, while for $V>1$ it is at most $(n/k)\phi(9)/8$ by convexity. The sum is below $.75(L-1.29)$.
* For $2<U\le2.5$ we have $V<1$, $H>.20k$: otherwise the sum is at most $.20(L-2.60)+1/k+1+1.70$.
* For $2.5<U\le3$ similarly $H>.06k$, since the contrary gives at most $.06(L-3.81)+1/k+1.30+2.06$.

These comparisons use convexity of $\phi$ on the indicated intervals and hold already at the conservative bounds $k\ge423,L\ge6$. Thus $P> .257 k>6L$ on every row (including $U>3$). The ratio estimate at 9 gives $(V-1)^2\le6\phi(V)$, so the common term in (1) is paid by $Pm\phi(V)$.

## Low coordinates

We show $P J(U,l)\ge nL(U-l)^2$, strictly unless $U=l$. For $U\le.1$ the Taylor remainder ratio $J(U,l)/(U-l)^2$ is decreasing in $U$, hence at least $10(L-3.31)$, which suffices by $P>.257k$.

For $.1\le U\le2$, use $P/k>U+.257$ and $J(U,l)\ge U(L+\log U-1)$. It suffices that
$$.257(L+\log U-1)>U(1-\log U)+UL/k.$$
For $U\in[.1,.25]$ the left exceeds $.257(6-3.31)$, the right is at most $.25(1+1.39+L/k)$. For $U\in[.25,.5]$ the left exceeds $.257(6-2.39)$, the right is at most $.5(1+.70+L/k)$. For $U\in[.5,2]$ use $.257(6-1.70)>1+2L/k$. Here $L/k<.015$. For $2<U\le2.5$ replace $.257$ by $.197$ and use $.197(6-.31)>2(1-.69)+2.5L/k$. For $2.5<U\le3$ use $.057(6-.09)>2.5(1-.91)+3L/k$. For $U>3$, $P/k\ge U-1.01/k$ and $(1-1.01/(3k))(L+.09)>(1+1/k)L$ suffice.

Thus (1) is nonpositive, with equality requiring $V=1$, $U=l$, $H=k$. Equality in the entropy reduction and the original column means now give the asserted classification. This rules out competitors in the whole stated family but does not yet exclude small distinguished probabilities or unequal masses among the other outputs.
