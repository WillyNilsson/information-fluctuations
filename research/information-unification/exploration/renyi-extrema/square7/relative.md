# Uniform relative stability up to complete erasure

In [the previous comparison](../square6/README.md), for each fixed $d=k+2\ge425$, $n=k+1$, one can choose $\delta_d>0$ such that
$$q=(1-u,u r),\quad 0<u\le n/(n+1.5),\quad \|r-\mathbf1/n\|_2<\delta_d$$
implies $M_2\le1+BC$ with the same equality classification, where $r$ is a probability vector. This is a relative tolerance independent of $u$, even as $u\to0$. It gives no absolute ball around a vertex.

Any sequence of failures with $r\to\mathbf1/n$ must have $u\to0$ by the previous comparison. On each row put $z_i=W_i/(u r_i)$ on the informative coordinates, $t=r\cdot z$, $V=(1-ut)/(1-u)$. Then $z\ge0$, $ut\le1$, $Ez=\mathbf1$ and
$$F_u(z)=r\cdot\phi(z)+(1-u)\phi(V)/u=c=C/u,\quad
g_u(z)=r\cdot(z-\mathbf1)^2+u(1-t)^2/(1-u).$$
The mean score is $(M_2-1)/u$. At zero delete the second term of each expression. This extension is continuous on bounded sets and smooth near positive contacts since $\phi$ vanishes to second order at one.

Some row has $t\le1$, hence $z_i\le1/r_i$ there and $c$ is bounded. Coercivity of $\phi$ bounds every row on the level surface uniformly. Pass to a limiting $c$, representing each mean and score using at most $n+2$ points by Carathéodory. If $c\to0$, then all $z_i$ and $V$ tend uniformly to one. Taylor expansion gives $g_u\le(2+o(1))c$, excluding failures. Otherwise the limiting law has mean $\mathbf1$, $F_0=c>0$ and $Eg_0\ge Bc$.

At uniform $r$ fix $t$ and maximize the score at fixed $F_0$. For $t>0$ this fixes the entropy of $z/(nt)$, so the [entropy reduction](../square5/fixed.md) again gives entries $H,U,\ldots,U$. At zero take both entries zero. The reduction preserves $Et=1$. In [the exchange identity](../square6/one.md) set $T+\Delta=nc$, omit both terms involving $m$, and use $X+kY=n(t-1)$. This is an algebraic substitution in the expansion. Thus
$$L D-\Delta n(t-1)=knL Y^2-P[J(H,k)+kJ(U,1/k)].$$
Some reduced likelihood exceeds $.75k$ by the same ratio test, giving $nc/k>.75(L-1.29)$. The three lower bounds on $H$ and all low-coordinate estimates in one.md still hold because the common divergence term is now zero. Hence $ED\le0$, forcing equality and $U=1/k,H=k$ on each row. This gives $c=T/n$. At this level the lower bound on $nc/k$ holds without a contender, so the argument gives the row support $g_0(z)\le Gt$, with precisely those permutation contacts.

The contacts span the hyperplane $t=1$ affinely with $\mathbf1$ in the relative interior of their simplex. At each contact $\nabla F_0$ has entries proportional to $(1,-1,\ldots,-1)$ up to permutation, so the level surface has a tangent changing $t$. As in [local stability](../square5/local.md), adjoin two nearby points on opposite sides. Their convex hull with the contacts contains a ball about $\mathbf1$ and a smaller ball persists by smooth continuation. Maximizing the mean score at this barycenter gives bounded supporting affine functions by boundedness of scores and nonnegativity on the ball. Every subsequential limit agrees with $Gt$ on the contacts by the optimal limiting mean and the uniform mixture. It majorizes the score near those contacts by smooth continuation. The transverse tangent forces agreement everywhere as affine functions. Compactness now places every nearby contact close to a limiting one, including contacts of vanishing weight.

At a contact $\nabla(g_0-Gt)=B\nabla F_0$ by $2(k-1)-G=B\log k$ and $2(1/k-1)-G=-B\log k$. For high variation $a$ and low variations $b_i$ the tangent condition is $\sum b_i=a$. The Hessian of the Lagrangian multiplied by $n$ on this tangent space is
$$ (2-B/k)a^2+(2-Bk)\sum b_i^2<0 $$
for nonzero variations, since $\sum b_i^2\ge a^2/k$ and $B>4$. The constrained stationary equations thus have invertible bordered derivative. The implicit function theorem permits at most one contact per neighborhood. For positive $u$ the maximizing law consequently uses at most $n$ distinct rows. It is an actual capacity-achieving channel by the equal-divergence condition and barycenter identity. The [input-budget theorem](../uniform/unrestricted.tex) now gives the line and equality classification. Any original law tying the line is also maximizing and supported on these contacts. This contradicts the failures.

This is a written argument conditional on the cited components. The full square cutoff for arbitrary output laws remains open.
