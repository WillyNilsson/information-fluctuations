# Finite rigidity at the proposed erasure marginal

Let $d=k+2$, $n=k+1$, $k\ge423$, $L=\log k$, $T=(k-1)L$, $B=(k-1/k)/L$, $G=(k-1)^2/k$. Let $0<u\le n/(n+4)$, $C=uT/n$ and fix the output law
$$ q=(1-u,u/n,\ldots,u/n).$$
For **every single row** $W$ at divergence $D(W\Vert q)=C$, with $t=1-W_0$, the following supporting inequality holds:
$$ \sum W_j^2/q_j\le1+Gt.$$
Equality requires $W_0=1-u$ and the remaining likelihoods to be a permutation of $(k,1/k,\ldots,1/k)$. Thus at the prescribed marginal, averaging gives exactly the desired bound $M_2\le1+BC$ independently of input budget, with unique active structure up to splitting. This only treats a fixed output marginal.

## Reduction to three likelihoods

Put $m=n(1-u)/u\ge4$. For fixed $t>0$ the divergence fixes the entropy of the conditional law on the $n$ equal-mass outputs. Its largest squared norm occurs at one high and $k$ identical low entries. Here is a proof. At a positive entropy maximizer of the squared norm there are no zero cells: for unequal positive entries $a>b$ introduce a cell of size $s$ at zero, paying from $b$, then move mass from $b$ to $a$ to restore entropy. The required transfer is asymptotic to $s\log(1/s)/\log(a/b)$ by the mean value theorem, giving a net increase. For a uniform law on a proper support of size at least two, first scale the old support by $1-s$ to introduce the new cell, then separate two old equal entries by opposite shifts of size $h$ to restore entropy. Taylor expansion gives $h^2\asymp s\log(1/s)$, again strictly improving the squared norm. At an interior nonuniform maximum the entry equation is $2x-\lambda\log x=\text{constant}$, with $\lambda>0$ and exactly two roots. Two copies of the upper root would admit their difference as tangent direction with positive constrained second variation $2-\lambda/x$, impossible. Uniform and deterministic endpoints have the same asserted form.

Write $V=W_0/(1-u)$, $H\ge U$ for the high and low likelihoods after this maximization. With $\phi(x)=x\log x-x+1$ we have
$$ H+kU+mV=n+m,\qquad \phi(H)+k\phi(U)+m\phi(V)=T. \tag{1}$$
In fact $V<2$. Feasibility implies $F(t)=D_{\rm bin}(t\Vert u)+t\log n\ge C$ even at $t=0$. Now $F(0)/u=(1+m/n)\log(1+n/m)$ decreases with $m$ and at four is less than $T/n$: use $\log(1+n/4)\le L-1$ and $6L<n+4$. At $t=u(1-3/n)$ use $D_{\rm bin}(t\Vert u)\le (u-t)^2/[u(1-u)]=9u/(nm)+9u/n^2$ by $\log x\le x-1$. Hence $F(t)<C$ at that test point since $(n-3)\log n+9/4+9/n<(n-2)L$. Convexity now forces $t>u(1-3/n)$, so $V<1+3/m<2$.

## Row inequality

Put $l=1/k$, $J(x,y)=x\log(x/y)-x+y$. The function
$$f(x)=(x-1)^2-B\phi(x)-G(x-1)$$
has $f'(k)=f'(l)=0$. Since $BT=nG$ and $f(k)+kf(l)=0$, multiplying the difference of the two sides by $n/u$ reduces to bounding
$$ (H-k)^2-BJ(H,k)+k[(U-l)^2-BJ(U,l)]+m[(V-1)^2-B\phi(V)]\le0. \tag{2}$$
The last bracket is nonpositive with equality only at 1, since $\phi(V)\ge(V-1)^2/4$ on $[0,2]$ and $B>4$.

We have $H<1.2k$ and $U<.1k$ by $\phi(H)\le T$, $\phi(U)\le T/k$, substituting the proposed upper bounds ($L>6$). If $U\ge2$ then $BJ(U,l)\ge B U(L-1)$, so $k[BJ(U,l)-(U-l)^2]>k^2$ by $U<.1k$, settling (2). For $U\le2$, $\phi(U)\le1$ and $m\phi(V)\le m|V-1|\le H+k+1$. Thus $T\le H\log H+2k+2$, which forces $H>.67k$ since $.67\log(.67k)+2+2/k<(1-1/k)L$.

If $.25\le U\le2$, then
$$ k[BJ(U,l)-(U-l)^2]\ge k[B(.25)(L-1-\log4)-4]>.13 k^2>(H-k)^2.$$
For $l\le U\le.25$, we have $|H-k|\le k(U-l)$. Indeed if $H\ge k$, equation (1) gives $L(H-k)\le k[\phi(l)-\phi(U)]\le kL(U-l)$. If $H<k$, then $(L-.41)(k-H)\le m\phi(V)\le k-H+k(U-l)$, which suffices. The ratio $J(U,l)/(U-l)^2$ is decreasing in $U$ by integrating $1/x$ in the Taylor remainder. At $.25$ it is at least $4(L-1-\log4)$, so $k[BJ(U,l)-(U-l)^2]\ge2k^2(U-l)^2$.

Finally if $0\le U<l$, then $H<k$ and
$$(L-.41)(k-H)\le k(L+1)(l-U)+(k-H)+k(l-U)$$
since the average of $-\log x$ on $[U,l]$ is at most $L+1$. Thus $k-H\le2k(l-U)$ and $J(U,l)\ge k(l-U)^2/2$ more than pays for both squares. This proves (2), with equality only at the claimed values. The mixture weights of the $n$ different high positions are necessarily uniform by balance.

## Coverage of the proposed line

The range $m\ge4$ includes every capacity at which the proposed reduced line could win. Indeed $C_4=T/(n+4)$ has deficit
$$\log d-C_4=\log(1+2/k)+6L/(k+5).$$
At symmetric error $3.4/d$ the deficit is at least $(3.4/d)(2L-\log3.4+1-3.4/d)$, strictly larger for $k\ge423$. Thus at $C_4$ the symmetric moment deficit from $d$ is less than $6.8$, while the line deficit is $7-(29k+1)/(k(k+5))>6.8$. At full capacity the line is also strictly lower since $d-1-B\log d\ge1-2/L>0$. Between these endpoints the symmetric moment is concave in capacity: its derivative $2d(v-l')/\log(v/l')$, with $v=1-\eta$, $l'=\eta/(d-1)$, increases with $\eta$ whenever $v/l'-1>dv\log(v/l')$. This holds since $v/l'\ge(d-3.4)(d-1)/3.4$, and $(z-1)/\log z$ is increasing and already exceeds $d$ at this lower bound (use $\log z\le2\log d$ there). Hence the symmetric design strictly beats the line on that whole interval.
