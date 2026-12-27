# More than one unassigned output is impossible at the top

Use [owner.md](owner.md) and its notation, but without the hypothesis of distinct maximizing locations. Assume $4\le A\le .955L$ and the symmetric value at least $1+B_{d-1} C$, as throughout the remaining upper window. Put $B_j=(j-1-1/(j-1))/\log(j-1)$. Consider a full-support contender $M_2\ge M_s$ in a square budget $d\ge425$. Assign each input $i$ to an output maximizing its posterior coordinate $u_i$, with ties broken arbitrarily. We show that at least $d-1$ distinct outputs have been assigned. With fewer than $d$ inputs the earlier unrestricted theorem already applies.

## The tangency test with a wider prior range

Use the [loss identity](four.md) (1) at comparison error $r_0=1/d$, parameter $\lambda=(1-1/n)/\log n$, keeping the actual $\delta$. All $x_i\le1.168$, $\delta<.155$. The prior brackets still exceed $.334$ since the bound of owner.md used only $Q=1/\lambda\ge(5.16/6.05)L$ and $Q\theta\le.059$ besides these bounds.

Write $S=\sum a_i^2$. For a posterior $u$ with largest index $j$, $\epsilon=1-u_j$ and $V=\sum b(u_i)$, we have
$$ W_{r_0}(u)/\lambda\ge -.075 a_j^2\mathbf1_{\{\epsilon\le6/d\}}-
\frac{S}{d}(.122+2w^2 V),\qquad w=L/6.052. \tag{1}$$
Use the small-coordinate proof of owner.md (2). All bounds involving negative slope $b$ still hold because $\frac12\log(n^2vl)$ is now negative. For nonnegative slope one only has $b\le1$, but for $y\ge.5$ its proof gives $F(y)>.205$ by the same endpoints $F(.5)\ge3\log(1.5)-1-.0075$ and $F(4)>.95$. Thus $.168<.832\cdot.205$ suffices. For smaller $y$ (and $x<1$ there) the square completion gives less than $.74\epsilon$, paid by $2w^2 V$.

For the largest coordinate use $c(Q-1)\max(a_j,0)<.86$, $r_0(cQ-1)^2<.062$ and $cQr_0<.015$, from $cQ\le1.005L$ and $e^\delta-1\le1.082(.955L/d)(2L+1-\log(.955L))$. In [the largest-coordinate proof](four.md) for $t<0$ the loss factor is below $.032$. For $0<t\le5r_0$ use $j_0(z)/z\ge j_0(5)/5>.23$, giving factor $.062/[4(.23-.015)]<.075$. From there through $\epsilon=.5$ use concavity of $j_0(z)-(cQ-.5)r_0z$ with endpoints above $.86$, by $j_0(5)-.075>.86$ and $L-\log2-1-.5025L+.25>.86$.

For $y=1-\epsilon\le.5$ use the [tangency argument](../../uniform-transition/full.tex) with $p_0=1/d$, $z=dy-1$. There $0\le d(m-g(s))\le\lambda(y-p_0)$ and $\Delta=G+d(m-g(s))$, so $a_j\le0$ has no loss. The estimate
$$ G/\lambda\ge (y-p_0)[j_0(z)-(cQ-.5)z/d]$$
gives no loss for $z\ge.6$ by concavity and endpoint lower bounds above $.21>.168/.832$. For $0\le z\le.6$ the bracket is at least $.4z$ by the decreasing ratio $j_0(z)/z$. Completing the square gives loss at most $\lambda a_j^2/(4\cdot.832\cdot.4 d)$, covered by the $j$ term in (1) since $V\ge\epsilon\ge1-1.6/d$.

## Removing a union of colliding groups

For any selected inputs $I$, put $t=\sum_{i\in I}u_i$, and $z_j=u_j/(1-t)$ off $I$, zero on $I$, as in four.md. With $V(z)=1-\sum z_j^2$ we have $(1-t)V(z)\le V(u)$ by concavity. Apply (1) to $z$ with weights $1-t$. As in four.md the high winner charge after multiplication by $d$ is at most $.075\cdot1.168/(1-6/d)$ times the sum of $a_j^2$ off $I$. The small-coordinate charge is below $.186 S$ by $w^2 EV(u)<.032$. The prior brackets therefore absorb all losses off $I$. The removal argument of four.md gives
$$1+B_d C-M_2\ge\sum_{i\in I}[(1-\lambda x_i)D_i-\lambda(1+\delta+.186 a_i^2)-\theta]. \tag{2}$$

If at most $d-2$ outputs are assigned, there is a triple assigned to one output or two disjoint pairs, each sharing an output. Take their union as $I$. Within a group of $g=2,3$ rows their individual maxima $m_i$ have sum at most one. Since $D_i\ge1-m_i$ and $x_i\le1.168m_i$,
$$\sum (1-\lambda x_i)D_i\ge g-1-1.168\lambda(1-1/g)$$
using concavity of $s(1-s)$. Thus in either case (2) is at least
$$2-\lambda[1.168+4(1+.155+.186)]-4/n>2-6.61/L.$$
Here $\lambda<1/L$ and $4L/n<.058$.

But the left side is at most $(B_d-B_{d-1})L<1-.9/L$, a contradiction for $L>6$. Indeed for $x\in[d-2,d-1]$ the derivative of $(x-1/x)/\log x$ times $L$ is
$$ (1+1/x^2)L/\log x-(1-1/x^2)L/(\log x)^2
\le(1+1/x^2)(1+2/(x\log x))-(1-1/x^2)/L<1-.9/L.$$
Thus there can be only one unassigned output and one pair when a collision occurs.
