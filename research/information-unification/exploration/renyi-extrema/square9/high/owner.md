# Distinct maximizing posterior locations force the symmetric bound

Fix $d\ge425$, $n=d-1$, $c=d/n$, $L=\log d$. In a square channel with a Shannon-optimal prior of full support write $u_{ij}=\Pr(X=i\mid Y=j)$ for the posterior. Suppose there is a way to assign each input to a different output attaining the maximum of $u_{ij}$ over $j$. Ties are allowed. This hypothesis implies all $d$ outputs are used.

Write $r=A/d$ for the symmetric error probability at the given capacity and $M_s$ for the symmetric second likelihood moment. For
$$4\le A\le .955L,$$
we claim $M_2\le M_s$, with equality only at symmetry up to label permutations. The assignment need not match the largest posterior entry within each column.

Together with [the unrestricted arc through 4](four.md), this forces any strict counterexample above the [candidate crossing](../../square8/window.md) to have a collision of maximizing locations on every assignment. Indeed the earlier input theorem treats deficient input support. Below we check that the crossing has $A<.955L$. No assertion for collision channels is made by this note.

This is a computer-assisted working argument, using [finite rational tests](owner.py) for three scalar estimates.

## The crossing bracket

Write $k=d-2$ and $B_*=(k-1/k)/\log k$. At $A=.955L$ use [the earlier comparison](../../square8/uniform.md) with $B_*L>k-1/k+1.98/L$ and $B_*L<d-1.65$ by $B_*\log(d/k)\le2/\log k$. Then
$$1+B_* C-M_s>
-1-.003+1.98/L+.955(\log(.955L)-1)-(.955L)^2/(d-1)
+1.65\cdot .955(2L+1-\log(.955L))/d.$$
To check that the last two terms combined increase, write them as $-e^{-L}h(L)$ with $h=.955^2 cL^2-1.65\cdot.955(2L+1-\log(.955L))$. We have $h-h'\ge.955^2(L^2-2L)-1.65\cdot.955(2L-1+1/L)>0$ for $L\ge6$. The preceding terms are increasing as well. At 425 the lower bound is above $.007$, proving the claim by the unique crossing.

## Notation and budgets

Use equation (1) of [four.md](four.md) with the actual error, writing $\delta=L-C$, $v=1-r$, $l=r/n$, $\lambda=2(v-l)/\log(v/l)$, $Q=1/\lambda$, $\theta=dl+\lambda\log v$, $m=-vl$,
$$x_i=dp_i,\quad a_i=x_i-1,\quad \beta_i=1-a_i,\quad H(a)=\frac{a-(1-a^2)\log(1+a)}{a^2}.$$
Here $p_i$ is the prior and $H(0)=1/2$. Let $u$ be the random posterior, $D_i=E[1-u_i\mid X=i]$ and $D=d-M_2=\sum D_i$. For
$$g(t)=t(1-t)+\lambda t\log t-\theta t,\qquad W=\sum_i\beta_i(g(u_i)-m),$$
the exact difference is
$$ (M_s-M_2)/\lambda=d E W/\lambda+\sum_i a_i^2 [H(a_i)-\delta-Q\theta+QD_i]. \tag{1}$$
Assume $M_2\ge M_s$, so $D\le2A$. For each output write $Y=d\Pr(\text{output})$ and let $i$ be its assigned input. Since $E[-\log u_i\mid X=i]=\delta-\log x_i$, its assigned entry $m_i$ satisfies $Y m_i\le x_i\le e^\delta m_i$. In particular $Y\le e^\delta$, and $D_i\ge1-m_i$.

Here are bounds used below. Put $w=L/6.052\ge1$, $P=e^\delta-1$ and $B=d(L-\frac12\log A)/(d-1-A)$.
$$\begin{gathered}
\delta\le r(2L+1-\log A)<.155,\quad P<.168,\quad r<.01361,\\
Q\ge(5.16/6.05)L,\qquad cQ\le B\le1.017(L-\tfrac12\log A),\\
cQr<.072,\quad (cQ-.5)r<.065,\quad Q\theta\le r(B-1)<.059,\\
r(cQ-1)^2<.247,\qquad c(Q-1)P<.712,\qquad
w^2e^\delta 2r<.032.
\end{gathered}$$
For the lower bound on $Q$ use $Q\ge L-\frac12\log(.955L)+\frac12\log((1-1/d)(1-r))$ and divide by $L$. For the upper bounds use $B$ and $P\le\exp[r(2L+1-\log A)]-1$, including $c(Q-1)P\le (B-1)P$. The right sides involving $r$ or $P$ increase up to $A=.955L$ and then decrease with $L$ by differentiation, so evaluate at $d=425$. For detail, $-\partial_{\log A}B\le.509$, $B>5.16$, and $\partial_{\log A}\log[r(2L+1-\log A)]>.91$. At $A=.955L$ we have $dB/dL\le1.017$, $d\log r/dL=1/L-1$, and $d\log[r(2L+1-\log A)]/dL\le 1/L-1+2/(2L+1-\log(.955L))$. In addition $c(Q-1)P<.655$ from $d=500$ onward and $cQ<5.6$ for $425\le d\le500$ (use $A\ge4$).

## Prior cost

The bracket in (1) exceeds $.334$ if $a_i<0$, and exceeds $.360+.17\log x_i$ if $a_i\ge0$. Use $H\ge-1$ if $D_i>.36$. Otherwise write $z=-\log x_i$. As in four.md use $z+\delta\le D_i(.03+L+z-\log D_i)$. A tangent of $-t\log t$ at $t_0$ gives
$$ QD_i\ge(z+\delta-t_0)/(1+(z+b)/5.16)$$
where $b\ge-.08-\log t_0$. This uses the lower bounds $Q\ge(5.16/6.05)L$ and $Q\ge5.16$, and $z-.97-\log t_0\ge0$ for our choices. A negative numerator can always be replaced by zero. After subtracting $\delta$ use the worst value $.155$. For $z\le0$ take $t_0=.005,b=5.22$, giving $H-\delta-Q\theta+QD_i\ge.5-2z/3-.214+.496(.15+z)_+>.360-.17z$. For $z>0$ take the maximum over
$$ (t_0,b)\in\{(.02,3.833),(.05,2.916),(.1,2.223),(.2,1.530)\}.$$
The rational check uses intervals of width $.004$ up to four, bounding $H$ at the right and the remaining bound at the left. From four onward use $H\ge-1$. Exponentials use two Taylor sums of degrees 50 and 51.

## Amortizing the small coordinates

For a fixed posterior let $j$ be the index of its largest entry, $\epsilon=1-u_j$, $s=\epsilon/n$, $G=g(1-\epsilon)+ng(s)-dm$, $\Delta=g(1-\epsilon)-g(s)$ and $V=\sum u_i(1-u_i)$. In particular $V\ge\max(\epsilon,2\epsilon(1-\epsilon))$ and $dEV=\sum x_iD_i\le2Ae^\delta$. Decompose
$$ W=G-a_j\Delta+\sum_{i\ne j}\{(1-a_i)[g(u_i)-g(s)]-g'(s)(u_i-s)\}.$$
The smaller-coordinate sum vanishes at $\epsilon=0$. Each summand is bounded below by
$$ -\lambda(a_i^2/d)(K_i+2w^2 V),\qquad
K_i=\begin{cases}.070 & a_i\ge0,\\ .122 & a_i<0.\end{cases} \tag{2}$$
The extra cost averages to less than $.064$, since $w^2EV<.032$. Thus the remaining prior budget per $a_i^2$ exceeds $.148$ for negative $a_i$ and $.226+.17\log x_i$ otherwise.

We prove (2). Write $x=u_i/s$, $a=a_i$, $\alpha=Qs$, $b=g'(s)/\lambda=1+\log\epsilon-\frac12\log(n^2vl)-2\alpha$, $R=J(x,1)-\alpha(x-1)^2$, with $J(x,y)=x\log(x/y)-x+y$. Then $\alpha<.015\epsilon$, $b<.32$, and
$$-b\le -\log\epsilon-1+\tfrac12\log w+
\begin{cases}.882&\epsilon\le.1,\\.908&\epsilon>.1.\end{cases}$$
For $x<1$, $R\ge (1-2\alpha)J(x,1)\ge(.5-\alpha)(x-1)^2$. For $x=1+y>1$, $R=yF(y)$ with
$$F(y)=j_0(y)-\alpha y,\qquad
j_0(y)=\frac{(1+y)\log(1+y)-y}{y}.$$
It is concave in $y$ and positive on the allowed interval $0<y\le\min(n-1,n(1-\epsilon)/\epsilon-1)$. There $\alpha y\le Qy/(n+y)$, and for $y\ge4$
$$ F(y)\ge \log y-1-Qy/(n+y).$$
On $[4,n]$ the last lower bound takes its minimum at an endpoint by its logarithmic derivative, so it exceeds $.32$. On $[.5,4]$ use concavity and $F(.5)>.20$, $F(4)>.95$. On $(0,.5]$ Jensen gives $F(y)\ge(3/7-.015)y$. In particular at $a=0$ the summand is strictly positive unless $x=1$.

For $a\ne0$ the loss divided by $\lambda a^2/d$ is
$$ c\epsilon\,[ab(x-1)-(1-a)R]/a^2.$$
When $b\ge0$, the loss is nonpositive for $x\ge1.5$ by $.168\cdot.32<.832\cdot.20$. Otherwise completing the square gives an upper bound $1.003\epsilon\cdot.32^2/[4\cdot.832(3/7-.015)]<.08\epsilon$.

### Positive deviations

For $b<0,x<1$ only $a>0$ needs consideration. Put $B_0=-b$. The conjugate of $J(x,1)$ and $e^{-t}-1+t\le t^2/(2+2t/3)$ for $t\ge0$ give the upper bound
$$ \frac{c\epsilon B_0^2}{2[(1-2\alpha)(1-a)+aB_0/3]}.$$
The exponential bound follows on multiplying by $(2+2t/3)e^t$ and comparing series. The expression increases in $B_0$. For $\epsilon>.1$ use $B_0/w\le2.212$ up to $.2$ and $B_0/w\le1.52$ above $.2$ by $\log w\le w-1$. The bound is below $3.2w^2\epsilon$ and $2w^2\epsilon$, respectively, so $2w^2 V$ suffices.

For $\epsilon\le.04$ replace $B_0$ by $-.118-\log\epsilon+.5\log w\ge3$, giving an upper bound $.504\epsilon(-.118-\log\epsilon+.5\log w)^2$. Put $z=w^2\epsilon$. Since $\log w\le w-1$, subtracting $2w^2V$ leaves at most
$$ z[.504\max(-.118-\log z,2.5)^2-3.84]<.070.$$
Differentiate to check the maximum at $-.118-\log z=1+\sqrt{1+3.84/.504}$. For $.04<\epsilon\le.1$ the replacement is still at least $2.18$. The coefficient $.504$ becomes $.529$, and $(-.118-\log\epsilon+.5\log w)/w\le-.118-\log\epsilon$. The remaining bound divided by $w^2$ is at most $\epsilon[.529(-.118-\log\epsilon)^2-3.6]$, but one needs an unscaled bound. In fact for the unscaled difference
$$\epsilon[.529(-.118-\log\epsilon+.5\log w)^2-3.6w^2]$$
the derivative in $w$ is negative throughout $w\ge1$. At $w=1$ the maximum is at $.04$ by differentiation, below $.060$.

### Negative deviations

For $b<0,x=1+y>1$ take $a=-t$, $0<t\le1$. The loss is
$$ c\epsilon (y/t)[-b-(1+1/t)F(y)].$$
For $\epsilon\le.1$ use $F_0=j_0(y)-.0015y$ up to $y=50$, and $F_0=j_0(y)-.1014Ly/n$ beyond that, both lower bounds. Subtract $2w^2V\ge3.6w^2\epsilon$. Maximizing over $\epsilon>0$ with $F_0$ fixed gives the upper bound
$$1.003 e^{-2+.882}(y/t)e^{-(1+1/t)F_0}\sqrt{w}\,e^{-3.58w^2 t/y}.$$
Here $3.6/1.003>3.58$. Maximizing over $w>0$ gives
$$ .1314(y/t)^{5/4} e^{-(1+1/t)F_0}.$$
For $0<y\le50$ maximize over $F_0/t>0$, using $\max z^{5/4}e^{-z}=(1.25/e)^{5/4}$. The result is bounded by
$$ .0498 e^{-F_0}(F_0/y)^{-5/4}<.122.$$
The [rational check](owner.py) proves the last inequality on 420 intervals by the increase of $F_0$ and decrease of $F_0/y$. From 50 through $n-1$, $F_0>1.25$ by concavity and endpoint evaluation. Hence the previous bound with coefficient $.1314$ is maximal at $t=1$. The logarithmic derivative of $y^{5/4}e^{-2F_0}$ times $y$ equals $-.75+2\log(1+y)/y+.2028Ly/n$, convex and negative at 50. Its maximum value for the original function thus occurs at an endpoint. At 50 use $F_0>2.93$ and at $n-1$ use $F_0\ge\log n-1-.1014L$. Both bounds after multiplication by $.1314$ are below $.122$.

For $\epsilon>.1$ use $-b\le B_1+.5\log w$, where $B_1=2.212$ up to $.2$ and $1.52$ thereafter. Completing the square in $1/t$ bounds the loss divided by $w^2\epsilon$ by
$$ \frac{1.003 y (B_1+.5\log w-F(y))_+^2}{4w^2 F(y)}.$$
For $y\le30$ replace $F$ by $F_1=j_0(y)-.015y$. Then $(B_1+.5\log w-F_1)_+/w\le\max(B_1-F_1,.5)$. The rational check bounds the resulting expression by $3.2$ and $2$, respectively, using the increase of $F_1$ and decrease of $F_1/y$. For these tests logarithms are bounded below by the first 12 terms of the positive series for $2\operatorname{atanh}((x-1)/(x+1))$ after extracting powers of two. Positive exponentials are bounded below by partial sums.

Finally on $[30,n]$ the earlier bound $\log y-1-Qy/(n+y)$ gives both $F>1.94$ and $F\ge.48\log y-1$, the latter because $y/[(n+y)\log y]$ is increasing there. Positive loss requires $2F\le2.212+.5\log w$, so $w>28$ and $y\le81w^{.521}$. Hence the bound is at most
$$1.003\cdot81 w^{.521}(2.212+.5\log w)^2/(4\cdot1.94 w^2)<2$$
by monotonicity. This proves (2).

## Largest coordinate

Put $t=\epsilon-r$ and $\kappa=v+l-\lambda$. As in four.md,
$$ G/\lambda=J(\epsilon,r)+J(1-\epsilon,v)-cQt^2,$$
$$ \Delta/\lambda=cQ\kappa t+J(1-\epsilon,v)-J(\epsilon,r)/n-Q(1-1/n^2)t^2.$$

### Peaked outputs

For $\epsilon<r$, $\Delta\le0$, and the same quadratic estimate as in four.md gives
$$\Delta^2/(4\lambda G)\le r(cQ-1)^2/[2(1-2cQr)]<.145.$$
Only negative $a_j$ can lose here. Averaging over all such outputs where $j$ wins, their total scaled mass is at most $x_j/(1-r)\le 1/(1-r)$ when $a_j<0$. The total charge for this index is thus less than $.148a_j^2$, even without using distinct assignments. For clarity below, instead charge it to the assigned input of each output separately. When $j$ is itself assigned, the same bound applies since $Y\le x_j/(1-r)$.

For $r<\epsilon\le5r$ we have $0<\Delta\le c(1-\lambda)t$ by four.md. With $z=t/r$ and $a=\max(a_j,0)$,
$$ (G-a_j\Delta)/(\lambda t)\ge j_0(z)-k-hz,\quad
 k=c(Q-1)a,\quad h=(cQ-.5)r(1-.997a).$$
Indeed $J(1-\epsilon,v)\ge t^2/2$ and $cQ/(n(cQ-.5))<.003$. The loss is zero for $a=0$. Otherwise
$$ z(k-j_0(z)+hz)\le U k^2\quad(0\le z\le4)$$
with the following choices:
| case | upper bound $K$ on $k$ | upper bound $h_0$ on $h$ | $U$ |
|---|---|---|---|
| $d\le500, a\le.1$ | .46 | .065 | .730 |
| $d\le500,a>.1$ | .712 | .0586 | .815 |
| $d\ge500$ | .655 | .065 | .815 |

To verify the table, at fixed $z/k$ the ratio to $k^2$ increases with $k$ since $j_0(z)/z$ decreases. Equivalently, if $z/k>4/K$ one can first decrease $z/k$ to $4/K$ since $z(k-j_0(z)+hz)/k^2\le z/k-(j_0(4)/4-h_0)(z/k)^2$, negative there. Otherwise take $k=K$ and maximize
$$Kz+z-(1+z)\log(1+z)+h_0z^2.$$
It is concave on $[0,4]$. Tangent bounds at $.745,1.402,1.271$ in the three rows give values below $.730K^2,.815K^2,.815K^2$, respectively.

The total loss on such an output, multiplied by $Y$ after dividing by $\lambda$, is at most $e^\delta U r(cQ-1)^2 a_j^2$. If the assigned input is $j$, the coefficient is below $.211$ in the first case, $.236$ in the second and $.220$ in the third, using $r(cQ-1)^2<.230$ from 500 onward. In each case its remaining prior budget covers this cost strictly for $a_j>0$.

If the assigned input $i$ is different from $j$ in either peaked case then $m_i\le5r<.07$. Thus $x_i<.082$, $D_i>.93$, and $a_i^2>.84$. Its remaining prior budget is at least $.84(5.16\cdot.93-1-.214-.186)>2$, whereas the largest possible cost is below $.24$ even using $a_j^2\le1$. At $\epsilon=r$ the largest-coordinate term vanishes.

### Intermediate outputs

For $5r\le\epsilon\le.2$, $\Delta>0$ and $\Delta\le c(1-\lambda)t$. Thus it suffices to show
$$ j_0(z)-(cQ-.5)rz>.712.$$
By concavity check $z=4$ and $z=.2/r-1$. At four use $j_0(4)-.065\cdot4>.712$. At the second endpoint use $L+\log(.2)-\log A-1-.2\cdot1.017(L-\frac12\log A)+.1>.712$ by taking $A=.955L$ and then $L=6.052$.

For $.2\le\epsilon\le.5$, still $\Delta>0$ by the expansion as in four.md. Use $p=.168$ as the worst positive deviation and $B'=1.017(L-\frac12\log A)$. Put $V_0=B'(1-.997p)-.5(1-p)$. Then
$$ (G-p\Delta)/(\lambda t)\ge j_0(z)-p(B'-1)-V_0t. \tag{3}$$
Concavity again gives two endpoint tests, at $e=.2,.5$. With $R=r/e$ and $T=\log(e/r)$ the lower bound is
$$(1+R)T-1-p(B'-1)-V_0(e-r).$$
The derivative with respect to $\log A$ is $-1-R+RT+.5085[p+(1-.997p)(e-r)]+V_0r<0$ since $RT<.184$, $V_0r<.073$ and $p+(1-.997p)e<.585$. Taking $A=.955L$, the derivative in $L$ is
$$ (1-1/L)(1+R-RT-V_0r)-1.017(1-.5/L)[p+(1-.997p)(e-r)]>0 $$
by the same bounds. At $L=6.052$ both values exceed $.05$.

### Broad outputs

Take $e=\epsilon\ge.5$, $y=1-e$. The assigned input $i$ has $m_i\le y$, $D_i\ge e$, $a_i\le1.168(1-e)-1<0$. Its budget after (2) is therefore at least
$$ (1-1.168(1-e))^2(Q e-1.400). \tag{4}$$
Bound (3) still holds for the fixed coefficient $p$. If $\Delta<0$ we control the difference in replacing $a_j$ by $p$ using
$$ \Delta/\lambda\ge(y-s)[Q(1-\theta-y-s)+\log y].$$
The bracket is positive for $.04\le y\le.5$ using $\theta<.014$, $s\le1/n$, $Q\ge5.16$ and concavity. For $y<.04$ the negative part of $\Delta/\lambda$ is at most $\exp(-1-.94\cdot5.16)<.003$. Thus the replacement costs at most $.004$ in units of $\lambda$.

For a lower bound in (3) use $j_0(z)\ge L+\log e-\log A-1$, $t\le e$, $A=.955L$ (the resulting expression decreases in $A$), and $\log e\ge-1.387(1-e)$. Denote the result by
$$ Z=L-1.387(1-e)-\log(.955L)-1-p(B'-1)-V_0 e, $$
where $A=.955L$ in $B'$ and $V_0$. The total cost on this output is at most $1.168[.004+e(-Z)_+]$. This is strictly less than (4). Here are details of the final constants. At $L_0=6.052$, $Z$ is bounded below by
$$ Z_0=6.052-1.387(1-e)-1.755-1-p(5.264-1)-[5.264(1-.997p)-.416]e.$$
This is negative throughout. The polynomial
$$ (1-1.168(1-e))^2(5.16e-1.400)+1.168(e Z_0-.004) $$
has all coefficients positive in $e-.5$. As $L$ increases, $\partial_L Z\ge1-1.017U-(1-.5085U)/6.052$ where $U=p+(1-.997p)e$. This is nonnegative up to $e=.8$ and greater than $-.11$ afterward. On $e>.8$ the derivative of (4) with $Q$ replaced by its lower bound $(5.16/6.05)L$ exceeds $.39$, absorbing even $1.168\cdot.11$. This finishes the broad-output case.

## Conclusion

The largest-coordinate terms are charged once per output to their assigned inputs, which are distinct by hypothesis. All nonuniform priors have strictly positive net loss in (1). For a uniform prior no broad output can be assigned. The intermediate outputs have strict loss. In the peaked case strictness except at $\epsilon=r$ follows from the quadratic estimates for $\epsilon<r$ and the strict positivity of $j_0(z)-.065z$ for $0<z\le4$. The smaller-coordinate test at $a_i=0$ forces all remaining entries to be $l$. Thus equality requires the permutation posteriors of $(v,l,\ldots,l)$ with equal masses by their mean, giving exactly the symmetric design.
