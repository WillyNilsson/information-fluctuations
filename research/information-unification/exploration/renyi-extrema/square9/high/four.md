# A fourfold exact high-capacity arc with no prior restriction

Fix an integer $d\ge425$. Let $n=d-1$, $L=\log d$, $c=d/n$. For the symmetric channel with error $\eta$ write
$$l=\eta/n,\quad v=1-\eta,\quad C=L+v\log v+\eta\log l,\quad M_s=d(v^2+nl^2).$$
For $1/d\le\eta\le 4/d$, among **all** channels with at most $d$ outputs at capacity $C$ and a Shannon-optimal prior, the unique maximizer is the symmetric channel, up to relabeling, inactive inputs and splitting identical rows. Combining with the [earlier upper arc](../../uniform-transition/full.tex) gives all errors from zero through $4/d$. In particular the last transition in [the window argument](../../square8/window.md) satisfies $C_*<C(4)$, where there $C(4)$ denotes capacity at $\eta=4/d$.

This working proof uses analytic arguments from the upper arc and one finite rational prior test. It does not settle the rest of the window.

## Reduction and weights

At fixed output law, the polytope of prior weights on active rows preserving the output barycenter has vertices supported on at most $d$ rows. They still attain capacity by equal row divergences and the moment is affine in these weights. The vertex classification below is enough since all symmetric vertices at the same output law use the same set of rows. Pad to $d$ inputs, allowing zero prior masses.

Set $\delta=L-C$, $x_i=dp_i$, $a_i=x_i-1$, $S=\sum a_i^2$, $\beta_i=1-a_i$, $D=d-M_2$, $D_i=E_i(1-u_i)$, where $u$ is the posterior vector and $E_i$ conditions on input $i$. Use $D_i=1$ for an absent input. Write $b(t)=t(1-t)$, $h(t)=-t\log t$, $H(a)=[a-(1-a^2)\log(1+a)]/a^2$ with continuous extensions. Then
$$D=\sum D_i,\qquad d E b(u_i)=x_iD_i,\qquad d E h(u_i)=x_i(\delta-\log x_i).$$
These are the row identities of the upper arc. In particular $x_i\le e^\delta$, and $\delta\le(4/d)(2L+1-\log 4)<.111$, hence $a_i\le .117$.

For a comparison error $r\in[1/d,4/d]$, temporarily write $v=1-r$, $l=r/n$, $\delta_r=h(v)+n h(l)$,
$$\lambda=2(v-l)/\log(v/l),\quad Q=1/\lambda,\quad
\theta=dl+\lambda\log v,\quad g=b-\lambda h-\theta t,\quad m=-vl.$$
Thus $g(l)=g(v)=m$ and $g'(l)=g'(v)=\lambda-v-l$. Put $D_r=d r(2-cr)$ and $W_r=\sum\beta_i(g(u_i)-m)$. Expanding the row identities gives
$$ D-D_r-d\lambda(\delta-\delta_r)=d E W_r+\lambda\sum a_i^2[H(a_i)-\delta-Q\theta+QD_i]. \tag{1}$$
We need $r=1/d$ and $r=\eta$. With $A=dr$, $B=1.012(L-\tfrac12\log A)$ we have
$$L-.70\le Q,\qquad cQ\le B,\qquad \lambda<.189,\qquad Q\theta\le r(B-1)<.043.$$
Indeed $v/l=n(1-r)/r\ge d^2(1-1/d)(1-4/d)/4$, $cQ\le (L-\frac12\log A)d/(d-1-A)$, and $\log v\le-r$. The upper bounds $r(B-1)$, $r(B-1)^2$ and $rB$ increase with $A$ and decrease with $L$ by differentiation, hence
$$r(cQ-1)^2<.186,\qquad rcQ<.052.$$
When $r=\eta$ use $a_i\le1.058\,(A/d)(2L+1-\log A)$, giving $c(Q-1)a_i\le .52$ by the same monotonicity of the product with $B-1$. When $r=1/d$, $a_i$ can still refer to $\eta>1/d$. Using the $A=4$ upper bound on $a_i$ instead, and now $cQ=d\log n/(d-2)$, gives $c(Q-1)a_i<.60$, $rcQ<.015$, $r(cQ-1)^2<.062$, $\lambda<.166$. Here the upper bounds can be evaluated at $d=425$ by using $cQ\le1.005L$.

## Prior cost at either parameter

Each bracket in (1) exceeds $.35$ when $a_i<0$ and $.395$ when $a_i\ge0$. Use $H(-1)=-1$ for an absent input. In fact $H$ is increasing on $[-1,\infty)$ by $H'(a)=2\int_0^1 t^2/(1+at)\,dt$. For $x_i>0$ put $w=-\log x_i$. If $D_i>.36$ use $H\ge-1$. Otherwise the [conditional entropy estimate](../../uniform-prior/prior.tex), by Jensen with weights $(1-u_i)/D_i$, gives
$$ \delta+w\le D_i(.03+L+w-\log D_i).$$
Using the tangent of $-t\log t$ at $z$ and $Q\ge L-.70\ge5.30$ gives
$$ QD_i\ge (w+\delta-z)/(1+(w+b_z)/5.30),$$
where $b_z$ bounds $-.27-\log z$ from above. We use $(z,b_z)=(.005,5.03),(.02,3.65),(.1,2.04)$. For negative numerator use $QD_i\ge0$. Subtracting $\delta$ makes the bound decrease in $\delta$.

When $w\le0$, write $u=-w\in[0,.111]$. The integral formula gives $H(e^u-1)\ge.5+2u/3$, so the bound for $z=.005$ yields
$$ H-\delta-Q\theta+QD_i\ge.5+2u/3-.154+.513(.106-u)_+>.395.$$
For $w>0$ put $q(w)=\max_{z=.02,.1}(w+.111-z)/(1+(w+b_z)/5.30)$. This increases. On the 200 intervals $[j/50,(j+1)/50]$ up to four use $H(e^{-(j+1)/50}-1)+q(j/50)-.154>.35$. Beyond four use $H\ge-1$. The [rational check](four.py) verifies both, enclosing $e^{-w}$ between Taylor sums of degrees 51 and 50.

## Pointwise estimates on the posterior simplex

With $j$ the index of a largest coordinate, put $\epsilon=1-u_j$, $s=\epsilon/n$, $G=g(1-\epsilon)+ng(s)-dm$, $\Delta=g(1-\epsilon)-g(s)$. Decompose
$$W_r=G-a_j\Delta+
\sum_{i\ne j}\{(1-a_i)[g(u_i)-g(s)]-g'(s)(u_i-s)\}.$$
When $\epsilon=0$ the sum vanishes. We prove
$$ W_{1/d}/\lambda\ge-.12 a_j^2\mathbf1_{\{\epsilon\le4/d\}}-(.12+.68\epsilon)S/d, \tag{2}$$
using the parameter $r=1/d$ and all $\epsilon$. At $r=\eta$, **restricted to $\epsilon\le.65$**, we prove
$$ W_\eta/\lambda\ge-h_j a_j^2\mathbf1_{\{\epsilon\le3\eta\}}-\frac1d\sum_i K_i a_i^2, \tag{3}$$
where $(h_i,K_i)=(.134,.236)$ for $a_i\ge0$ and $(.105,.223)$ for $a_i<0$. Equality in (3) at $S=0$ requires $\epsilon=\eta$ and every smaller entry $s$.

### Largest coordinate for $\epsilon\le.65$

Put $t=\epsilon-r$, $J(t,y)=t\log(t/y)-t+y$ for a nonnegative first argument, $\kappa=v+l-\lambda$. As in the upper arc,
$$G=\lambda[J(\epsilon,r)+J(1-\epsilon,v)]-ct^2,$$
$$\Delta=c\kappa t+\lambda[J(1-\epsilon,v)-J(\epsilon,r)/n]-(1-1/n^2)t^2.$$
For $t<0$, $G\ge(\lambda/(2r)-c)t^2$ and $|\Delta|\le(c-\lambda)|t|$. Indeed $J(1-\epsilon,v)\le t^2/v$ gives $\Delta\le0$ and $J(\epsilon,r)\le |t|$ gives the other side. Thus $\Delta^2/(4\lambda G)\le r(cQ-1)^2/[2(1-2cQr)]<.105$, as required.

For $t>0$, $0<\Delta\le c(1-\lambda)t$. For the lower bound use $J(\epsilon,r)\le t\log d$, $t\le.65$ and $\kappa>.80$. For the upper bound use $J(1-\epsilon,v)\le t^2/v$ and $\lambda/v<1-1/n^2$. Put $z=t/r$ and $j_0(z)=\int_0^1\log(1+zx)\,dx$. Then
$$ G/(\lambda t)\ge j_0(z)-cQr z.$$
At tangency $r=1/d$ for (2) and $0<z\le3$ we have $j_0(z)/z\ge j_0(3)/3>.282$. This ratio is decreasing by $j_0(z)/z=\int_0^1(1-x)/(1+zx)\,dx$. Hence $G/(\lambda t)>.267z$, giving $\Delta^2/(4\lambda G)<.062/(4\cdot.267)<.12$.

For (3) and $0<z\le2$ write $b=c(Q-1)\max(a_j,0)\le.52$. We claim
$$z[b-j_0(z)+.052z]\le .714 b^2.$$
Indeed for $z\le.75$ use $j_0(.75)/.75-.052>.355$ and complete the square. For $.75\le z\le2$, $j_0(z)-.052z>.26$ by concavity and the endpoints, so the ratio of the left side to $b^2$ increases up to $.52$ for positive $b$. There the numerator $.52z-(1+z)\log(1+z)+z+.052z^2$ is concave, has value less than $.1916$ and absolute slope below $.0003$ at $.835$, hence is below $.1921<.714\cdot.52^2$. Thus $G-a_j\Delta\ge-.714\lambda r b^2\ge-.134\lambda a_j^2$ when $a_j\ge0$. For $a_j<0$ simply use $G>0$ here.

For larger $z$ up to $\epsilon=.5$, use $J(1-\epsilon,v)\ge t^2/2$ and the concavity of $j_0(z)-(cQ-.5)rz$. The target lower bound is $.60$ for (2) and $.52$ for (3). The left endpoints give $j_0(3)-.015\cdot3>.60$ and $j_0(2)-.052\cdot2>.52$, respectively. At $.5$ the bound is at least
$$L-\log(2A)-1-.506(L-\tfrac12\log A)+.25,$$
which exceeds $.60$ for $A=1$ but is insufficient for $A=4$. For (3) use the refined calculation below from $\epsilon=.4$ to $.65$, ending this first interval at $.4$ instead. At $.4$ the bound is
$$ L-\log(2.5 A)-1-.4048(L-\tfrac12\log A)+.20>.52,$$
by $L\ge6$ and $A\le4$.

For $.4\le\epsilon\le.65$ in either case take the worst $a_j=p=.117$ since $\Delta>0$. Use $J(1-\epsilon,v)\ge t^2/2+t^3/6\ge.565t^2$ by the series at $v$ and $t>.39$. The exact expansion gives
$$ (G-p\Delta)/(\lambda t)\ge j_0(z)-p(B-1)-[B(1-.997p)-.565(1-p)]t.$$
This is concave in $z$ and the endpoints $e=.4,.65$ suffice. At each one a lower bound is
$$ (1+r/e)\log(e/r)-1-p(B-1)-[B(1-.997p)-.565(1-p)](e-r). $$
It increases with $L$ and decreases with $\log A$. For detail, put $R=r/e$, $T=\log(e/r)$ and $V=B(1-.997p)-.565(1-p)$. The derivatives are
$$1+R-RT-1.012[p+(1-.997p)(e-r)]-Vr,$$
$$-1-R+RT+.506[p+(1-.997p)(e-r)]+Vr.$$
Here $RT\le.09$, $Vr<.052$ and $p+(1-.997p)e<.692$. Substitution at $A=4,d=425$ gives positive lower bounds (both above $.02$). This proves the claimed largest-coordinate estimates in the region $\epsilon\le.65$.

### Remaining terms at the tangency

For $r=1/d$ and $\epsilon>.65$ use exactly the largest-coordinate argument for $y=1-\epsilon\le1/2$ in [the upper arc](../../uniform-transition/full.tex), which only needs $a_j\le.14$ there. It gives $G-a_j\Delta\ge-.78(\lambda/d)a_j^2\mathbf1_{\{\epsilon\ge.98\}}$. For every $\epsilon$, its [small-coordinate argument](../../uniform-partner/body.tex) at the join uses $a_i\in[-1,.139]$ and yields loss at most $(.12+.68\epsilon)(\lambda/d)a_i^2$ per $i\ne j$. These estimates give (2), since $.12+.68\epsilon>.78$ for $\epsilon\ge.98$.

### Smaller coordinates for (3)

For $s>0$ put $x=u_i/s$, $a=a_i$, $\alpha=Qs$, $b=g'(s)/\lambda=1+\log\epsilon-\frac12\log(n^2vl)-2\alpha$. Then
$$ \alpha\le.0095,\qquad 1+\log\epsilon-.713\le b\le 1+\log\epsilon+.003 .$$
For $a\ne0$ the required upper bound on the loss divided by $\lambda a^2/d$ is
$$ c\epsilon\,[ab(x-1)-(1-a)R]/a^2\le K_i,\qquad R=J(x,1)-\alpha(x-1)^2.$$
For $x<1$, $R\ge(.5-\alpha)(1-x)^2$. For $x=1+y>1$, $R=yF(y)$ with $F(y)=j_0(y)-\alpha y$ concave on $[0,n-1]$. On $[0,.5]$ use $F(y)\ge(3/7-\alpha)y$ by Jensen. On $[.5,n-1]$ use $F(.5)>.20$ and $F(n-1)\ge\log n-1-.657L>1$. Thus $R>0$ unless $x=1$, also proving the case $a=0$.

If $b\ge0$, $b<.573$ since $\epsilon\le.65$. For $x\ge1.5$ the loss is nonpositive because $.117\cdot.573<.883\cdot.20$. Otherwise completing the square gives an upper bound $1.003\cdot.65\cdot.573^2/[4\cdot.883(3/7-.0095)]<.15$.

If $b<0$ and $x<1$, only $a>0$ requires a check. Completing the square and maximizing $\epsilon(-1-\log\epsilon+.713)_+^2$ gives the upper bound $1.003\cdot4e^{-3+.713}/(4\cdot.883\cdot.49)<.236$. If $b<0$ and $x=1+y>1$, we need only consider $a=-t<0$, $0<t\le1$. For any positive bound $F_0\le F(y)$, maximizing over free $\epsilon$ with $F_0$ held fixed gives
$$ 1.003e^{-2+.713}(y/t)e^{-(1+1/t)F_0}.$$
For $0<y\le4$, take $F_0=yf$ with $f=(2+2y/3)^{-1}-.0095$. Since $ze^{-z}\le1/e$, the result is at most $1.003e^{-3+.713}e^{-yf}/f$. This is below $.223$ at both endpoints and hence everywhere. Indeed with $C=(2+2y/3)^{-1}$ the derivative of $\log f+yf$ has the sign of $(1-.0095/C)^2-\frac23(1+yf)$, a decreasing function.

For $4\le y\le n-1$ and $\epsilon>.12$, $2F(y)>1.9>\log(1/.12)-1+.713$, so the original loss is negative. Otherwise put $\gamma=.121L/n$ and take $F_0=j_0(y)-\gamma y$. This exceeds one by concavity and evaluation at $4,n-1$. Hence the bound is at most $1.003e^{-2+.713}y e^{-2F_0}$. Its logarithmic derivative times $y$ is $-1+2\log(1+y)/y+2\gamma y$, convex and negative at four. The maximum is therefore at an endpoint. There $ye^{-2F_0}$ is at most $4e^{-2}$ or $ne^{2+.242L}n^{-2}$, both below $.55$. This proves (3).

## Removing one or two inputs

Assume $M_2\ge M_s$, so $D\le8$. First choose $r=1/d$. The left side of (1) is at most
$$d\lambda[J(\eta,r)+J(1-\eta,v)]-dc(\eta-r)^2
\le\frac{A'\log A'-A'+1}{\log n}-.91(A'-1)^2/d,$$
where $A'=d\eta$. Indeed $J(1-\eta,v)\le(\eta-r)^2/(2(1-\eta))$ and $\lambda<.166$. The bound increases in $A'\in[1,4]$ by $\log A'\ge(A'-1)/4$. At four it decreases with $d$ since $d/(\log d)^2$ increases, so the bound is below $.402$.

For a set $I$ of one or two inputs, put $t=\sum_{i\in I}u_i$, $z_i=0$ on $I$ and $z_j=u_j/(1-t)$ elsewhere. If $t=1$ use any probability vector off $I$. Then
$$ W_r(u)=(1-t)W_r(z)+\sum_{i\in I}\beta_i g(u_i)-tdm+
 (1-t)\sum_{j\notin I}\beta_j[t z_j^2+\lambda z_j\log(1-t)].$$
Use continuous products at $t=1$. The last sum with its prefactor is at least $-2\lambda(t-t^2/2)$ by $\beta_j\le2$ and $-(1-t)\log(1-t)\le t-t^2/2$.

Apply (2) to $z$. With $\epsilon'=1-\max z_j$, $(1-t)\epsilon'\le\epsilon$ because even a removed maximum is at most $t$. On $\epsilon'\le4/d$ each index $j\notin I$ wins with probability weighted by $1-t$ at most $p_j/(1-4/d)$. Since $d E\epsilon\le\sum x_iD_i\le8.936$,
$$d E(1-t) W_r(z)\ge-\lambda\left[.12\cdot1.117\sum_{j\notin I} a_j^2/(1-4/d)+.135 S\right].$$
The prior cost on indices outside $I$ absorbs all these losses except $.135\lambda\sum_{i\in I}a_i^2$. Adding $dE\beta_i g(u_i)$ to the index $i$ prior cost gives exactly $D_i-\lambda(1-x_i+\delta)-\theta$ by the row identities. Since $dEt^2\ge\sum_{i\in I}x_i(1-D_i)$, the right side of (1) is at least
$$\sum_{i\in I}\left[(1-\lambda x_i)D_i-\lambda(1+\delta+.135(1-x_i)^2)-\theta\right]. \tag{4}$$

Assign each input to an output attaining its largest posterior entry $m_i$. We have $D_i\ge1-m_i$ and $x_i\le e^\delta m_i$ by the log identity, also true for an absent input. If $m_i\le.35$, then $x_i\le.391$ and (4) for this input alone is at least
$$ .65-.166(1+.111+.65\cdot.391+.135\cdot.609^2)-1/424>.41,$$
a contradiction. If two inputs are assigned to the same output, take their pair $I$. Then $\sum_{i\in I}m_i\le1$, and $\sum x_i(1-m_i)\le1.117\sum m_i(1-m_i)\le.559$ on that pair. Using $D_i\ge1-m_i$ in (4) bounds it below by
$$1-.166(2+.222+.559+.27)-2/424>.48,$$
again impossible. The output budget now forces all outputs to have a largest posterior entry above $.35$.

## Conclusion

At $r=\eta$, (3) applies on each output. The probability of selecting $i$ with $\epsilon\le3r$ is at most $p_i/(1-3r)$. The total loss coefficient $K_i+h_ix_i/(1-3r)$ for $\lambda a_i^2$ is below $.391$ for $a_i\ge0$ and below $.332$ otherwise. Both are less than their respective prior costs in (1). Thus every nonuniform contender is excluded. In the uniform case equality requires only permutation posteriors of $(v,l,\ldots,l)$. Mean balance and the output budget force equal masses on the $d$ permutations, hence exactly the symmetric design.
