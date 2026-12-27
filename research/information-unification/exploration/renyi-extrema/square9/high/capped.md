# Posterior weights with a cap, through a deficit of 0.60 nats

This independent extension of [the quarter-nat result](extension.md) uses its notation. The comparison weights change, including their sum. The term created by that change is essential in the argument. This is a working mathematical proof with [rational checks](capped.py), without formal verification.

**Claim.** Let $d\ge425$ and $.25\le\delta=\log d-C\le.60$. In a square channel with full support at an optimal prior, suppose $M_2\ge1+B_* C$, with $B_*=(d-2-1/(d-2))/\log(d-2)$. Assign each input to an output maximizing its posterior coordinate among the positive-mass outputs, with arbitrary tie breaking. Then exactly one output is unassigned and its mass exceeds $4.8/d$. Every other mass is at most $\exp(-C)$. The final large-output comparison is a separate problem.

## Parameters and support

Retain $n=d-1$, $L=\log d$, $c=d/n$, $r=A/d$, $v=1-r$, $l=r/n$, $Q=\log(v/l)/(2(v-l))$, $\lambda=1/Q$, $q=(L-\frac12\log A)/(1-A/n)$, $B=cq$ and $\theta=dl+\lambda\log v$ from [extension](extension.md). Write $T_A=S_A-d\lambda(\delta-\delta_A)$ for the line tangent to the symmetric moment at comparison error $r$. Use these parameters. The row with $A=1$ is for multiple collisions.

| $A$ | $\delta$ | $R$ | $p$ | $Q_0$ | $J$ | $E$ | $F$ | $D_0$ | $s_0$ |
|---|---|---|---|---|---|---|---|---|---|
| 2 | $[.25,.38]$ | 1.463 | .317 | 5.70 | .023 | .096 | .351 | .389 | .058 |
| 1.5 | $[.38,.60]$ | 1.823 | .452 | 5.84 | .018 | .186 | .207 | .240 | .100 |
| 1 | $[.25,.60]$ | 1.823 | .452 | 5.84 | .018 | .186 | .003 | .030 | .100 |

Thus $e^\delta\le R$, $1-1/R\le p$, $Q\ge Q_0\max(1,L/6.053)$, $cQ\le B$, $0\le Q\theta\le r(B-1)<J$, $L-Q<F$ and $F+r(B-1)+q/n<D_0$. These follow as in extension. Throughout, $V(u)=1-\sum_i u_i^2$ for a posterior $u$ satisfies
$$ \mathbb E V(u)\le R(d-M_2)/d\le R(1/d+\delta/L)<E. $$
The corresponding bound for a posterior normalized after deleting coordinates will carry a factor $1-t$, as below.

We have $T_A<1+B_*C$ for $A=2,1.5$. Indeed the lower bound (2) in extension, using the present lower endpoints $\delta_0$ and $D_0$ there replaced by $d\delta_0$, exceeds $.03$ at 425 by [the exact test](capped.py). The coefficient of $Q$ before taking its upper bound remains negative since $B_*\delta_0>10$. For $A=2$, $G=\tfrac12\log A-q(A/n-1.65/d)$ increases as before. For $A=1.5$ we have $G>.202$, $G'>-.003$ because
$$ G=\tfrac12\log(1.5)+q(.15/d-1.5/(dn)). $$
The derivative of $d\delta_0 G/L$ exceeds $3$ in both cases. The negative term $-q(1.003-1.98/L-A^2/n)$ costs less than $1.1$ in the derivative, as follows from $1.003+(A^2/n)(qd/n-.9)$, and the last term costs less than $.01$. This proves the support comparison.

## Changing the prior coefficients

For each input let $x_i=d\Pr(X=i)$, $a_i=x_i-1$, $D_i=\mathbb E[1-u_i\mid X=i]$ and $m_i$ its maximum posterior. For an assigned output of scaled mass $Y=d\Pr(\text{output})$ we have $Y m_i\le x_i\le Rm_i$, $D_i\ge1-m_i$ and $Y\le R$. Put
$$
 \rho_i=\begin{cases}
 1-1/x_i& x_i\ge1,\\
 -\min(1-x_i,.3)& x_i<1,
 \end{cases}
 \quad \beta_i=1-\rho_i,\quad
 \sigma=d^{-1}\sum_i(a_i-\rho_i).
$$
Then $-.3\le\rho_i\le p$, $0<\beta_i\le1.3$. Moreover
$$ \sigma\le\frac{.3(R-1)^2}{R(R-1+.3)}\le s_0. $$
Indeed if $\pi$ is the fraction with $a_i>0$ and $T$ the sum of those $a_i$ divided by $d$, the negative part of $\rho$ has average at most $\min(T,.3(1-\pi))$ and the positive part has average at least $T/R$. Use $T\le(R-1)\pi$ and optimize in $\pi$.

Define $g(u)=u(1-u)+\lambda u\log u-\theta u$, $m=-vl$ and
$$ W(u)=\sum_i\beta_i g(u_i)-dm,\qquad
 P_i=(1-\beta_i x_i)(QD_i-\delta-Q\theta)-\beta_i x_i\log x_i+a_i. $$
Directly from the row identities in [four](four.md),
$$ (T_A-M_2)/\lambda=d\mathbb E W(u)/\lambda+\sum_i P_i. \tag{1}$$
In particular the constant subtracted in $W$ is independent of the weights.

When $x_i\ge1$, the prior payment is $P_i=x_i-1-\log x_i$. It satisfies
$$ P_i\ge x_i\rho_i^2(.5+\rho_i/6). $$
Indeed $a-\log(1+a)\ge a^2/(2(1+2a/3))$ by Jensen applied to the integral of $t/(1+at)$ on $[0,1]$ after multiplying by $a^2$.

For $x_i<1$ we have $P_i\ge.26\rho_i^2$. To check this set $z=-\log x_i$, $b=1-x_i$. If $D_i\le.36$, the conditional entropy estimate in [extension](extension.md) still works because $(d/x_i-1)/D_i>900$ for positive $D_i$. Taking the tangent at $.1$ gives
$$ QD_i-\delta-Q\theta\ge g_0(z)=\frac{Q_0(z+\delta_{\max}-.1)}{7.386+z}-\delta_{\max}-J. $$
This uses $6.053-.97+\log 10<7.386$ and monotonicity in $\delta$. If $b\le.3$, use $P_i/b^2\ge.5-2z/3+g_0(z)$ as in extension, a concave bound on $[0,.357]$ above $.26$. If $b>.3$, then
$$ P_i\ge g_0(z)-1+e^{-z}[1+1.3(z-g_0(z))]. $$
Beyond $z=4$ the first two terms exceed $.0234$. On $.356\le z\le4$ with $e^{-z}\le.7$, the [rational check](capped.py) bounds $g_0,z$ below using the left endpoint and $e^{-z}$ using the right. All substitutions are monotone since $g_0(z)<z$ and $1-1.3 x_i>0$ here. Finally if $D_i>.36$ use $z\ge b$ and $1-\beta_i x_i\ge b^2\ge\rho_i^2$ to obtain
$$ P_i\ge(1-\beta_i x_i)(Q_0 D_i-\delta-J-b)\ge.26\rho_i^2. $$
The first inequality also holds for all $D_i$.

## The smaller coordinates

For a fixed posterior let $j$ maximize its entries, $e=1-u_j$, $s=e/n$ and
$$ G=g(1-e)+ng(s)-dm,\quad \Delta=g(1-e)-g(s),\quad
 \mu(e)=-d g(s)/\lambda. $$
The exact decomposition for $e>0$ is
$$ W/\lambda=(G-\rho_j\Delta)/\lambda-\sigma\mu(e)
 +\sum_{i\ne j}\{\beta_i[g(u_i)-g(s)]-g'(s)(u_i-s)\}/\lambda. \tag{2} $$
At $e=0$ the sum is zero. In table order $A=2,1.5,1$ use the constants

| $A$ | $K$ | $C_-$ | $C_+$ | $\kappa_-$ | $\kappa_+$ |
|---|---|---|---|---|---|
| 2 | .148 | .23 | .28 | .171 | .265 |
| 1.5 | .128 | .34 | .47 | .192 | .306 |
| 1 | .105 | .521 | 1.02 | .202 | .385 |

The negative part of each summand is bounded by
$$ \frac{\rho_i^2}d
 \begin{cases}
 K+C_- V & x_i<1,\\
 x_i(K+C_+ V) & x_i\ge1 .
 \end{cases} \tag{3} $$
To prove this put $\alpha=Qs<.015 e$, $b=g'(s)/\lambda=1+\log e-\tfrac12\log(n^2vl)-2\alpha$, $z=u_i/s$ and
$$ J_0(z)=z\log z-z+1,\qquad
 R_0(z)=J_0(z)-\alpha(z-1)^2. $$
Multiplying the loss by $d$ gives $ce[\rho_i b(z-1)-\beta_i R_0(z)]$. For $z<1$, $R_0(z)\ge(1-2\alpha)J_0(z)$. At $z=1+y>1$, $R_0=yF_0(y)$ with $F_0=j_0(y)-\alpha y$, $j_0(y)=J_0(1+y)/y$. As in [owner](owner.md) this is positive on the allowed interval and
$$ F_0(y)\ge\log y-1-Qy/(n+y) $$
since $u_i\le1-e$. The right side has its minimum on $[a,n]$ at an endpoint by its derivative in $\log y$.

**Nonnegative $b$.** The upper bounds $b_*=.658,.801,1.003$ follow from $n^2vl=A(1-1/d)(1-r)$. For negative $\rho_i$ only $z<1$ matters. Completing a square gives the cost coefficient $1.003 b_*^2/(2\cdot.97)<C_-$ multiplying $e\rho_i^2$. For positive $\rho_i$ only $z>1$ matters. At $y\ge8$, $F_0(y)>.90>(R-1)b_*$ by the preceding endpoint test. At $0<y\le8$,
$$ R_0(1+y)\ge.918 J_0(1+y) $$
by $j_0(y)/y\ge j_0(8)/8>.183$. Taking the convex conjugate of $J_0$, use $\exp(t)-1-t\le t^2/(2(1-t/3))$ for $0\le t<3$ by its series, at $t=(x_i-1)b/.918$. The cost coefficient multiplying $e x_i\rho_i^2$ is at most
$$ 1.003 b_*^2/[2(.918-(R-1)b_*/3)]< C_+. $$
Now $V\ge e$.

**Negative $b$.** First $e<\sqrt A\exp(-.97)<.537$, hence $\alpha<.0081$ and $-b\le-.983+\frac12\log A-\log e=:B_0$. For positive $\rho_i$ only $z<1$ matters. The square completion using $\beta_i=1/x_i$ gives the coefficient $1.003 e B_0^2/(2\cdot.983)$ multiplying $x_i\rho_i^2$. This is bounded by $1.003\cdot2\exp(-2.983)\sqrt A/.983<K$.

For negative $\rho_i$ put $t=-\rho_i\le.3$. Only $z=1+y>1$ matters. Given a lower bound $F_1$ for $F_0$ independent of $e$, maximize over $e>0$ to get the loss coefficient on $\rho_i^2$ at most
$$ 1.003\sqrt A\exp(-1.983)\,(y/t)\exp(-(1+1/t)F_1). $$
For $0<y\le4$ use $F_1=j_0(y)-.0081y$. The [rational check](capped.py) gives $y\exp(-F_1)/F_1<2.04$ using 400 intervals, the increase of $F_1$ and decrease of $F_1/y$. Maximizing over $F_1/t$ gives the final coefficient $1.003\sqrt A\exp(-2.983)\cdot2.04<K$.

For $4\le y\le n$, $F_0>.32$ by the endpoint test. A positive loss needs $B_0>(1+1/t)F_0$, so $e<.133$. Thus $F_1=j_0(y)-.133 Q y/n$ is a lower bound exceeding one by concavity and the endpoints. The preceding expression is maximized over $t$ at $.3$. Up to $y=10$ use $(10/.3)\exp(-13/3)<2.04/\exp(1)$. From ten to $n$ use $F_1\ge\log y-1-.133 Q y/n$. The resulting upper bound for $(y/.3)\exp(-13F_1/3)$ has convex logarithm in $y$, so the endpoint tests suffice. At ten use $F_1\ge\log10-1-.133\cdot.015\cdot10$ in this bound. At $n$ use $Q\le1.006 L$ and $\log n\ge L-.003$. Both are below $2.04/\exp(1)$. This proves (3).

## Paying for the change in total weight

Since $s\le1/d$, $g$ is convex there and $g(1/d)<0$. For $A=1$ the latter is the tangency identity, and otherwise $Q<L$. Consequently
$$ 0\le\mu(e)=c e[\log n-\log e-Q(1-s-\theta)]\le1.003 e(D_0-\log e)=:U(e). $$
Set $b_0=.09$. Since $d\sigma\le\sum_{x_i\ge1}x_i\rho_i^2$ by the definition of the weights, the cost $\sigma\mu(e)$ in (2) is at most
$$ \frac{b_0}d\sum_{x_i\ge1} x_i\rho_i^2 + s_0(U(e)-b_0)_+. \tag{4}$$
This remains valid if $\sigma<0$. The first term and (3), averaged after multiplication by $d$, cost at most $\kappa_-\rho_i^2$ per negative deviation and $\kappa_+ x_i\rho_i^2$ per positive deviation, by $K+C_- E<\kappa_-$ and $K+C_+ E+b_0<\kappa_+$. Thus the remaining prior budgets on negative deviations exceed $.058\rho_i^2$ in all rows. On positive deviations they exceed
$$ x_i\rho_i^2(\omega+\rho_i/6),\qquad \omega=.235,.194,.115, $$
respectively.

Denote the second term of (4) by $D(e)$. The largest-coordinate term now to be paid for is
$$ (G-\rho_j\Delta)/\lambda-D(e). \tag{5} $$
We have $D(e)=0$ up to $e=.02$. For $.02\le e\le.2$,
$$ D(e)\le .1 G/\lambda . \tag{6}$$
Indeed $G/\lambda\ge P(e)=e\log(e/r)-e+r-(B-.5)(e-r)^2$ by the two relative entropy expansion in [extension](extension.md). The derivative of $P$ in $L$ is
$$ (e-r)[1-B'(e-r)-2(B-.5)r]>0. $$
At $d=425$, consider $.1P(e)-s_0(U(e)-.09)$. Its second derivative
$$ (.1+1.003s_0)/e-.2(B-.5) $$
changes from positive to negative. On the convex part the tangents at $.03242,.05328,.03620$ in table order are positive throughout $[.02,.2]$, and the right endpoint is positive as well, by [the exact test](capped.py). Thus concavity on the last piece gives positivity throughout. The nonnegativity of $P$ here follows by $P(e)/(e-r)=j_0((e-r)/r)-(B-.5)(e-r)$ and the endpoints $r,.2$ by concavity. This proves (6).

In the intermediate range,
$$ D(e)/(e-r)<.15\quad(.2\le e\le.6),\qquad
 D(e)/(e-r)<.07\quad(.6\le e\le.65). $$
Use $(1.003(D_0-\log e)-.09/e)/(1-r/e)$, decreasing while positive for $e\ge.2$. For $e\ge.65$ the elementary bound $D(e)<.04$ follows from the value at $.65$ since $U$ is decreasing.

## Peaks and intermediate outputs

If $e<r$, only $\rho_j<0$ loses in (5), and the previous peak estimate of [extension](extension.md) gives a coefficient below $.057$ on $\rho_j^2$, even after multiplication by $1/(1-r)$. Thus each winner's prior budget covers this cost over all its such peaks. At $e=r$ the term is zero.

For $r<e\le.2$, apply (6) and replace $\rho_j$ by $\max(\rho_j,0)$. The lower bound is
$$ .9(G-a\Delta)/\lambda,\qquad a=\max(\rho_j,0)/.9, $$
as $\Delta>0$ here. We give bounds for the loss in units of $\rho_j^2$ **after** multiplication by $1/.8$. For $A=2$ and $1.5$ the bound is $.192$. For $A=1$ it is $.10$ at $0\le\rho_j\le.30$ and $.14$ above $.30$.

To check them use the stationary maximum argument of extension, with comparison coefficient $a$ and $P(z)=K_0 z+z-(1+z)\log(1+z)+h z^2$, $z=e/r-1$,
$$ K_0=a(B-1),\qquad h=r(B-.5)(1-.997a_{\min}). $$
Here the subintervals of $\rho_j$ have endpoints $0,.3,.317$ for $A=2$ and $0,.3,.4,.452$ for the other rows. Divide these endpoints by $.9$ for the intervals of $a$. The quantity to bound is $.9r P(z)/(.8\rho_j^2)$. At $z=.2/r-1$ the expression $-P(z)/z$ exceeds $.06$ by [the exact check](capped.py) at 425 and the increasing lower bound
$$ \frac{.2}{.2-r}\log(.2/r)-1-a(B-1)-(B-.5)(1-.997a_{\min})(.2-r). $$
For monotonicity use the derivative calculation of extension with $R_0=r/.2\le.024$, $R_0\log(1/R_0)<.09$, $a+.2<.703$ and $(B-.5)r<.025$. Differentiating at an interior maximizing $z$ first forces $a$ to its upper endpoint as before. There $K_0>1.58$ and $1-\log(1+z)/z\ge 1-K_0/(\exp K_0-1)>a+1/(2(B-.5))$ by splitting at $a=.4$ and using $K_0>1.89$ above that value. Thus the maximum over dimension is still at 425. The [rational check](capped.py) applies tangents there as in extension. The $a=0$ case follows from concavity and the endpoints. This proves the claimed peak bounds.

At $.2\le e\le.65$, still $\Delta>0$ since $v+l-\lambda>.81$, $e-r<.65$, and $J(e,r)\le L(e-r)$ in the expansion from owner. Use $p$ instead of $\rho_j$ and apply (5) of extension. The right side at $.2,.6,.65$ is bounded below by
$$ (1+r/e)\log(e/r)-1-p(B-1)-(B-.5)(1-.997p)(e-r). $$
These values exceed $.19,.19,.12$ respectively by the [rational checks](capped.py) at 425. As before they increase with $L$, now using $p+(1-.997p)e<.810$, $R_0\log(1/R_0)<.09$ for $R_0=r/e$ and $(B-.5)r<.025$. Concavity on each of the two intervals pays for $D(e)$, so there is no loss.

For peaks of either sign the total scaled weight of a given winner $j$ is at most $x_j/(1-e_{\max})$. This uses the mean posterior and applies also after deletion with the rescaled output weights. Negative peaks are therefore covered by $.058\rho_j^2$ as $x_j<1$ in the losing case. Positive peaks are covered by $\omega+\rho_j/6$ in units of $x_j\rho_j^2$, using $.115+.30/6>.14$ in the last row. In the assigned-output argument we pay from this budget only if the assigned input is itself the winner. When another input $i$ is assigned, $m_i\le.2$, $x_i\le.365$, $D_i\ge.8$. Its remaining prior payment exceeds one by
$$ (1-1.3\cdot.365)(5.70\cdot.8-.60-.023-1-.202)>1, $$
whereas the loss on this output is below $.2$ after multiplication by $Y\le1.823$. This prevents any double use of a prior payment.

## Broad outputs

Take $e\ge.65$, $y=1-e$, $A=2$ or $1.5$. The argument of [extension](extension.md) gives
$$ (G-\rho_j\Delta)/\lambda-D(e)\ge
 -F e+(1-p)Qe(1-e)-H_2(y)-.024-.04 , \tag{7} $$
where $H_2(y)=-y\log y-e\log e$. In fact $Q\ge5.70$, $\theta<.005$, $s\le1/n$ give $\Delta\ge0$ on $.04\le y\le.35$ by the same endpoint test. For smaller $y$ the negative part of $\Delta/\lambda$ is below $\exp(-1-.95\cdot5.70)<.0017$. Replacing $\rho_j$ by $p$ therefore costs at most $.0017$ since $p-\rho_j<1$. The finite-dimension cost $(Q+pL)/n<.021$ leaves room in $.024$.

For an assigned input $i$, we have $b=1-x_i\ge t=1-R(1-e)>0$ and $D_i\ge e$. The previously proved bound $P_i\ge(1-\beta_i x_i)(Q_0 D_i-\delta-J-b)$ leaves at least
$$ t^2(Q_0 e-\delta_{\max}-J-t-\kappa_-) $$
after the smaller-coordinate payment. Indeed $1-\beta_i x_i\ge b^2\ge\rho_i^2$ and $b^2(Q_0e-\delta_{\max}-J-b-\kappa_-)$ increases in $0\le b\le1$. Adding
$$ R[-F e+(1-p)Q_0 e(1-e)-.758] $$
gives a polynomial with all coefficients positive in $e-.65$ for both rows by [the exact test](capped.py). Thus (7) is paid since $H_2(y)<.694$. This excludes distinct assignments by (1).

Without assignment, $H_2(y)\le y(1-\log y)$ gives a lower bound in (7) of
$$ -F-.064-\exp(-(1-p)Q_0/2)\ge -N $$
with $N=.56,.48$ for $A=2,1.5$ respectively. This bound holds on the entire simplex by the preceding estimates for smaller $e$.

For $A=1$ the broad case requires no assignment. The tangency proof in extension gives
$$ G/\lambda\ge(y-1/d)[j_0(z)-(B-.5)z/d],\qquad
 0\le(\Delta-G)/\lambda\le y-1/d,\qquad z=dy-1 . $$
On $.06\le y\le.35$ the bracket exceeds $1.8$. Use concavity and $\log(dy)-1-(B-.5)y$ at the endpoints. Hence $(G-\rho_j\Delta)/\lambda\ge(.548\cdot1.8-.452)(y-1/d)$. This covers $D(e)$ since $U(e)\le1.003(.030+y)$ by $-e\log e\le1-e$. On $y\le.06$ we have $D(e)=0$. For $z\ge3.5$ the bracket exceeds $.86>.452/.548$ by the endpoints $3.5$ and $.06d-1$. For $0\le z\le3.5$ it exceeds or equals $.25z$ by the decrease of $j_0(z)/z$ and the endpoint at $3.5$. Thus a negative $\rho_j$ never loses here. For positive $\rho_j$, completing a square gives a loss at most
$$ \rho_j^2/[4(1-\rho_j)\cdot.25 d]=x_j\rho_j^2/d. $$
The unused $C_+ V$ payment of (3) at the winner covers this pointwise because $1.02V\ge1.02(1-4.5/d)>1$.

## Deletion

Take a set $I$ of removed indices and $t=\sum_{i\in I}u_i$, with $z$ equal to $u/(1-t)$ outside $I$ and zero on $I$ as in extension. At $t=1$ choose any such supported probability vector. Direct expansion gives
$$ W(u)\ge(1-t)W(z)+\sum_{i\in I}\beta_i g(u_i)-1.3\lambda(t-t^2/2). $$
Indeed $-tdm\ge0$, the additional quadratic part is nonnegative, and the negative entropy part uses $\beta_i\le1.3$ and $-(1-t)\log(1-t)\le t-t^2/2$. The prior term $P_i$ plus $d\mathbb E\beta_i g(u_i)/\lambda$ equals $QD_i-\delta-Q\theta+a_i$ exactly. Also $d\mathbb E t^2\ge\sum_{i\in I} x_i(1-D_i)$. Thus (1) is bounded below by
$$ d\mathbb E(1-t)W(z)/\lambda+\sum_{i\notin I}P_i+
 \sum_{i\in I}[(Q-.65x_i)D_i-1-\delta-Q\theta+.35x_i]. $$
All smaller-coordinate and weight-change payments remain valid for $W(z)$ since $(1-t)V(z)\le V(u)$ and $1-t\le1$. In particular no condition on the mean of the changed prior coefficients has been added.

After their payments each removed index contributes at least
$$ Q(1-m_i)-1-\delta-J-.085. \tag{8} $$
To see this use $D_i\ge1-m_i$, $m_i\ge x_i/R$. For $x_i<1$ the additional cost is at most
$$ x_i(.30-.65x_i/R)+.202\cdot.09\le .09R/2.6+.202\cdot.09<.085. $$
For $x_i\ge1$ it is at most $x_i(.30-.65/R+.385p^2)<.085$ with the table bounds.

If just one output is unassigned, remove the pair sharing an output and put $T=1-\sum_{i\in I}m_i\ge0$. Use $A=2$ or $1.5$. On all other assigned outputs with nonzero remaining weight, the original assigned input $i$ satisfies $z_i\ge m_i$, $x_i\le Rm_i$, $D_i\ge1-m_i$, $Y'z_i\le x_i$, $Y'\le R$, where $Y'=d\Pr(\text{output})(1-t)$. All assigned estimates therefore apply to $z$. If the unassigned mass is at most $4.8/d$, its residual weight and that of the shared output sum to at most $4.8+RT$. By (8) the lower bound for (1) is
$$ Q_0(1+T)-2(1+\delta_{\max}+J+.085)-N(4.8+RT)>0 $$
by the two table rows. This contradicts $T_A<1+B_* C$.

If there are at least two unassigned outputs, take $A=1$ and remove a triple or two disjoint pairs as in [multiple](multiple.md). The unassigned estimates cover all remaining terms on $z$, with the largest-coordinate charges aggregated over each winning index. By (8) and $\sum_{i\in I}(1-m_i)\ge2$,
$$ 1+B_d C-M_2\ge2-4\lambda(1+\delta+.018+.085)>1-.9/L $$
because $\lambda<1/L$ and $L>6$. The left side is at most $(B_d-B_*)L<1-.9/L$ as in multiple, a contradiction. This proves the claim.

## Reproduction

Run the following command in this directory with the earlier rational helper modules present. The script uses the outward bounds for logarithms from extension.py and for exponentials from owner.py. Its decimal reports are summaries of exact rational comparisons.

```sh
python3 -B capped.py
```
