# Extending the assignment reduction to 0.80 nats

**Claim.** Under the same assumptions and notation as [capped](capped.md), if $.60\le\delta\le.80$ and $M_2\ge1+B_* C$, exactly one output is unassigned and it has mass **above $8/d$**. Every other output has mass at most $\exp(-C)$. The proof below refines the weighted posterior estimates. It leaves the large-output case to a separate theorem.

## A sharper use of the entropy budget

Here $R=2.226$, $p=.551$. In addition to $x_i\le R$ we can use
$$ \mathbb E V(u)<.184. \tag{1}$$
Indeed, the conditional entropy estimate of [extension](extension.md) applies for all $D_i\le1$ since $d/R-1>189$. A tangent at $.1$ gives
$$ D_i\ge f(x_i)=\frac{\delta-.1-\log x_i}{L+1.333-\log x_i}. $$
This uses nonnegativity if the numerator is negative. The function $f$ is decreasing and convex on $(0,R]$ because $L+1.333-\log x>2$. Thus $(R-x)f(x)$ is convex there. By Jensen and the mean of $x_i$,
$$ \mathbb E V(u)=d^{-1}\sum x_iD_i
 \le R(1/d+\delta/L)-(R-1)(\delta-.1)/(L+1.333)<.184. $$
The bound increases with $\delta$ and decreases with $L$, so check at $.80$ and 425. This improvement pays for the larger allowed prior deviations.

Use the same weights $\rho_i$ as in capped, with the negative cap $.3$ replaced by $s_-$ below. Keep all symbols there except as indicated. The parameters for $A=1.28$ and $A=1$ are

| $A$ | $s_-$ | $Q_0$ | $J$ | $F$ | $D_0$ | $s_0$ | $b_0$ | $\tau$ |
|---|---|---|---|---|---|---|---|---|
| 1.28 | .34 | 5.92 | .015 | .127 | .157 | .147 | .11 | .105 |
| 1 | .30 | 6.04 | .012 | .003 | .030 | .133 | .10 | .085 |

Here $s_0$ bounds $\sigma$ by the same calculation with $s_-$ in place of $.3$. The [rational check](eight.py) verifies the parameters at the endpoint $d=425$. The support comparison $T_{1.28}<1+B_* C$ follows as in capped with $\delta_0=.60$ and $G=\frac12\log(1.28)+q(.37/d-1.28/(dn))$. We have $G>.123$, $G'>-.006$ and the derivative of $d\delta_0G/L$ exceeds $3$. The initial lower bound from (2) of extension exceeds $.14$.

## Payments

The same prior calculation gives $P_i\ge.24\rho_i^2$ for $x_i<1$. Use $g_0$ from capped with $\delta_{\max}=.80$ and the present $Q_0,J$. For $1-x_i\le s_-$ the earlier concave bound on $[0,-\log(1-s_-)]$ suffices. Above that value of $1-x_i$ the expression to check is
$$ g_0(z)-1+\exp(-z)[1+(1+s_-)(z-g_0(z))]>.24s_-^2,\qquad z=-\log x_i. $$
The exact test uses the same outward bounds as before. The same calculation with $z\ge 1-x_i$ gives the separate bound on broad assigned coordinates. For $x_i\ge1$ use
$$ P_i/(x_i\rho_i^2)\ge.5+\rho_i/6+\rho_i^2/12 $$
by the positive series for $[\rho+(1-\rho)\log(1-\rho)]/\rho^2$, with the ratio taken by continuity at zero.

For (3) of capped use

| $A$ | $K$ | $C_-$ | $C_+$ | $\kappa_-$ | $\kappa_+$ |
|---|---|---|---|---|---|
| 1.28 | .118 | .401 | .675 | .192 | .353 |
| 1 | .105 | .521 | .94 | .201 | .378 |

For nonnegative local slope $b$ its upper bounds are $.880,1.003$, respectively. For negative $\rho_i$ use the same square completion. For positive $\rho_i$, the threshold for $y$ is now twelve, since the endpoints of $\log y-1-Qy/(n+y)$ then give $F_0(y)>1.23>1.226\cdot1.003$. Below twelve we have $j_0(y)/y>.148$, so $R_0(1+y)\ge.898 J_0(1+y)$. For the exponential conjugate use the positive series to see that $(\exp(t)-1-t)/t^2$ is increasing. Consequently the coefficient multiplying $e x_i\rho_i^2$ does not exceed
$$ \frac{1.003\cdot.898}{1.226^2}\big[\exp(t)-1-t\big],\qquad
 t=1.226 b_*/.898, $$
where $b_*$ is the respective upper bound. These values are below $.674,.937$. For negative $b$ the proof in capped up to $y=4$ is unchanged. Above four the only change needed for $A=1.28$ is that $t=-\rho_i$ may reach $.34$. The implication from $B_0>(1+1/t)F_0$ and $F_0>.32$ still gives $e<.133$ since $A\le1.28$. The previous endpoint bounds apply with $1+1/.34$ instead of $13/3$, using $(10/.34)\exp(-(1+1/.34))<2.04/\exp(1)$. The coefficient $1.003\sqrt A\exp(-2.983)\cdot2.04$ is below $.118$.

With (1), the smaller-coordinate payments and the first term of (4) of capped cost at most $\kappa_- \rho_i^2$ or $\kappa_+ x_i\rho_i^2$ as appropriate. Thus the remaining negative budgets exceed $.048,.039$ in units of $\rho_i^2$, respectively, and the positive budgets are at least
$$ x_i\rho_i^2(\omega+\rho_i/6+\rho_i^2/12),\qquad \omega=.147,.122. $$

## Peak estimates with endpoint maxima

Keep $D(e)=s_0(1.003 e(D_0-\log e)-b_0)_+$. It vanishes through $.02$. For $.02\le e\le.2$ use $D(e)\le\tau G/\lambda$ as in capped, with the values of $\tau$ in the table. The tangents at $.07619,.07052$ in table order certify the convex part and the right endpoint is positive in both cases. Here and below the [rational test](eight.py) performs the compact comparisons. On $e<r$ the earlier loss coefficient including the factor $1/(1-r)$ is below $.039$.

On $r<e\le.2$ use $a=\max(\rho_j,0)/(1-\tau)$ and the same stationary argument. Subdivide $\rho_j\ge0$ at $0,.30,.40,.48,.52,.551$. As in capped, take $K_0=a(B-1)$ and $h=r(B-.5)(1-.997a_{\min})$ on each subinterval. Write
$$ P(z)=K_0 z+z-(1+z)\log(1+z)+hz^2,\qquad 0\le z\le.2/r-1. $$
We bound $(1-\tau)rP(z)/(.8\rho_j^2)$ by the positive budget coefficient at the lower endpoint. This time a positive maximum at the right endpoint of $z$ is possible.

First consider an interior maximizing $z$. The derivative argument of extension forces $a$ to its upper endpoint. There $K_0>1.65$ and the bound
$$ 1-K_0/(\exp K_0-1)>a+1/(2(B-.5)) $$
follows by splitting at $a=.45$ and using $K_0>2.21$ above that point. Thus a joint maximum with interior $z$ is still at $d=425$. The proof applies on any compact positive $a$-interval and any compact dimension interval, then by exhaustion. The $a=0$ case uses concavity as before.

At the right endpoint, use $a$ at its upper value in the numerator and $\rho_j$ at its lower value in the denominator whenever the numerator is positive. Write
$$ rP(.2/r-1)=(.2-r)\Psi,\qquad
\Psi=K_0+h(.2/r-1)+1-\frac{.2}{.2-r}\log(.2/r). $$
At 425 we have $\Psi<.4$ by direct substitution. The derivative in $L$ is less than $-.08$, since $a<.616$, the derivative of $h(.2/r-1)$ is at most $.2+.017$, and that of the final logarithmic factor before its minus sign is at least $.93$ by $r/.2<.016$. Thus $(.2-r)\Psi$ decreases while positive. The test verifies both the upper endpoint and the interior estimates at 425. The first interval has negative endpoint numerator. For the interior bound the test uses the same tangent argument as in capped on the concave interval of $P$. The complementary convex interval needs only its two endpoints. These checks cover all peak losses, with the factor $1/.8$ paying for the aggregated mass of a winner as in capped.

## Intermediate and broad outputs

For $.2\le e\le.65$ and fixed upper bound $p'$ on $\rho_j$, use (5) of extension with $p'$ in place of its coefficient. The resulting lower bound before multiplication by $e-r$ is concave in $e$. Endpoint estimates are
$$ Z(e,p')=(1+r/e)\log(e/r)-1-p'(B-1)-(B-.5)(1-.997p')(e-r). $$
These increase with $L$ as before, using $r/e<.016$, $(r/e)\log(e/r)<.067$, $(B-.5)r<.017$, $p'+(1-.997p')e<.845$. The ratio $D(e)/(e-r)$ decreases with $e$ here and is largest in dimension 425. All endpoint statements below are in [the exact test](eight.py).

* At $A=1$ the endpoints with $p'=p$ exceed $.19$, whereas the ratio is below $.16$. Thus no loss occurs.
* At $A=1.28$, check the subintervals with endpoints $.3,.5,.6,.65$. On each, both endpoint estimates with $p'=p$ exceed the ratio at the left endpoint.
* On $.2\le e\le.3$ at $A=1.28$ the ratio is below $.19$ and the endpoint estimates with $p'=p$ are positive. If the assigned input is the winner then $m_j\le1-e$ even after deletion, so $x_j\le.8R$ and we may use $p'=.439$. Both endpoint estimates then exceed $.3$. If the assigned input is a different $i$ we have $m_i\le.3$, $x_i\le.668$, $D_i\ge.7$. Its budget after smaller-coordinate costs exceeds
$$ .332^2(5.92\cdot.7-.8-.015-1-.192)>.23, $$
whereas the scaled loss is below $R\cdot.19\cdot.3$. At $e\le.2$ with a different assigned input, $x_i\le.446$, $D_i\ge.8$. Its remaining budget exceeds $(1-1.34\cdot.446)(5.92\cdot.8-.8-.015-1-.192)>1$ and the scaled loss is below $.25$ by the peak table.

For $A=1.28$, $e\ge.65$, $y=1-e$, retain the positive entropy term omitted in (7) of capped. It gives
$$ (G-\rho_j\Delta)/\lambda-D(e)\ge
 -F e+(1-p)Qey+e\log e+(1-p)y\log y-.025-.042. \tag{2} $$
Indeed $D(e)<.042$ from $e=.65$. In replacing $\rho_j$ by $p$ use the same negative-$\Delta$ estimate with $Q>5.92$, costing less than $.0015$, and $(Q+pL)/n<.023$. In the exact expansion the $y\log y$ term has coefficient $1-p$, giving (2). The two logarithmic terms together exceed $-.446$ by monotonicity from $.65$. Hence for an assigned input the polynomial in $e-.65$ from capped, with $t=1-R(1-e)$, becomes
$$ t^2(Q_0 e-.8-.015-t-.192)+R[-.127e+(1-p)Q_0 e(1-e)-.513]. $$
All coefficients exceed $.14$ by the test. This excludes distinct assignments. Without an assignment use $e\log e\ge-y$ in (2) to get a lower bound
$$ -.127-.067-(1-p)\exp(-1+1/(1-p)-.65Q_0)>-.23. $$
The same $-.23$ bound holds throughout by the peak and intermediate estimates.

For $A=1$, $e\ge.65$, use the tangency argument of capped. On $.06\le y\le.35$ the bracket still exceeds $1.8$. Thus $(G-\rho_j\Delta)/\lambda\ge(.449\cdot1.8-.551)(y-1/d)$, which covers $D(e)\le.133\cdot1.003(y-1/d)$ there. On $y\le.06$ we have $D(e)=0$. Write $z=dy-1$. For $7\le z\le.06d-1$ the bracket exceeds $1.23>p/(1-p)$ by the endpoint test. For $0\le z\le7$ and $\rho_j>0$, set $a=\rho_j/(1-\rho_j)\le1.226$. In units of $x_j\rho_j^2/d$ the possible loss is bounded by
$$ [az+z-(1+z)\log(1+z)+.0132z^2]/a^2. $$
This uses $(B-.5)/d<.0132$. The upper endpoint numerator is negative. The same stationary argument forces any positive maximum to $a=1.226$. The tangent at $z=2.65$ bounds the ratio by $.91$, covered by the unused $C_+ V$ payment for the winner since $.94(1-8/d)>.91$.

## Deletion

Apply the deletion calculation of capped replacing $1.3$ by $1+s_-$. The removed contribution after smaller-coordinate and weight-change payments is bounded below by
$$ Q(1-m_i)-1-\delta-J-b_A,\qquad
 b_{1.28}=.120,\quad b_1=.096. $$
In fact the additional loss at $x_i<1$ is at most
$$ x_i[s_--(1+s_-)x_i/(2R)]+\kappa_- s_-^2
 \le R s_-^2/[2(1+s_-)]+\kappa_-s_-^2<b_A. $$
At $x_i\ge1$ it is at most $x_i[s_--(1+s_-)x_i/(2R)+\kappa_+\rho_i^2]$, below $b_A$ using $\rho_i^2\le(x_i-1)/4$ and evaluating the decreasing quadratic from one onward.

For one unassigned output, use $A=1.28$ and delete the pair as in capped. If this output has mass at most $8/d$ the lower bound on $(T_A-M_2)/\lambda$ is
$$ 5.92(1+T)-2(1+.80+.015+.120)-.23(8+RT)>0, $$
where $T$ is one minus the sum of the two assigned maxima. This contradicts the support comparison.

For at least two unassigned outputs, use $A=1$ and delete the same disjoint groups as in capped. Then
$$ Q(1+B_d C-M_2)\ge2Q-4(1+\delta+.012+.096). $$
In [multiple](multiple.md), its derivative test in fact gives $(B_d-B_*)L<1-.99/L$ since for $x\ge d-2$ the error above $1-1/L$ in that estimate, multiplied by $L$, is at most
$$ (L+1)/x^2+2(1+1/x^2)L/(x\log x)<.01. $$
It follows that the left side is at most $Q(1-.99/L)(1-\delta/L)$. This is impossible by $Q\ge L$ and
$$ L+.99+\delta(1-.99/L)>4(1+\delta+.012+.096) $$
using $L>6.052$ and $\delta\le.80$. This proves the claim.

The rational tests use the helper functions of capped.py, extension.py and owner.py. Run from this directory.

```sh
python3 -B eight.py
```
