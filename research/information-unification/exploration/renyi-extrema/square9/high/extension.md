# Extending the posterior comparison to a fixed entropy deficit

This note supplements [owner](owner.md), [multiple](multiple.md), [single](single.md) and [four](four.md), retaining their notation. It uses only their analytic lemmas and the [rational checks](extension.py) below. All logarithms are natural. This is a working proof, with no Lean verification.

Let $d\ge425$, $n=d-1$, $k=d-2$, $L=\log d$, $c=d/n$, $B_*=(k-1/k)/\log k$, $\delta=L-C$. Write $C_A$ for the symmetric capacity at error $A/d$, $\delta_A=L-C_A$, and $S_A$ for its second likelihood moment. Define $H_0=.955L$.

**Result.** In a square channel with full support at an optimal prior, assign each input to an output maximizing its posterior coordinate. Maximize only over positive-mass outputs and break ties arbitrarily. Any padded zero-mass output counts as unassigned. Suppose
$$ \delta_{H_0}\le\delta\le.25,\qquad M_2\ge1+B_* C. $$
Then exactly one output is unassigned and it has mass **above $2.1/d$**. In particular every other output has mass at most $\exp(-C)$. The same conclusion with $1.95/d$ in place of $2.1/d$ holds from the candidate crossing through $\delta_{H_0}$, except for the symmetric optimizer at the crossing itself. These are necessary conditions. To obtain the full line bound in this region one still needs the separate large-output estimate.

## Fixed supporting lines

We first choose one of three comparison errors. Put
$$ r=A/d,\quad v=1-r,\quad l=r/n,\quad Q=\frac{\log(v/l)}{2(v-l)},\quad\lambda=1/Q,\quad
T_A=S_A-d\lambda(\delta-\delta_A). $$
The fourth row is only for the multiple-collision argument.

| $A$ | admissible $\delta$ | $p$ | $J$ | $E$ | $F$ |
|---|---|---|---|---|---|
| 5 | $[\delta_{H_0},.16]$ | .174 | .051 | .068 | .813 |
| 4 | $[.16,.18]$ | .198 | .042 | .077 | .702 |
| 3 | $[.18,.25]$ | .285 | .033 | .113 | .558 |
| 1 | $[0,.25]$ | .285 | .012 | .113 | — |

Put $R=1+p$, $q=(L-\frac12\log A)/(1-A/n)$, $B=cq$ and $\theta=dl+\lambda\log v$. The following bounds hold with the parameters of each row:
$$ e^\delta\le R,\quad Q\ge5.23,\quad Q\ge(5.23/6.053)L,\quad
cQ\le B,\quad 0\le Q\theta\le r(B-1)<J,\quad L-Q<F\quad(A>1). $$
Indeed $Q\ge L-\frac12\log A-\frac12(1/n+A/(d-A))$. For the lower bound on $\theta$ use $-\log v\le r/v$. The quantities $q$ and $B$ have derivatives between $.9$ and one as functions of $L$, directly from their formulas, so $r(B-1)$ decreases. We also use $\alpha=Q\epsilon/n<.015\epsilon$ for $\epsilon>0$.

**Support comparison.** For $A=5,4,3$ on the displayed intervals,
$$ T_A < 1+B_* C. \tag{1}$$
Here are details because the first interval has small slack. The [crossing bracket](owner.md) gives
$$ d-2.003+1.98/L < B_*L < d-1.65,\qquad B_*L>d-2. $$
Since $Q<L$ for these three parameters, it suffices to check at the lower endpoint $\delta_0$. Multiplying the required difference by $Q$, we obtain
$$ Q[D_r+1+B_*(L-\delta_0)-d]+d(\delta_0-\delta_A),\qquad D_r=2A-A^2/n. $$
The coefficient of $Q$ is negative. Indeed $d\delta_0\ge H_0(2L+1-\log H_0-.017)$, using $-v\log v\ge v(1-v)$, $\log(1-1/d)\ge-1/n$ and $H_0/d+1/n<.017$ for the first endpoint. The other endpoints are larger. Thus $B_*\delta_0>10$. Use $Q\le q$ and $d\delta_A\le A(2L+1-\log A)-(A+A^2/2)/d$. After cancellation a lower bound is
$$ -q(1.003-1.98/L-A^2/n)-A+G\,D_0/L+(A+A^2/2)/d, \tag{2} $$
where $G=\frac12\log A-q(A/n-1.65/d)$ and $D_0=H_0(2L+1-\log H_0-.017)$ for $A=5$, $D_0=d\delta_0$ otherwise. This exceeds $.019$ at $d=425$ for all three choices, by [the exact test](extension.py). It increases thereafter. Indeed $G$ is positive and increasing since $A/n-1.65/d$ decreases at logarithmic rate at least one while $q'/q<1$. The derivative of $G D_0/L$ exceeds $1.33$, using $.955G(2-1/L)$ for $A=5$ and $(1-1/L)G D_0/L$ otherwise. The derivative of $q(1.003-1.98/L-A^2/n)$ is at most
$$ 1.003+(A^2/n)(qd/n-.9)<1.279 $$
because $(qd/n-.9)/n$ decreases and $q<5.55$ at 425 for these three values of $A$. The final term of (2) costs less than $.042$ in the derivative. This proves (1).

## Posterior budget

Use [four](four.md), with actual $\delta$ and comparison $r$. Write $u$ for the random posterior, $x_i=d\Pr(X=i)$, $a_i=x_i-1$, $D_i=\mathbb E[1-u_i\mid X=i]$, $D=d-M_2=\sum_iD_i$, $H$ and $W$ as in [owner](owner.md). The identity is
$$ (T_A-M_2)/\lambda=d\mathbb E W/\lambda+\sum_i a_i^2 [H(a_i)-\delta-Q\theta+QD_i]. \tag{3}$$
The table entries $E,J,F$ are numerical bounds, distinct from expectation $\mathbb E$ and functions of the same letters. Since $M_2\ge1+B_* C$, we have $D<1+d\delta/L$. With $V(u)=1-\sum u_i^2$, $2\mathbb E V(u)\le2R D/d<E$ by the table. As before, if $m_i$ is the maximum posterior of input $i$ and $Y$ the scaled output mass at its assigned location,
$$ Y m_i\le x_i\le R m_i,\qquad Y\le R,\qquad D_i\ge1-m_i. $$

The prior brackets in (3) exceed $.33$ on negative deviations, and on nonnegative deviations are at least
$$ .4975-\delta_{\max}/2-J+\tfrac16\log x_i $$
using the upper endpoint of the table interval. The case $D_i>.36$ follows from $H\ge-1$. Otherwise the [conditional entropy estimate](../../uniform-prior/prior.tex) still applies since $(d/x_i-1)/D_i>900$ for positive $D_i$. For $z=-\log x_i$ the tangent bound of owner gives
$$ QD_i\ge (z+\delta-t)/(1+(z+b)/5.23),\quad b\ge-.14-\log t. $$
Indeed $6.053-5.23-.97<-.14$ and $z-.97-\log t>0$ for the choices here. For a negative numerator use $QD_i\ge0$. For $z\le0$ take $t=.005,b=5.16$ and $H\ge.5-2z/3$. For $z>0$ after subtracting $\delta$ use the largest $\delta$ and the maximum over
$$ (t,b)=(.02,3.773),(.05,2.856),(.1,2.163),(.2,1.470). $$
The [rational test](extension.py) uses the same intervals and Taylor bounds as owner.

For each posterior let $j$ maximize its entries, $\epsilon=1-u_j$, $s=\epsilon/n$, and $G,\Delta$ the symmetric posterior terms as in owner. Each smaller-coordinate summand in the decomposition of $W$ has lower bound
$$ -\lambda(a_i^2/d)(K_i+2V),\qquad K_i=.066\ (a_i\ge0),\quad K_i=.122\ (a_i<0). \tag{4}$$
Here are modifications to [the proof](owner.md) to cover the larger deviations. Its notation $b=g'(s)/\lambda$, $x=u_i/s$, $R(x)=J(x,1)-\alpha(x-1)^2$ and $F(y)=j_0(y)-\alpha y$ is local to this paragraph. At $\epsilon=0$ the sum vanishes. Otherwise
$$ b\le1.003,\quad -b\le
\begin{cases}-.19-\log\epsilon&\epsilon\le.1,\\-.165-\log\epsilon&\epsilon>.1,\end{cases} $$
since $n^2vl=(1-1/d)(1-r)A$. For $b\ge0$, $F(y)>.40$ on $y\ge1.2$ by concavity up to six, then by the endpoints of $\log y-1-Qy/(n+y)$. Thus $.285\cdot1.003<.715\cdot.40$ excludes a loss there. On $0<y\le1.2$, $F(y)/y\ge.5/(1+1.2/3)-.015>.34$ by Jensen. For $x<1$ the previous $.5-\alpha$ works. The square completion costs at most $1.003^3\epsilon/(4\cdot.715\cdot.34)<2V$.
For $b<0$ and negative $a_i$, use owner's entire negative-deviation proof with $w=1$. The bounds there need only $Q\le1.014L$, $\alpha<.015\epsilon$ and weaker upper bounds on $-b$. For $b<0$ and positive $a_i$ use the same conjugate bound as owner. If $\epsilon>.1$, $-b<2.138$ up to $.2$ and $-b<1.445$ thereafter, so the bound is at most $3.2\epsilon$ and $2\epsilon$ respectively. For $\epsilon\le.04$ replace $-b$ by $B_0=-.19-\log\epsilon>3$ to obtain $.504\epsilon B_0^2$. Subtracting $3.84\epsilon$ leaves less than $.065$ by differentiation, with the maximum at $B_0=1+\sqrt{1+3.84/.504}$. For $.04<\epsilon\le.1$ use $B_0>2.11$ and $.55\epsilon B_0^2$. Subtracting $3.6\epsilon$ leaves less than $.058$ at $.04$ and decreases thereafter. This proves (4).

After the small-coordinate charges the remaining negative-deviation budgets per $a_i^2$ exceed $.140,.131,.095,.095$ in table order. For positive deviations they exceed $.232,.222,.160,.18$, respectively, plus $(\log x_i)/6$.

## Largest coordinate, including arbitrarily large dimensions

Write $t=\epsilon-r$. If $t<0$, the argument of [four](four.md) gives $\Delta\le0$ and the loss in $(G-a_j\Delta)/\lambda$ is at most
$$ \frac{r(B-1)^2}{2(1-2Br)} a_j^2. $$
Only negative deviations lose. With the factor $1/(1-r)$ this coefficient is below $.128,.104,.081,.032$ respectively by monotonicity and the [rational check](extension.py). If an output is assigned to its winner and $a_j<0$ then $Y\le x_j/(1-r)\le1/(1-r)$. The same bound on the total scaled mass holds even without assignment when summing all such outputs for one winner.

Suppose $0<t$ and $\epsilon\le.5$. Then $\Delta>0$ as in four, using $J(\epsilon,r)\le Lt$, $v+l-\lambda>.79$ and $t\le.5$. Put $a=\max(a_j,0)$ and $z=t/r$. The expansions in [owner](owner.md) and $J(1-\epsilon,v)\ge t^2/2$ give
$$ \frac{G-a_j\Delta}{\lambda t}\ge j_0(z)-a(B-1)-(B-.5)(1-.997a)t, \quad j_0(z)=\frac{(1+z)\log(1+z)-z}{z}. \tag{5} $$
Here $cQ/(n(cQ-.5))<.003$.

For $.2\le\epsilon\le.5$ use $a=p$ in (5), which decreases the bound. By concavity of $j_0$ it suffices to check the endpoints. At $e=.2,.5$ a lower bound is
$$ (1+r/e)\log(e/r)-1-p(B-1)-(B-.5)\gamma(e-r) $$
where $\gamma=1$ at $.2$ and $1-.997p$ at $.5$. These expressions exceed $.18$ and $.13$, respectively, at 425 and increase with $L$. Indeed $R_0=r/e\le.059$, $R_0\log(e/r)<.168$, $B'\le1$, $p+\gamma e<.644$ and $(B-.5)r<.057$. The derivative
$$ 1+R_0-R_0\log(e/r)-B'[p+\gamma(e-r)]-(B-.5)\gamma r $$
is therefore positive.

For $r<\epsilon\le.2$ the following table bounds the possible loss in $(G-a_j\Delta)/\lambda$, **multiplied by $R$**, by $U a_j^2$.

| $A$ | lower value $a_0$ | upper value $a_1$ | $U$ | tangent point |
|---|---|---|---|---|
| 5 | 0 | .174 | .214 | 1.52118 |
| 4 | 0 | .198 | .187 | 1.84927 |
| 3 | 0 | .18 | .147 | 1.53273 |
| 3 | .18 | .285 | .184 | 3.49433 |
| 1 | 0 | .285 | .075 | 3.6872 |

Here is the key uniform argument. Replace $1-.997a$ in (5) by $\gamma=1-.997a_0$. With $h=\gamma r(B-.5)$, $K=a(B-1)$, put
$$ P(z)=Kz+z-(1+z)\log(1+z)+hz^2. $$
We must bound $Rr P(z)/a^2$ on $0\le z\le.2/r-1$. The upper endpoint has negative $P$ by the $.2$ test above. At $a=0$ the loss is zero by concavity of $j_0$ and the two endpoints. For $a>0$ a positive maximum occurs at an interior $z$ with
$$ K=\log(1+z)-2hz,\qquad z\le1/(2h)-1. $$
At any such point $a\partial_a P-2P=(z+2)\log(1+z)-2z>0$. Thus the largest ratio occurs at $a_1$. More explicitly, on any compact positive interval of $a$ the joint maximizer cannot lie below its right endpoint by this partial derivative.

Now fix $a=a_1$. At an interior maximizing $z$,
$$ \frac{\partial_L(rP)}{rz}=a_1B'+(h+h')z-1+\frac{\log(1+z)}z
\le a_1+\frac{1}{2(B-.5)}-1+\frac{\log(1+z)}z<0. $$
Indeed $h+h'=\gamma rB'$, $B>5.32$, and $z\ge\exp(K)-1$. For $a_1\le.198$, $K>.75$ so $1-\log(1+z)/z>.328$. For the other two cases $K>1.29$ so the same difference exceeds $.50$. On any compact dimension interval the positive joint maximum is therefore at its smallest $L$, since a maximizing $z$ is strictly interior. This step avoids any bound on $a(B-1)$ independent of dimension.

At 425 the positive maximum lies on the concave interval $[0,1/(2h)-1]$. The [rational test](extension.py) bounds it by a tangent at the indicated point, bounding the value above and adding the absolute slope bound times the interval length. Increasing $B$ to its rational upper bound preserves negativity at the right endpoint $.2/r-1$, so it is valid to use the concave interval for that enlarged expression. This proves the table.

In all three support cases the remaining prior budgets strictly cover these costs when the output is assigned to its winner. In the last $A=3$ interval use $.160+\log(1.18)/6>.184$. If the assigned input is different from the winner and $\epsilon\le.2$, it has $m_i\le.2$, $x_i\le.257$, $D_i\ge.8$. Its budget exceeds
$$ .743^2(5.23\cdot.8-1-.25-.051-.235)>1, $$
whereas the loss on this output is below $.22$. At $t=0$ the loss vanishes.

## Broad outputs

Take $e=\epsilon\ge.5$, $y=1-e$, for $A=3,4,5$. We have
$$ \frac{G-a_j\Delta}{\lambda}
\ge -F e+(1-p)Q e(1-e)-H_2(y)-.023,\qquad H_2(y)=-y\log y-e\log e. \tag{6}$$
Indeed replace $a_j$ by $p$ with cost at most $.004$ in these units. The estimate
$$ \Delta/\lambda\ge(y-s)[Q(1-\theta-y-s)+\log y] $$
has a nonnegative right side for $.04\le y\le.5$ by the endpoints and concavity. For smaller $y$ the negative part is at most $\exp(-1-.94\cdot5.23)<.003$, and $p-a_j\le1.285$. Now use the exact expansion in [single](single.md), with comparison entropy $\delta_A$ in place of its actual entropy. We have $\delta_A-Q(2r-cr^2)=-\log v-cQr^2>0$. The finite-dimension loss is at most $(Q+pL)/n<.019$. This gives (6).

For a broad output assigned to $i$, we have $m_i\le1-e$, $a_i\le R(1-e)-1<0$, $D_i\ge e$. Its remaining prior budget is at least
$$ (1-R(1-e))^2(5.23 e-1-\delta_{\max}-J-.122-E). $$
Adding
$$ R[-F e+(1-p)5.23e(1-e)-.717] $$
gives a polynomial with all coefficients positive in $e-.5$ by [the exact test](extension.py). Since $H_2(y)<.694$, the budget covers any loss after multiplication by $Y\le R$. Equations (3) and (1) now rule out distinct assignments.

For use without an assignment, (6) and $H_2(y)\le y(1-\log y)$ imply
$$ (G-a_j\Delta)/\lambda\ge -F-.023-\exp(-(1-p)5.23/2)\ge-N $$
where $N=.96,.86,.75$ for $A=5,4,3$, respectively. This bound holds throughout the simplex since the earlier bounds for $e\le.5$ are stronger.

## Deletion and collisions

For any set $I$ of removed indices let $t=\sum_{i\in I}u_i$, and let $z$ be $u/(1-t)$ off $I$ with zeros on $I$, using any probability vector supported outside $I$ if $t=1$. The [deletion argument](single.md) applied to (3) gives
$$\begin{aligned}
 (T_A-M_2)/\lambda\ge {}& d\mathbb E[(1-t)W(z)]/\lambda\\
 &+\sum_{i\notin I}a_i^2[H(a_i)-\delta-Q\theta+QD_i]\\
 &+\sum_{i\in I}[(Q-x_i)D_i-1-\delta-Q\theta].
\end{aligned}$$
For the smaller coordinates (4) still applies since $(1-t)V(z)\le V(u)$. Write $\kappa=.122+E\le.235$. For every removed index, its cost after this payment is bounded using
$$ x_i(1-m_i)+\kappa(x_i-1)^2
\le \kappa+\frac{R(1-2\kappa)^2}{4(1-R\kappa)}<.366. \tag{7} $$
Indeed $0\le x_i\le Rm_i$ and the left side is convex in $x_i$. At zero it is $\kappa$ and at $Rm_i$ maximize the resulting concave quadratic in $m_i$. The maximum increases with the allowed $R$ and $\kappa$ by its original definition, so $R=1.285$, $\kappa=.235$ suffice. This joint estimate is sharper than bounding the two terms separately.

**Exactly one unassigned output.** Use the relevant support row $A=5,4,3$. Remove the unique pair sharing an output, as in single. For every other assigned output the surviving input $i$ satisfies
$$ m_i\le z_i,\quad x_i\le Rm_i,\quad D_i\ge1-m_i,\quad Y'z_i\le x_i,\quad Y'\le R $$
when $Y'=d q_j(1-t)>0$. These inequalities suffice for all the preceding assigned costs including the negative peak case. Put $T=1-\sum_{i\in I}m_i\ge0$. If the unassigned mass is at most $2.1/d$, the two residual outputs have total scaled weight at most $2.1+RT$. By (7) the resulting lower bound is
$$ (T_A-M_2)/\lambda\ge Q(1+T)-2(1+\delta_{\max}+J+.366)-N(2.1+RT)>0. $$
This follows at $T=0$ in each row from $Q\ge5.23$, and $Q>NR$. It contradicts (1).

**At least two unassigned outputs.** Use $A=1$ and remove a triple sharing an output or two disjoint pairs, each sharing an output, as in [multiple](multiple.md). We pay for the largest coordinate without assignments. For $\epsilon\le.2$ use the peak bounds above, with aggregated scaled mass at most $x_j/(1-\epsilon_{\max})$ for each winner off $I$. Indeed the weighted $j$-coordinate equals $x_j$ after multiplying by $d$ and averaging. Negative peaks cost at most $.032a_j^2$. Positive peaks cost at most $(.075/.8)a_j^2$, since the table already includes $R$. These are covered strictly. The intermediate outputs have no loss.

For $y=1-\epsilon\le.5$ at $A=1$, the tangency argument in [multiple](multiple.md) applies with $z_0=dy-1$ and $0\le d(m-g(s))\le\lambda(y-1/d)$. Here $m=-vl$ is the scalar in the definition of $W$. We have
$$ G/\lambda\ge(y-1/d)[j_0(z_0)-(B-.5)z_0/d],\qquad \Delta=G+d(m-g(s)). $$
For $z_0\ge1.2$ the bracket exceeds $.40>.285/.715$ by concavity and endpoint evaluation at $1.2,d/2-1$. For $z_0\le1.2$ it is at least $.34 z_0$ by Jensen. Hence for $a_j\le0$ there is no loss. Otherwise the loss is at most $\lambda a_j^2/(4\cdot.715\cdot.34d)$, covered by the unused $2V$ term of (4) at index $j$ since $V\ge1-2.2/d$. This payment is pointwise before averaging and applies to the normalized posterior as well.

At $A=1$, $T_A=1+B_d C$ with $B_d=(n-1/n)/\log n$ and $\lambda<1/L$. The removed maxima satisfy $\sum_{i\in I}(1-m_i)\ge2$. Therefore (7) gives
$$ 1+B_d C-M_2\ge 2-4\lambda(1+.25+.012+.366)>2-6.512/L. $$
The left side is at most $(B_d-B_*)L<1-.9/L$ by multiple, impossible for $L>6$. This completes the fixed-deficit region.

## From the crossing through the start of this region

On $A_\times\le A\le H_0$ at the **actual** comparison error the line is at least symmetry. For a contender reaching the line the proof of [owner](owner.md) applies directly to distinct assignments, and [multiple](multiple.md) only needs both $M_2\ge S_A$ and $M_2\ge1+B_* C$, which hold here. At distinct assignments equality with symmetry can only matter at the crossing. Thus for **strict line violations**, or at points strictly below the crossing, a collision is necessary. For the one-unassigned case improve [single](single.md) by (7) with $R=1.168$, $\kappa=.186$, giving an upper bound $.334$ in place of $.366$. Its pair budget is at least $Q(1+T)-2(1+.155+.059+.334)$. This exceeds
$$ (1.95+1.168T)(1.04+.5\log w) $$
since $Q\ge5.16w$, $w\ge1$ and both differences are positive and increasing from one. The claimed threshold $1.95$ follows. At the crossing itself the symmetric optimizer is the distinct-assignment exception.

## Reproduction

Run from this directory. The second script imports the rational routines of the first. Its logarithm bounds use at most ten copies of the 12-term positive atanh series on $[1,2]$, with total omitted tail below $10^{-10}$. Decimal outputs are diagnostics printed only after the rational assertions.

```sh
python3 -B owner.py
python3 -B extension.py
```
