# One nat of entropy deficit via rowwise entropy payments

This note extends [eight](eight.md) using the identities and notation in [capped](capped.md). It uses direct likelihood calculations and an [exact rational test](one.py). It has no Lean certification.

**Claim.** Let $d\ge425$ and $.80\le\delta=\log d-C\le1$. In a square channel with full support at a Shannon-optimal prior assume $M_2\ge 1+B_*C$, $B_*=(d-2-1/(d-2))/\log(d-2)$. Assign each input to an output maximizing its posterior coordinate among positive-mass outputs and break ties arbitrarily. Exactly one output is unassigned, its mass exceeds $8/d$, and every other output has mass at most $\exp(-C)$.

Two ideas make the larger interval possible. First, the expensive smaller-coordinate deviations are paid using the conditional entropy of their own input row. This is especially effective for large prior masses because those rows have a small remaining entropy. Second, in deleting colliding groups we keep the complete entropy of the removed mass and use how much spread each row needs below its posterior maximum.

## Weights, support lines and prior payments

Retain $n=d-1$, $L=\log d$, $c=d/n$, $r=A/d$, $v=1-r$, $l=r/n$, $Q=\log(v/l)/(2(v-l))$, $\lambda=1/Q$, $q=(L-\frac12\log A)/(1-A/n)$, $B=cq$ and $\theta=dl+\lambda\log v$. Put $R=2.719$, $p=.633$. Use these parameters in the formulas of capped.

| $A$ | $s_-$ | $Q_0$ | $J$ | $F$ | $D_0$ | $s_0$ | $b_0$ | $\tau$ | $K$ | $\eta_-$ |
|---|---|---|---|---|---|---|---|---|---|---|
| 1.2 | .35 | 5.95 | .015 | .094 | .124 | .184 | .11 | .125 | .115 | .322 |
| 1 | .34 | 6.04 | .012 | .003 | .030 | .180 | .11 | .104 | .105 | .420 |

For clarity, $x_i=d\Pr(X=i)$, $a_i=x_i-1$, $D_i=\mathbb E[1-u_i\mid X=i]$ and $m_i$ is the maximum of the posterior coordinate $u_i$. Thus $x_i\le e^\delta m_i\le Rm_i$. Use
$$ \rho_i=\begin{cases}1-1/x_i&x_i\ge1,\\-\min(1-x_i,s_-)&x_i<1,\end{cases}
\qquad \beta_i=1-\rho_i,\qquad \sigma=d^{-1}\sum_i(a_i-\rho_i)\le s_0 . $$
The calculation from capped gives this last bound, and $\rho_i\le p$. All other parameter bounds hold as there, namely $Q\ge Q_0\max(1,L/6.053)$, $cQ\le B$, $0\le Q\theta\le r(B-1)<J$, $L-Q<F$ and $F+r(B-1)+q/n<D_0$. These use endpoint evaluations in [one.py](one.py).

Use $A=1.2$ for the distinct-assignment and one-collision cases. The tangent line $T_A$ from capped again satisfies $T_A<1+B_*C$. Indeed at $\delta_0=.8$ the support test (2) of [extension](extension.md) has margin above $.25$ at 425. Here its coefficient $G=\frac12\log(1.2)+q(.45/d-1.2/(dn))$ exceeds $.091$ with $G'>-.007$. Thus $(d\delta_0G/L)'>3$, more than paying for the remaining derivatives as in capped. For multiple collisions use $A=1$, so $T_A=1+B_d C$, $B_d=(n-1/n)/\log n$.

Keep identities (1) and (2) of capped, including $g(t)=t(1-t)+\lambda t\log t-\theta t$, $m=-vl$,
$$ W(u)=\sum_i\beta_i g(u_i)-dm,\quad
 P_i=(1-\beta_i x_i)(QD_i-\delta-Q\theta)-\beta_i x_i\log x_i+a_i,\qquad
 (T_A-M_2)/\lambda=d\mathbb E W/\lambda+\sum_i P_i. $$
For $x_i>1$,
$$ P_i/(x_i\rho_i^2)\ge H_8(\rho_i):=\sum_{j=0}^7\frac{\rho_i^j}{(j+1)(j+2)} $$
by the positive series in eight. For $x_i<1$ we have $P_i\ge.209\rho_i^2$. To check this with $D_i\le.36$ use $z=-\log x_i$ and the same prior calculation as in capped, with
$$ g_t(z)=Q_0(z+1-t)/(5.083-\log t+z)-1-J \le QD_i-\delta-Q\theta. $$
For $1-x_i\le s_-$ use $.5-2z/3+g_{.12}(z)$ as lower bound for $P_i/\rho_i^2$ and check the endpoints by concavity. Above that range use the maximum over $t=.12,.16,.20,.24$ as the lower bound substituted in the exponential test of capped, now with threshold $.209s_-^2$. Beyond $z=4$ the single choice $.20$ suffices. For $D_i>.36$ and $x_i<1$ a simple bound suffices when $D_i\ge.38$, since
$$ P_i\ge(1-\beta_i x_i)(Q_0 D_i-\delta-J-(1-x_i))\ge.209\rho_i^2. $$
The tangent calculation remains valid through $.38$ since $(d/x_i-1)/D_i>1100$ there. This also covers the intervening range.

## Entropy in place of a uniform variance charge

Write $h(t)=-t\log t$, including $h(0)=0$. For any input,
$$ d\mathbb E h(u_i)=x_i(\delta-\log x_i). \tag{1}$$
For each posterior let $j$ maximize its entries, $e=1-u_j$, $s=e/n$ and
$$ G=g(1-e)+ng(s)-dm,\quad\Delta=g(1-e)-g(s),\quad\mu(e)=-dg(s)/\lambda. $$
As in capped,
$$ W/\lambda=(G-\rho_j\Delta)/\lambda-\sigma\mu(e)
  +\sum_{i\ne j}\{\beta_i[g(u_i)-g(s)]-g'(s)(u_i-s)\}/\lambda . \tag{2} $$
At $e=0$ the sum vanishes. We bound the negative part of each summand by
$$
 \begin{cases}
 \rho_i^2[K/d+\eta_- h(u_i)/\log n]& x_i<1,\\
 \rho_i^2[Kx_i/d+\eta_+ h(u_i)]&x_i\ge1.
 \end{cases}\tag{3}
$$
In the second line take the first applicable row.

| upper bound on $\rho_i$ | $Y$ | $\eta_+$ |
|---|---|---|
| .25 | 1.5 | .13 |
| .45 | 4 | .16 |
| .50 | 6 | .18 |
| .55 | 12 | .22 |
| .575 | 14 | .24 |
| .633 | 24 | .29 |

As before write $z=u_i/s$, $b=g'(s)/\lambda$, $\alpha=Qs<.015e$, $J_0(z)=z\log z-z+1$, $R_0(z)=J_0(z)-\alpha(z-1)^2$. The loss before taking the positive part is
$$ s[\rho_i b(z-1)-\beta_i R_0(z)]. $$
For $b<0$ the smaller-coordinate argument in capped gives the first term of each line of (3) alone. The bound $1.003\sqrt A\exp(-2.983)\cdot2.04<K$ still holds. In the case $y=z-1\ge4$, $-\rho_i$ can now reach $.35$. Positive loss still implies $e<.133$ from $B_0>(1+1/.35)\cdot.32$, and the endpoint tests there hold using $1+1/.35$ in place of $13/3$, starting with $(10/.35)\exp(-(1+1/.35))<2.04/\exp(1)$.

For $b\ge0$ use $b\le b_* =.912$ for $A=1.2$ and $b_*=1.003$ at $A=1$. If $\rho_i=-t<0$, only $z<1$ can lose and $R_0(z)\ge.97J_0(z)$. The convex conjugate of $J_0$ with $\exp(-w)\le1-w+w^2/2$ at $w=(tb+\eta_-t^2)/(.97(1+t))$ gives
$$ tb(1-z)-.97(1+t)J_0(z)-\eta_-t^2 z
 \le t^2\left[-\eta_-+\frac{(b_*+\eta_-t)^2}{1.94(1+t)}\right]. $$
The bracket decreases through $.35$ since $(2+.35)\eta_-<b_*$. Its value at zero is below $K/1.003$. Use $s\le1/n$ and $s z=u_i\le1/n$, so $u_i\le h(u_i)/\log n$.

If $\rho_i>0$ only $y=z-1>0$ can lose. With $F_0(y)=j_0(y)-\alpha y$, $j_0(y)=J_0(1+y)/y$, the range $y\ge Y$ in the table has no loss. Up to 24 use concavity with endpoints $Y,24$ to get $F_0(y)>1.003\,\rho_i/(1-\rho_i)$. Beyond that use the endpoint test on $\log y-1-Qy/(n+y)$ as in capped, giving a lower bound above $1.73$. Thus assume $0<y\le Y$ and
$$ R_0(z)\ge\gamma J_0(z),\qquad\gamma=1-.015Y/j_0(Y). $$
Divide the loss by $u_i=s z$. Maximizing over $z>0$ gives the bound
$$ \beta_i\gamma[w-\log(1+w)]\le
 \frac{\rho_i^2 b^2}{2\gamma(1-\rho_i)+\rho_i b},\qquad w=\rho_i b/(\beta_i\gamma), $$
since $\log(1+w)\ge 2w/(2+w)$. The rational test checks that with $b=1.003$ and the upper endpoint of $\rho_i$ this is at most $\rho_i^2\eta_+\log(424/(1+Y))$. Use $u_i\le(1+Y)/n$ to prove (3).

## Winner payments including intermediate outputs

By (4) of capped we may charge
$$ \sigma\mu(e)\le\frac{.11}d\sum_{x_i\ge1}x_i\rho_i^2 + D(e),\qquad
 D(e)=s_0(1.003 e(D_0-\log e)-.11)_+ . $$
The remaining expression at the winner is
$$ Z_j=(G-\rho_j\Delta)/\lambda-D(e). $$
At $x_i<1$, (1) and (3) cost at most $(K+\eta_-/6.04)\rho_i^2$ since $x(1-\log x)\le1$. At $e<r$ there can be a loss on $Z_j$ only for $\rho_j<0$. By extension its coefficient on $\rho_j^2$, including the factor $1/(1-r)$ for the aggregated mass, is bounded by
$$ \frac{r(B-1)^2}{2(1-2Br)(1-r)}<.037,\ .032 $$
respectively. This uses $D(e)=0$ through $.02$. For any given winner the total scaled weight of its peaks with $e<r$ is at most $x_j/(1-r)$, and $x_j<1$ in the losing case. Thus the whole cost per negative deviation so far is below $.209\rho_i^2$ in either row. When $e=r$ the term $Z_j$ vanishes.

At $x_i\ge1$ subdivide $\rho_i$ at
$$ 0,\ .25,\ .35,\ .45,\ .50,\ .55,\ .575,\ .60,\ .615,\ .625,\ .633 . $$
For each interval $[a,b]$ take $\eta_+(b)$ from (3) at $b$. The remaining positive payment is at least $x_i\rho_i^2 J_a$, where
$$ J_a=H_8(a)-.11-K-\eta_+(b)(1+\log(1-a))>0 $$
by (1). We will show that
$$ Z_j\ge -(1-e)\rho_j^2 J_a \tag{4}$$
for $r\le e\le.72$ at $A=1.2$ and $r\le e\le.70$ at $A=1$. If $\rho_j<0$ the lower bound is zero here. This covers all occurrences of each winning input $j$, since $d\mathbb E u_j=x_j$. No assignment is used. On $r<e\le.72$ we have $\Delta>0$ by the expansion of [owner](owner.md) with $J(e,r)\le L(e-r)$, $v+l-\lambda>.82$ and $e-r<.72$. Hence negative $\rho_j$ can be replaced by zero on that range.

**Peaks.** For $e\in[.02,.2]$, $D(e)\le\tau G/\lambda$ by the proof of (6) in capped. Here the tangents to
$$ \tau[e\log(e/r)-e+r-(B-.5)(e-r)^2]-s_0[1.003e(D_0-\log e)-.11] $$
at $.077049,.081808$, respectively, cover the convex part at 425 and the right endpoint is positive in both cases. The expression increases in $L$.

Use the stationary argument of eight for $r<e\le.2$. Put $w=\max(\rho_j,0)/(1-\tau)$, $\gamma=1-.997a/(1-\tau)$, $K_1=w(B-1)$, $h_1=r(B-.5)\gamma$, $z=e/r-1$ and
$$ P(z)=K_1z+z-(1+z)\log(1+z)+h_1 z^2 . $$
The loss is bounded by $(1-\tau)rP(z)$ when this is positive. We compare this bound with $.8\rho_j^2 J_a$. At the upper endpoint in $z$ use
$$ rP(.2/r-1)=(.2-r)\Psi,\qquad
\Psi=K_1+h_1(.2/r-1)+1-\frac{.2}{.2-r}\log(.2/r). $$
At 425 we have $\Psi<.8$ by substitution. Its derivative in $L$ is less than $-.07$. In fact the last term before its minus sign has derivative at least $.93$, whereas $w\le.724$, $(B-.5)r<.0156$ and $\gamma\le.612$ whenever $w>.5$. Use $\gamma\le1$ otherwise. Thus $(.2-r)\Psi$ decreases while positive. The test at 425 uses the upper endpoint $b$ in the numerator and lower endpoint $a$ in the denominator, with negative numerator on the first interval.

For any interior maximizing $z>0$, the same argument as in extension forces $w=b/(1-\tau)$ and $z\ge\exp(K_1)-1$. There
$$ 1-K_1/(\exp K_1-1)>w+1/[2(B-.5)]. $$
Use $B-1>4.99$, $.275\le w\le.724$ and concavity of $1-4.99w/(\exp(4.99w)-1)$ (by differentiation), so only the endpoints are needed. Hence the derivative of $rP$ in $L$ at such a maximum is negative as in extension. At 425 the test uses a tangent on the concave interval of $P$ and endpoints on any residual convex interval. The case $w=0$ follows from concavity of $j_0$ and the endpoints. This proves (4) through $.2$.

**Intermediate range.** Put $t=e-r$. At $.2\le e\le.72$ use (5) of extension with $b$ in place of its coefficient and the larger lower bound
$$ J(1-e,v)\ge t^2/2+t^3/6+t^4/12+t^5/20 $$
by its positive series. This gives
$$ (G-\rho_j\Delta)/\lambda\ge
 t Z+(1-b)(t^3/6+t^4/12+t^5/20), $$
$$ Z=(1+r/e)\log(e/r)-1-b(B-1)-(B-.5)(1-.997 b)t . $$
The derivative of $Z$ in $L$ is positive by $r/e\le.0142$, $(r/e)\log(e/r)<.061$, $b+(1-.997b)e<.90$, $(B-.5)r<.0156$ and $B'\le1$. For the directed test put $r_0=A/425$, $B_0=B(425)$. On a box $u\le e\le w$ use
$$ Z_0=(1+r_0/w)\log(u/r_0)-1-b(B_0-1)-(B_0-.5)(1-.997b)(w-r_0). $$
Use $tZ\ge\min((u-r_0)Z_0,w Z_0)$, $t\ge u-r_0$ in the higher powers, $D(e)\le s_0(1.003w(D_0-\log u)-.11)_+$ and add $(1-w)a^2 J_a$. The rational test subdivides until positivity on every box up to $.72$ or $.70$ respectively. For negative $\rho_j$ use the first interval with $a=0$. This proves (4).

## Broad outputs

**Flat tangency.** At $A=1$ and $e\ge.70$ expand directly at the uniform posterior. We have $g(1/d)=m$. Put $\xi_i=du_i$, $\alpha=Q/d$, $0\le b=g'(1/d)/\lambda\le1.003$. Then
$$ W/\lambda=-dQvl\,\sigma+
 d^{-1}\sum_i\left[\beta_i(J_0(\xi_i)-\alpha(\xi_i-1)^2)-\rho_i b(\xi_i-1)\right]. $$
The first term fits the $.11$ payment since $dQvl<.015$. Apply the proof of (3) for nonnegative slope to every index including the maximum with $s=1/d$. For $24\le y=\xi_i-1\le.30d-1$, use $\log y-1-Qy/d>1.73$ by concavity and the endpoints. Thus no additional payment is needed at all.

**Broad outputs at $A=1.2$.** Let $e\ge.72$, $y=1-e$. By (2) of eight,
$$ Z_j\ge -.094e+.367 Q e(1-e)+e\log e+.367 y\log y-.027-.041 . \tag{5} $$
Indeed $D(e)<.041$ by monotonicity from $.72$, $(Q+pL)/n<.024$, and the negative-$\Delta$ correction is below $.002$ using $Q\ge5.95$, $\theta<.003$ and $p-\rho_j<1$. The sum of the logarithmic terms exceeds $-.368$ by monotonicity from $.72$.

For an assigned input $i$ we have $m_i\le1-e$, $b=1-x_i\ge t=1-R(1-e)>0$, $D_i\ge e$. Since $-\log x_i\ge b+b^2/2$,
$$ P_i\ge(1-\beta_i x_i)(QD_i-\delta-J-b)+\beta_i x_i b^2/2 . $$
Use $1-\beta_i x_i\ge b^2$, $\beta_i x_i\ge1-b$, and deduct at most $.210\rho_i^2$ for all costs already reserved, including possible peak losses on other outputs. The remainder is at least
$$ t^2(5.95e-.515-1.5t-.210) $$
by monotonicity in $b$ through one. Adding
$$ R[-.094e+.367\cdot5.95e(1-e)-.437] $$
gives a polynomial in $e-.72$ with every coefficient greater than $.007$ by the rational check. Since the scaled mass is at most $R$, this pays (5). In particular all distinct assignments would give $M_2\le T_A$, a contradiction.

Without assignment, $e\log e\ge-y$ gives from (5)
$$ Z_j\ge-.094-.068-.367\exp(-1+1/.367-.72\cdot5.95)>-.20 . $$
Only unassigned broad outputs need this last bound.

## Deletion using the full entropy and the row maximum

For a set $I$ of removed indices put $t=\sum_{i\in I}u_i$, $z_i=u_i/(1-t)$ off $I$ and $z_i=0$ on $I$, using any probability vector supported outside $I$ when $t=1$. The expansion in capped gives
$$ W(u)\ge(1-t)W(z)+\sum_{i\in I}\beta_i g(u_i)-1.35\lambda h(1-t). $$
All preceding payment rules apply to $W(z)$ with weights $1-t$. In particular $(1-t)h(z_i)\le h(u_i)$ and $(1-t)z_i=u_i$ for each surviving index. Removed indices cannot win, and their coordinate entropy cost for $z$ is zero. Thus their own costs in (3) and from the total weight adjustment are at most
$$ k(x)=\begin{cases}.115\min(.35,1-x)^2& x\le1,\\
 .225(x-1)^2/x &x>1.\end{cases} $$
As before $P_i+d\mathbb E\beta_i g(u_i)/\lambda=QD_i-\delta-Q\theta+x_i-1$.

Write $H(t)=h(1-t)/t$, interpreted continuously. This function is decreasing and concave by its series $1-\sum_{j\ge1}t^j/[j(j+1)]$. With $\mathbb E_i$ denoting conditioning on $X=i$, we have
$$ d\mathbb E h(1-t)=\sum_{i\in I}x_i\mathbb E_iH(t)\le\sum_{i\in I}x_i H(1-D_i). $$
The tangent at $1/2$ gives $1-1.35H(t)\ge-.458+1.042t$. Hence the remaining contribution per removed index is at least
$$ QD_i-1-\delta-J+x_i[-.458+1.042(1-D_i)]-k(x_i). \tag{6} $$

We claim (6) is bounded below by
$$ Q(1-m_i)-1-\delta-J+.054+1.2(m_i-.5). \tag{7} $$
For this purpose write $m'=m_i$, $x=x_i$, $w=x/m'\le R$, $u'=u_i/m'$ and $D'=1-\mathbb E_i u'$, so $D_i=1-m'+m'D'$. Then $\mathbb E_i[-\log u']=\delta-\log w=:z'$ and $\mathbb E_i[1/u']\le d/w$. Apply the [conditional entropy estimate](../../uniform-prior/prior.tex) to $u'$ and $D'$, now using $(d/w-1)/D'>155$ and $\log(155)/154<.034$. It yields
$$ z'\le D'(L+z'-\delta+.034-\log D'),\qquad
 D'\ge\frac{(z'-.02)_+}{L+z'-\delta-.966-\log .02} $$
by the tangent to $h$ at $.02$, with $D'=0$ handled by continuity. Set
$$ z_0=\max(0,2(2.225-w)/(2.225+w)),\qquad f(w)=\frac{(z_0-.02)_+}{8.2+z_0}. $$
Since $\exp(.8)>2.225$, we have $z'\ge z_0$. Thus
$$ (Q-1.042x)D'\ge (5.95-1.042x)f(w). $$
Indeed $Q-1.042x\ge(5.95-1.042x)\max(1,L/6.053)$, and the denominator above is at most $(8.2+z')\max(1,L/6.053)$ using $\delta\ge.8$.

The remaining inequality for (7) is
$$ m'(5.95-1.042x) f(w)+x(-.458+1.042m')-k(x)>.054+1.2(m'-.5). $$
For a box $m'\in[a,b]$, $w\in[l,h]$ substitute $f(h)$ and $x=m'w$. Subtracting $1.2(m'-.5)$, the left side is bounded below by
$$ 1.042 l(1-f(h))m'^2+(5.95f(h)-.458h-1.2)m'+.6-\max(k(al),k(bh)). $$
The rational test minimizes this quadratic on the indicated interval. It covers $[0,1]\times[0,2.719]$ with 413 boxes. This proves (7).

## Counting unassigned outputs

If exactly one output is unassigned, take $A=1.2$ and delete the pair sharing a location. Write $T=1-\sum_{i\in I}m_i\ge0$. Every other assigned output of positive remaining weight has an assigned input $i$ with $z_i\ge m_i$, $x_i\le Rm_i$, $D_i\ge1-m_i$ and $d q(1-t)\le R$, sufficient for the broad-output estimate. The two remaining locations, unassigned and shared, have combined scaled weight at most $8+RT$ if the unassigned mass is at most $8/d$. By (5) and (7) this gives
$$ (T_A-M_2)/\lambda\ge 5.95(1+T)-2(1+1+.015-.054)-1.2T-.20(8+RT)>0, $$
contrary to the strict support comparison.

If two or more outputs are unassigned, take $A=1$ and delete a triple sharing a location or two disjoint pairs, each sharing a location. Write $N=|I|\in\{3,4\}$. Then $\sum_{i\in I}(1-m_i)\ge2$. The remaining terms require no assignments. By (7),
$$ Q(1+B_d C-M_2)\ge 2(Q-1.2)-N(1+\delta+.012-.054-.6)
 \ge2Q-4(1+\delta+.012-.054). $$
The left side is at most $Q(1-.99/L)(1-\delta/L)$ by the slope bound in eight. This contradicts $Q\ge L$ and
$$ L+.99+\delta(1-.99/L)>4(1+\delta+.012-.054) $$
using $L>6.052$ and $\delta\le1$. This completes the claim.

## Reproduction

Run in this directory using the rational helpers of the earlier notes.

```sh
python3 -B one.py
```
