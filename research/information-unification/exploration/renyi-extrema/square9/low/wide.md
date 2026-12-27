# A wider shell for the unrestricted square problem, $L\ge15$

This strengthens [shell.md](shell.md) to $\epsilon=.065$, with the same $h_0=3$. The count before the all-high case still applies. Its spare coefficient $.1-\epsilon$ is positive and the excluded all-low cost is at most $.042+.757<1-\epsilon$. What follows strengthens the final ordered comparison of that file. We use [fifteen.md](../../uniform-high/fifteen.md) on the entire range $L\ge15$, retaining its notation and its $P$ on the nonnegative axis.

## Clipping at a negative partner

Set $\rho=.83$ and $P(-w)=.9+\rho w$ for $w>0$. When a negative first row is present, clip each small nonnegative first row's $d_s$ to at most $\rho$ by increasing the initial shift as in fifteen.md. The small-row bounds for $Q,p$ there continue to hold under this increase, since they bound each possible shift in the specified ray. A negative partner adds $(\alpha+\rho-d_s)w\ge0$ to the tested residual relative to a zero partner, as soon as $d_s\le\rho$ on all nonnegative rows. At the zero test all highs are at least $e$ in this situation, as required.

For every first row at $s\ge B/L^2$, retain the initial shift, and use the following modified rule. If $Y<1/\rho$, use $f=s\sqrt{\rho Y}$ and $\alpha=0$, so $d_s\le\rho$. Otherwise take $f=s$ and the original large-row argument, which gives $d_s\le1/Y\le\rho$ and $\alpha\le1$. In fact the nonzero choices are $\delta_+/Y$ with $\delta<1$ by the scalar test at $h=0$ in [dual.md](../../uniform-high/dual.md), or $\varphi(U_B)/Y$ at the center.

To justify the modified rule for $Y<1/\rho$, put $b=H/s$. We have
$$ Y\ge cb(b-1),\quad b>.27L,\quad
 b<.32L,\qquad s<B. $$
The first two inequalities follow from fifteen.md. For the third, at $b=.32L$ one already has $cb(b-1)>1/\rho$ by $c=(1-e^{-L})/L$. For the last, $s\ge B$ would imply $2b>\log s>.81L$. If $\lambda\le13$, the intercept $2f-s-P(s)$ is at least $(2\sqrt{.83\cdot.823}-1)s-.9$, exceeding the loss $\rho\cdot214$ since $s>960$.

For $\lambda>13$ the shift is zero. It suffices to show
$$ 2\sqrt{\rho cb(b-1)}-1-\rho(2b-\log(sb))>.9/s $$
because $\lambda+1=s(2b-\log(sb))-1$. At fixed $s$ the derivative of the left side in $b$ is
$$ (2b-1)\left(\frac{\sqrt{\rho c}}{\sqrt{b(b-1)}}-\frac{\rho}b\right)<0 $$
by $c<1/15,\ b>4$. Test at $b=.32L$ where the first two terms give more than one, and
$$2b-\log(sb)\le-.36L+2\log L-\log(.32)+.001<1.16$$
by $s\ge B/L^2$ and monotonicity on $L\ge15$. This proves the claimed slack.

## Small first rows

Write $w=s+1$ at $0\le s<B/L^2$. With $f=w$, the available intercept after subtracting $P(s)$ is at least $w+.1$. Instead of spending $w$, spend only $\theta w$ where
$$
 \theta=.70\quad(0\le s<2),\qquad \theta=.95\quad(2\le s\le2.3),\qquad
 \theta=1\quad(2.3<s).
$$
Take $\alpha=(7/6)(p-\theta)_+w/B\le1$ by the same upper bound on $p$ as in fifteen.md. The test through $t=B/7$ follows from the uniform loss bound $pw$. For $B/7\le t\le B$ the loss bound $Q/(B/7-2)$ is below $.01w$ if $s\le2.3$, using $Q\le2.07 Lw^2$. Above $B$, the discriminant test now requires
$$ (7/6)^2 p^2 w L/B < 4(\theta-.15)(.8)L/(2L+1).$$
For $\theta=1$ the original test suffices. For $s<2$ the high satisfies $H\ge e$ by the switch, so $p\le.624Lw$ from the $H\ge e$ estimates in fifteen.md. Hence $p^2wL/B<.164$. For $2\le s\le2.3$, all cases give $p\le1.011Lw$ and $p^2wL/B<.58$. Both modified tests follow. Thus the remaining intercept is at least $.1+(1-\theta)w\ge.131(3-s)_+$, strictly positive through $s=3$.

At a negative first row $s=-w$ the intercept is $.5+.17w$. Through $B/5$ the loss is paid in full by $\alpha(B-t)$ as in shell.md. The other loss bound is at most $.001(1+w)$ thereafter. Above $B$ we may spend $.07$ instead of $.49$ in the discriminant test there, since
$$ (.07+.5L)^2<4(.07)(.8)B/(2L+1) $$
at 15 and the right side increases faster. This leaves at least $.429+.169w>.131(3+w)$.

Averaging as in shell.md now gives $B\ge\bar s+E\alpha(\bar s-B)+.131E(3-s)_+$, and $.131>2\epsilon$ proves the wider shell theorem.

## Capacity interval

In [transfer.md](transfer.md) use $a=120/L$ and $z_1$ from the growing alternative. The following explicit cutoff works without any condition on the marginals:
$$
 C\le C_3=\frac{.065}{z_1^2+.065a}.
$$
Indeed $z_1^2\ge2a$ gives $q_0\ge1-.065/2$, and the Jensen estimate gives $\delta\le C z_1^2/q_0\le.065$. One has $r_0\le1/q_0<2.5$, hence $(r_0-1)^2\le3\phi(r_0)$ strictly off one by the Taylor bound. This proves the unrestricted line and equality classification on the enlarged interval. It includes the earlier $C_0,C_1$ of transfer.md.

For all $L\ge15$ the additional interval $1/.065\le C\le L/200$ works too. Indeed $q_0\ge.4$, hence $r_0\le2.5$ and $\phi(r_0)\le1$, so $\delta\le1/C\le.065$.

Finally if $L\ge 25\,000\,000\,000$, the entire interval $0<C\le L/200$ works. In this case $a\le4.8\cdot 10^{-9}$, so
$$ a\phi(1+.065/a)\ge .065(\log(.065/a)-1)>1. $$
Consequently $|Z_0|\le.065$ by Jensen. For $0\le r_0\le2.5$ we have $\phi(r_0)\le|r_0-1|$, e.g. by convexity separately on either side of one. Thus $\delta\le |Z_0|\le.065$. This last log-dimension threshold is very large. It gives an effective constant in place of a sufficiently-large-dimension assertion.
