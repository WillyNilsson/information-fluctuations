# Symmetry can be locally stable before it is globally optimal

Exploratory proof for the square order-two problem. The calculations below concern channels with at most $d$ inputs and at most $d$ outputs at fixed Shannon capacity $C$ in nats. The input law $p$ achieves that capacity, $q=pW$ and $M=\sum_i p_i\sum_j W_{ij}^2/q_j$. The complete central optimization is open. The local test is analytic, the example uses rational bounds, and the final coexistence claim uses the earlier high-capacity theorem. No Lean verification or literature search was performed for this note.

## A single stability threshold for every square size

Write $n=d-1\ge2$, $s>0$, $h=e^{2s}$, $\ell=1/(h+n)$ and $v=h\ell$. The symmetric channel has diagonal $v$, off-diagonal $\ell$ and uniform input and output, so its capacity and moment are

$$C=\log(d\ell)+v\log h,\qquad M_s=d(v^2+n\ell^2).$$

Capacity increases strictly from zero to $\log d$ since $dC/ds=4sv(1-v)>0$. Set

$$L=\coth s-1/s,\quad G=(\sinh s/s)^2-1,\quad
X=h(1-L)/(1+L),\qquad r=L^2/((1-L^2)G).$$

There is exactly one positive solution of

$$X=n+(n^2-1)r.$$

Below it the symmetric channel is a saddle, above it a strict local maximum at the prescribed capacity. At equality the constrained Hessian has nullity $d-1$. The test alone does not classify the degenerate point.

### Proof of the constrained second variation

Near this channel $W$ is invertible. Use independent coordinates $W,q$ subject to row sums, $\sum q_j=1$ and $D(W_i\Vert q)=C$ for every row. Then $p=qW^{-1}$ is positive in a neighborhood. These equations suffice to realize capacity, since a competing law $p'$ has mutual information $C-D(p'W\Vert q)$. Conversely all nearby optimizing priors have full support and the equal-divergence condition follows by differentiation of mutual information. The constraints define a smooth manifold. With $q$ held fixed, the derivative of each row divergence in a row-sum-preserving direction $x_i$ is $(\log h)x_{ii}$, providing independent pivots.

Put $a=(h-1)/\log h$, $b=h-a$, $f=a-1$, $U=d\ell$, $A=Ua$, $B=Ub$, $F=Uf$. In particular $b>f>0$ by the strict logarithmic mean inequalities. Let $u=\dot q$, $x=\dot W$, $Y_{ij}=x_{ij}-d W_{ij}u_j$. Then $\sum u_i=0$. Differentiating the row divergence gives $x_{ii}=A u_i$, hence

$$Y_{ii}=-B u_i,\qquad \sum_{j\ne i}Y_{ij}=-F u_i,\qquad
\dot p_j=-\frac{\sum_i Y_{ij}}{d(v-\ell)}.$$

The last formula follows from differentiating $q=pW$, since $W$ acts on zero-sum vectors by $v-\ell$. These are all the tangent conditions.

Subtract $2A(D(W_i\Vert q)-C)$ from each row moment to get a function $J_i$. On the constraints, $M=\sum_i p_iJ_i$. At symmetry each $J_i=M_s$, its row gradient is constant across the row, and its output gradient is constant except for a diagonal difference $d(v-\ell)(F-B)$. Therefore the first derivative of $M$ vanishes. The row Hessian of the perspective $w^2/q-2Aw\log(w/q)$ has quadratic form $2(1/q-A/w)(\dot w-(w/q)\dot q)^2$. Differentiating along any feasible curve, the acceleration terms cancel by the same first-variation identities, leaving

$$
\frac12 M''=
\left[\frac{B^3}{dv}+(F-B)B\right]\|u\|^2
-f\sum_{i\ne j}Y_{ij}^2+(B-F)\sum_{i\ne j}Y_{ij}u_j .
$$

At fixed $u$ the strict concave quadratic in the off-diagonal entries is maximized at

$$Y^*_{ij}=-F u_i/n+\frac{B-F}{2f}(u_j+u_i/n),\quad i\ne j.$$

Complete the square using $\sum_{i\ne j}(u_j+u_i/n)^2=(n^2-1)\|u\|^2/n$. With $a^2/h-1=G$ this gives

$$
\frac12 M''=
\frac{U^2}{n}\left[G(nb-hf)+\frac{(n^2-1)(b-f)^2}{4f}\right]\|u\|^2
-f\sum_{i\ne j}(Y_{ij}-Y^*_{ij})^2 .
$$

Indeed $b^3/h+(f-b)b=bG$ and $-f^3+(b-f)f=-hfG$. Since $b,f=e^s\sinh(s)(1\pm L)$, the bracket equals $Gb[n-X+(n^2-1)r]$. Taking $u=0$ gives negative directions for $d\ge3$, while every zero-sum $u$ can be realized with $Y=Y^*$. This proves the sign and nullity claims.

### Uniqueness of the threshold

We have $0<L<1$, $L'=1-L^2-2L/s=G/\sinh^2s>0$ and $G'=2L(1+G)$. Consequently $(\log X)'=2-2L'/(1-L^2)>0$. For $r$ it suffices to show $sL'<L\sqrt{1-L^2}$ by differentiating its logarithm and using $(1+G)/G=1/(s^2L')$. In fact $T=L(1-L^2)-sL'=3L-L^3-s(1-L^2)>0$. Near zero $T=s^3/135+O(s^5)$. At a positive zero differentiation and substitution of $s=(3L-L^3)/(1-L^2)$ give

$$T'=(1-L^2)(L^2+L^4)/(3-L^2)>0,$$

excluding a first zero. Thus $r$ strictly decreases. At zero $X\to1$, $r\to1/3$. At infinity $X\to\infty$ and $r\to0$, proving the assertion.

## A two-parameter competitor in every dimension

Let $D_2$ denote binary relative entropy. Choose the first output mass $z$ and the probability $y$ of that output in every row except the first. Determine $x,t$ by

$$D_2(x\Vert z)=C,\qquad D_2(y\Vert z)+(1-y)D_2(t\Vert 1/n)=C,$$

taking the increasing roots $x>z$ and $t>1/n$ whenever they exist, with $0<y<z$. Take the first row to be $x$ followed by $n$ equal entries. In each remaining row put $y$ first, $(1-y)t$ on the diagonal, and $(1-y)(1-t)/(n-1)$ elsewhere. The prior has first mass $P=(z-y)/(x-y)$ and equal remaining masses. The induced output has first mass $z$ and equal remaining masses. The two equations give the prescribed capacity. The moment is exactly

$$M=P\left(\frac{x^2}{z}+\frac{(1-x)^2}{1-z}\right)
+(1-P)\left[\frac{y^2}{z}+\frac{n(1-y)^2}{1-z}\left(t^2+\frac{(1-t)^2}{n-1}\right)\right].$$

This family includes the symmetric channel. It also realizes the optimal second variation along $u=(1,-1/n,\ldots,-1/n)$ by taking $dy/dz=U[1+f/n^2+(b-f)(1-1/n^2)/(2f)]$ at symmetry. It is a useful test family without an assertion of global completeness.

## Ternary counterexample and coexistence

Take $d=3$, $h=49/10$, $z=3/10$, $y=61/500$. The [rational certificate](certificate.py) verifies

* $0.295678196640<C<0.295678196641$,
* the bracket in the constrained second variation is strictly negative,
* $0.0000039760<M-M_s<0.0000039764$.

Thus even a strict local maximum can lose globally. The certificate brackets the two roots using monotonicity and rational partial sums for $\log x=2\operatorname{atanh}((x-1)/(x+1))$ with a geometric remainder bound. Run from this directory with `python3 -B certificate.py`.

**Corollary conditional on the [existing high-capacity theorem](../uniform-highcap/highcap.tex).** At some ternary capacity strictly above the example and below $\log3$, two inequivalent global maximizing channels coexist, one symmetric and one separated from every relabeling of it.

To prove this, let $S$ be the set of interior capacities where a competitor strictly beats the symmetric channel. We first show strict defeat persists over a short interval to the right. Discard unused symbols and inactive rows. At fixed output law, choose a vertex maximizing the moment over priors inducing that law. Since each row has divergence $C$ this still realizes capacity. The remaining positive rows are now linearly independent. Thus the maximizing prior for this restricted channel is unique, by $I(p',W)=C-D(p'W\Vert q)$. In particular the maximizing prior varies continuously at this channel under perturbations by compactness, and its moment does too since all used output masses are positive.

Some row has two distinct positive likelihood ratios. Otherwise each row would have its positive ratios all equal to $e^C$ by its divergence, so $M=e^C$, strictly below $M_s$ by strict Jensen applied to the symmetric joint law. Within the unequal row, shift some mass from the lesser ratio to the larger. At the original prior the derivative of mutual information is the positive prior mass times the difference of the logarithms. Capacity increases for small positive shifts. It is continuous, so every sufficiently close greater capacity occurs with the strict advantage still holding. This proves right persistence.

The high-capacity theorem excludes $S$ near $\log3$. Hence $C_*=\sup S$ lies strictly above the example and below $\log3$, and right persistence implies $C_*\notin S$. At $C_*$ symmetry is globally optimal. Along a sequence in $S$ converging to $C_*$, choose competing channels and optimal priors, padding to size three by duplicating rows and inserting unused outputs. A subsequence converges by compactness. The limit achieves capacity by continuity. The moment can in general be discontinuous at a vanishing output, so the following step matters. The example lies below $\log 2$, so a support loss cannot simply be excluded on capacity grounds.

For each column with $q_j\to0$, its contribution to the moment is bounded above by $\max_{i:p_i>0} W_{ij}$ since $\sum_i p_i W_{ij}=q_j$. Every active row obeys $W_{ij}\log(1/q_j)\le C+\log3$ by the row divergence and the row entropy bound. Thus its contribution tends to zero uniformly. All nonvanishing columns are continuous. Therefore the limit ties symmetry. Finally the strict negative Hessian at $C_*$ holds in a neighborhood along the symmetric branch, since $C_*$ is above the example. In the smooth coordinates used in the proof, with capacity as an additional parameter, continuity of the Hessian gives a common neighborhood of strict local optimality for all nearby capacities. No strictly better sequence can approach the symmetric solution or any of its relabelings. Thus the limiting optimizer is distinct.

The argument proves a separated global switch in the sense of coexistence. It does not locate the exact switching capacity, prove there is only one global switch, or show that the one-versus-two family captures every optimum.

## The local and global scales separate for all sufficiently large dimensions

Write $D=\log d$, and let $C_{\rm loc}$ denote the local stability threshold. Then

$$\log d-C_{\rm loc}\sim2/D.$$

In contrast, for any fixed $k>1$ and all sufficiently large $d$, symmetry is strictly beaten at **every** interior capacity up to

$$C_k=\log d-H_2(a/d)-(a/d)\log(d-1),\qquad a=kD/\log D,$$

where $H_2(x)=-x\log x-(1-x)\log(1-x)$ in nats. Thus

$$\log d-C_k\sim\frac{2kD^2}{d\log D}.$$

In particular the final global switch is much closer to full capacity than the local test would suggest. The coexistence argument above applies in every sufficiently large dimension, conditional on the same near-full-capacity theorem with the corresponding alphabet size. This gives a one-sided bound on the gap to full capacity at that switch, without identifying its exact order.

**Local scale.** At the unique crossing, $s\to\infty$ as $d\to\infty$, since $X\ge n$. Thus $X\sim h/(2s)$ and $r\sim 2s^3/h$. Inserting these in the threshold equation and writing $y=h/(ns^2)$ gives

$$(1+o(1))y^2/2=y/s+2+o(1).$$

The positive root gives $y\to2$, and taking logarithms yields $2s\sim D$. The symmetric error probability is $\eta=n/(n+h)\sim2/D^2$. Its entropy deficit $H_2(\eta)+\eta\log n$ is asymptotic to $2/D$.

**A competing channel.** Use only $d-1$ equiprobable inputs, report the input perfectly with probability $C/\log(d-1)$ and report a common erasure otherwise. This uses exactly $d$ outputs at $0<C<\log(d-1)$. The row divergences equal $C$ and the moment is $M_e=1+(d-2)C/\log(d-1)$. At $C=C_k$ the symmetric error is $\eta=a/d$. Taylor expansion gives

$$
d(\log d-C_k)=a(2D-\log a+1)+O((a^2+a)/d),
\quad d-M_s=2a-a^2/(d-1).
$$

In particular $C_k<\log(d-1)$ eventually. At the same capacity,

$$d-M_e=1+2a-\frac{a(\log a-1)}D+o(1),\qquad M_e-M_s=k-1+o(1)>0.$$

This gap persists throughout $[C_{\rm loc},C_k]$. Indeed $v-\ell=1-O(1/D^2)$ uniformly there, and $\log h\le\log[n(d-a)/a]\le 2D-\log a$. Hence

$$\frac{dM_s}{dC}=\frac{2d(v-\ell)}{\log h}\ge\frac{2d(1-O(1/D^2))}{2D-\log a}>\frac{d-2}{\log(d-1)}=\frac{dM_e}{dC}$$

for large $d$, since $\log a\to\infty$. Below $C_{\rm loc}$ the Hessian gives a strict improvement directly. This proves the claimed exclusion interval. For the supremum $C_*$ of the strict-defeat set, the high-capacity theorem therefore gives

$$\frac1{64d}\le\log d-C_*\le (2+o(1))\frac{(\log d)^2}{d\log\log d}.$$

The upper estimate follows by taking the limsup for each fixed $k>1$ and then letting $k\downarrow1$. A sharper lower estimate would require additional work near the top of the capacity curve.
