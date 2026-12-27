# The completely uniform neighborhood and the crossing of the two proposed values

Working proof. Fix $d\ge425$. Write $D=\log d$, $n=d-1$, $k=d-2$, $B=(k-1/k)/\log k$, and let $M_s(C)$ be the symmetric-channel second moment at capacity $C$ in nats. Write $\eta$ for its error probability, $A=d\eta$. Then

* The line $1+BC$ and $M_s$ have exactly one positive crossing. At that crossing $A<1.1D$. Everywhere the symmetric value meets or exceeds the line at interior positive capacity, symmetry is a strict local maximum in the square problem.
* There exists $\epsilon_d>0$ such that **simultaneously for all capacities**, any finite channel with capacity-achieving input law and $d$ output probabilities satisfying $\|q-\mathbf1/d\|_2<\epsilon_d$ has
$$M_2\le\max\{1+BC,M_s(C)\}.$$
At positive capacity equality in this neighborhood requires the symmetric channel up to relabeling, inactive inputs and duplicate rows. At zero capacity all active rows coincide. The radius is existential.

## Comparing the values

Set $A_0=1.1D$ and let $C_0$ correspond to $A_0$. At this point
$$D-C_0=H_2(A_0/d)+(A_0/d)\log n\le(A_0/d)(2D-\log A_0+1),\qquad d-M_s=2A_0-A_0^2/n.$$
We have $B<d/D$ by $\log(d/k)\le2/k$ and $D>6$. Also
$$BD=k-1/k+B\log(d/k)>k-1/k+1.98/D$$
by $\log(d/k)\ge2/d$. Therefore
$$1+BC_0-M_s(C_0)>-1-1/k+1.98/D+1.1(\log(1.1D)-1)-1.21D^2/n>0.$$
For the last sign use $1/k<.003$, $1.21D^2/n<.11$ (decreasing from $425$), and monotonicity of $1.98/D+1.1\log(1.1D)$ for $D\ge6$. At full capacity $1+BD<d$ by $B\log(d/k)\le2/\log k$.

Parameterize by $h=n(1-\eta)/\eta$, increasing from one to infinity. The symmetric derivative is $2d(h-1)/((h+n)\log h)$, with initial limit 2 and final limit zero. Its derivative in $h$ has sign
$$d\log h-(h-1)(1+n/h),$$
whose derivative is $-(h-1)(h-n)/h^2$. Thus the symmetric derivative first increases then decreases. The gap line minus symmetry starts at zero with positive slope, is positive at $C_0$ and negative at full capacity. It has exactly one positive zero, above $C_0$, since its derivative has at most two zeros and is positive at both ends.

## Explicit strict stability

Use the [constrained Hessian criterion](../square-stability/README.md), with $s=(\log h)/2$, $L=\coth s-1/s$, $G=(\sinh s/s)^2-1$. Strict stability holds if
$$X=h(1-L)/(1+L)>n+(n^2-1)r,\qquad r=L^2/((1-L^2)G).$$
For $0<A\le A_0$ we have $h\ge h_0=n(d-A_0)/A_0\ge H=.98d^2/(1.1D)$ and $s_0=(\log h_0)/2\le D-.9$. Here $H>24000$, $s>5$, and $s/h,s^2/h$ decrease as $h$ grows. Hence $1-L=1/s-2/(h-1)>.999/s$ and
$$G=\frac{h}{4s^2}\left((1-1/h)^2-4s^2/h\right)>.99 h/(4s^2),$$
using $s^2/h\le (\log 24000)^2/(4\cdot24000)$. Since $0<L<1$ and $L^2/(1+L)\le1/2$, we get $X>.999 h/(2s)$ and $r<2.03s^3/h$. It suffices that
$$2s d/h+4.06d^2s^4/h^2<.999.$$
The left side is at most $2(D-.9)d/H+4.06d^2(D-.9)^4/H^2$. Both terms decrease for $D\ge6$ by logarithmic differentiation. Substitution of $D=6$, $d=e^6$ gives a sum below $.94$.

## From row rigidity to uniformity in capacity

First take at most $d$ inputs. At uniform output distribution and fixed interior positive capacity, every active row has Shannon entropy $D-C$. By the [entropy reduction](../square5/fixed.md) the row moment is at most $M_s(C)$, with equality only on permutations of the symmetric row. The uniform barycenter forces uniform total mass on each of its $d$ high positions. Thus in the square budget equality forces exactly the symmetric design.

Suppose there were failures of the bound or equality classification approaching uniform output. Extract convergent subsequences of capacities, rows and priors after padding and discarding inactive inputs. If capacity tends to zero, Pinsker forces every active row uniformly close to the output law. All likelihoods then tend uniformly to one and $(M_2-1)/C\to2<B$ by Taylor expansion. If capacity tends to $D$, apply the earlier [high-capacity theorem](../uniform-highcap/highcap.tex) for fixed $d$ sufficiently close to $D$ (its condition $d^2 l\log(1/l)\le1/16$ eventually holds as $l\to0$). At full capacity the output is uniform and active rows deterministic.

At an interior limiting capacity the moment is continuous since all limiting output masses are positive. The limiting channel must therefore attain the symmetric value, which must be at least the line. It is the symmetric channel by the preceding rigidity. In local coordinates for the equal-divergence constraints around this channel, capacity can be taken as an extra parameter by the independent row pivots in the Hessian argument. The symmetric design varies smoothly and is stationary for each such parameter. Negative definiteness just proved persists in a common neighborhood by continuity, giving strict defeat of every nearby nonsymmetric competitor by integration of the second derivative in local coordinates centered on the moving symmetric design. This contradicts the failures.

Finally, for any finite number of active rows, vary the prior with barycenter $q$ held fixed. All these priors retain capacity by equal row divergence. Each vertex of this polytope has at most $d$ positive weights by linear independence. The moment is affine in these weights. The bound follows by vertex decomposition, and equality forces every contributing vertex to use symmetric rows at the same capacity and output law. This proves the claimed classification.

This argument leaves separated nonuniform output marginals open. The unique crossing of the proposed values alone does not establish a unique global change of optimum.
