# Reducing the remaining square problem to row comparisons

This is a route toward a complete solution. The reduction is exact. Classifying the resulting prices remains open.

Fix a positive output law $q$ of length $d$ and capacity $C>0$. Use likelihood rows $R_j=W_j/q_j$ with
$$
 \sum_j q_j R_j=1,\quad \sum_j q_j R_j\log R_j=C,\quad R_j\ge0.
$$
Write $g(R)=\sum q_j R_j^2$. The prior must average these rows to the all-ones vector. Conversely such a law on the rows defines a capacity-achieving channel by the equal-divergence identity.

### A branch that is already understood for large dimensions

If the rows are linearly dependent, at fixed $q$ optimize the prior with the same average. A vertex has at most the row rank many inputs. Therefore a singular square optimizer can be replaced without loss by one with at most $d-1$ inputs. If an output is missing, the same argument applies on the smaller alphabet. Padding with repeated rows is allowed.

For $d\ge75$, the best value achievable with at most $d-1$ inputs and $d$ outputs is known exactly up to capacity $\log(d-1)$ by the [full curve theorem](../uniform-transition/full.tex). Above it these channels are infeasible. This gives an explicit branch and a rigorous benchmark for any full-rank competitor. Smaller dimensions still require a comparison with their own reduced branch.

### A common price for every full-rank candidate

Let $R_i$ be $d$ independent active rows in a globally optimal square channel. Define the unique vector $b$ by
$$
 \sum_j q_j b_j R_{ij}=g(R_i),\qquad i=1,\ldots,d.
$$
Then every feasible row satisfies $g(R)\le\sum q_j b_jR_j$. To see this, write $R=\sum c_i R_i$ so $\sum c_i=1$. If it violated the inequality, give it mass $\tau=\min_{c_i>0} p_i/c_i$ and subtract $\tau c_i$ from each old weight. The mean is unchanged and at least one old row disappears, so there are still at most $d$ active rows. The strict improvement contradicts maximality. This argument also shows that such prices, with equality on a feasible mixture, certify optimality at fixed $q$.

### Few entries can lie on the convex side

Any contact row maximizes $\sum q_j(R_j^2-b_jR_j)$ on the row constraints. If its positive entries are constant the row is determined by a subset of $q$-mass $\exp(-C)$. Otherwise the constraint gradients are independent on its positive support and there exist row constants $\lambda,\mu$ with
$$
 2R_j-\lambda(1+\log R_j)=b_j+\mu.
$$
On the constraint tangent space $\sum q_j(2-\lambda/R_j)v_j^2\le0$. If three coefficients are strictly positive, a nonzero vector supported on those three satisfies both tangent equations, a contradiction. Thus:

* If $\lambda\le0$ the support has at most two entries.
* For $\lambda>0$ the row has full support. Indeed introducing a zero cell at size $s>0$ requires adjustments $O(s|\log s|)$ in two distinct positive coordinates by the implicit function theorem. In the objective minus the constraint multipliers the gain $-\lambda q_j s\log s$ dominates the linear and quadratic errors. This is impossible at a maximum.
* For $\lambda>0$ at most two entries exceed $\lambda/2$. Every other entry lies on the decreasing side of the displayed scalar equation and is uniquely determined by the common price and two row constants. Tangencies at $\lambda/2$ count with the lower branch.

One further necessary restriction is available for two strict high entries. No low entry can have zero second-variation coefficient in that case, since a tangent vector supported on the two highs and one tangency would have positive quadratic form. For $D_j=2-\lambda/R_j$ nonzero, define $v_j=(1,1+\log R_j)^\top$. With exactly two highs the two-by-two matrix
$$
 B=\sum_j (q_j/D_j)v_j v_j^\top
$$
must be positive semidefinite. Indeed the diagonal quadratic form with entries $q_jD_j$ has exactly two positive directions. If $B$ has a negative direction, its image under the inverse diagonal form times the constraint transpose is negative and orthogonal to the tangent space in that form. Adjoining this direction gives a nonpositive subspace of dimension $d-1$, impossible. The same test applies to a two-entry support on its active coordinates.

This leaves finitely many choices of zero or high locations per row and continuous variables for $q,b,\lambda,\mu$. An approach to the full problem is to combine the two-by-two restriction with variation in $q$, then determine which rows can tie for the common price. A successful argument must accommodate the [separated global switch](all.md). Assuming the maximizing rows are all permutations of one another would miss legitimate competitors.
