# An attainable crossing and a test for a later transition

Fix $d\ge425$, $n=d-1$, $k=d-2$, $D=\log d$, $B=(k-1/k)/\log k$. Write $C(A)$ for capacity of the symmetric channel at error $A/d$, and $S(C)$ for its second likelihood moment. Let $C_\times$ be the [unique positive crossing](uniform.md) of $S(C)$ and $1+BC$.

**Both candidates are attainable at the crossing.** In fact
$$C(1.1D)<C_\times<C(2)<(1-2/n)\log k.$$
The first inequality is in the crossing proof. At $A=2$,
$$D-C(2)\ge (2/d)\log(nd/2)>(2/d)(2D-.70).$$
In contrast $D-(1-2/n)\log k\le 2/k+2D/n$, which is smaller since $D>6$ and $d\ge425$. Also $BD\le k+2/\log k$, $B>(d-2.01)/D$ and $d-S(C(2))<4$, so
$$1+BC(2)-S(C(2))<3+2/\log k-(1-2.01/d)(4-1.4/D)<0.$$
This proves the bracket. By the [input-budget theorem](../uniform-transition/full.tex), erasing the output of the symmetric $n$-input tangency channel independently achieves the line throughout $0\le C\le C_\times$. Thus the candidate maximum is a genuine lower bound everywhere.

**The last global transition.** Let $C_*$ be the supremum of capacities where symmetry is strictly beaten in the square budget. Then
$$ C_\times\le C_*\le C(1). $$
The lower bound follows from attainment, the upper from the full upper arc theorem. The [compactness and right-persistence argument](../square-stability/README.md) gives a tie with a nonsymmetric global optimizer at $C_*$, since the strict Hessian test in uniform.md holds throughout this window. In particular $C_*<C(1)$ by uniqueness at the upper join.

If $C_*=C_\times$, both candidates are global optimizers there. If $C_*>C_\times$, any nonsymmetric tie there **must have full rank**. Indeed a rank-deficient channel permits varying the prior at fixed barycenter to a vertex with at most $n$ active rows, preserving the common divergence and not decreasing the moment. The line then bounds it strictly below symmetry. The same argument applies to any strict violation of the proposed envelope. If $C_*\ge C(2)$, a nonsymmetric tie must additionally have some $|dp_i-1|>.06/D$ by [the explicit prior estimate](prior.md).

These are necessary conditions. Even equality of the two transition capacities would not settle the entire lower branch.
