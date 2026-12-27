# A fixed fraction of full capacity

Conditional on the [shifted deletion argument](README.md), take $L=\log(d-2)$ and any fixed $0<\zeta<1/120$. The same one-common-output conclusion holds uniformly at $0<C\le\zeta L$, with
$$q_0\ge1-(120+o(1))C/L.$$
Indeed a good column satisfies $\log H_j\ge L/6+O(1)$ and the two bounds there give
$$a_j/c_j\le L/[.3(\log H_j-1)^2]\le(120+o(1))/L.$$
Thus $A=\sum_{\rm good}a_j\le(120+o(1))/L$ by the unit total cost. The remaining column must exist and is bounded below in mass. The same row Jensen bound gives $R=O(1/\log L)$ and $C(A-R)^2\le2A(CA)+2R(CR)=O(1/\log L)$, which does not require $CA\to0$. This proves the claimed extension.

There is also a counting improvement. For fixed $0<\epsilon<1$, the number of good columns with $H_j\le d^{1-\epsilon}$ is $O_\epsilon(d^{1-\epsilon})$, since each consumes at least $.3(\log H_j-1)/(LH_j)\gtrsim 1/H_j$ of the total normalized cost. Thus all but a vanishing fraction have maxima larger than $d^{1-\epsilon}$. This count does not bound the combined mass of the exceptions sharply enough to give exact independence.
