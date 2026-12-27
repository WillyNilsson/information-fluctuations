# Independent review of the high-capacity assignment argument

I found no contradiction or unrepaired proof gap in [four](../high/four.md), [multiple](../high/multiple.md) or [single](../high/single.md), assuming the earlier input theorem and the estimates in [owner](../high/owner.md). The written implications need a few details below. This review does not certify the underlying Lean development or prove the full square conjecture.

The pre-edit working copies I read before expository clarifications had POSIX cksum values 3962142984 for four.md, 3674260538 for four.py, 1382594690 for multiple.md, 406753358 for single.md, 408305374 for owner.md and 1365010226 for owner.py.

## Checks and boundaries of the claims

* In four.md the vertex reduction preserves the barycenter and active row divergences. The objective at fixed barycenter is affine in the weights. Every vertex attaining equality uses the same permutation rows, so mixing vertices adds only repeated rows. The absent-row convention gives the correct identity with $H(-1)=-1$ and $D_i=1$.
* For $D_i>0$ the conditional entropy estimate uses Jensen under the conditional law tilted by $(1-u_i)/D_i$. Its argument $(d/x_i-1)/D_i$ exceeds $1000$ in the relevant range $D_i\le.36$, $x_i\le1.168$. The bound for $D_i=0$ follows directly. Both finite prior checks use separate monotonicities in their two summands.
* The weighted deletion identity has a favorable $-tdm$ term since $m<0$. The exact removed-row contribution before bounding the logarithm is $D_i-\lambda(1-x_i+\delta)-\theta$, valid even for an absent input. The inequalities $-(1-t)\log(1-t)\le t-t^2/2$ and $dEt^2\ge\sum_{i\in I}x_i(1-D_i)$ then give the claimed signs. This calculation works for any nonempty proper subset $I$ and justifies its use for triples and two disjoint pairs.
* When normalizing the residual posterior $z$, use joint weights $q_j(1-t)$. Then $(1-t)V(z)\le V(u)$ by concavity. Every surviving assigned input satisfies $m_i\le z_i$, $D_i\ge1-m_i$ and $dq_j(1-t)z_i\le x_i$. The peaked and broad assigned-column estimates use precisely those inequalities and $dq_j(1-t)\le e^\delta$. They do not require $z_i$ to maximize its coordinate over the normalized posteriors. For $t=1$ the weighted term vanishes.
* In multiple.md the tangency identity is still at the original $\delta$, with $d\lambda=B_d$. The right-side cap $1-.9/L$ uses $M_s\ge1+B_{d-1}C$ and must be restricted to that window. In single.md the residual broad-column estimate uses the actual $r$, including $\delta-Q(2r-cr^2)=-\log v-cQr^2>0$. Neither argument addresses the lower-capacity branch on its own.

## Details to retain in a publication draft

1. The bound $e^\delta<1.117$ in four.md uses the unrounded estimate $\delta\le(4/425)(2\log425+1-\log4)<.110286$. The coarser $.111$ by itself is insufficient.
2. On $1\le A\le.955L$, $Q=\log[n(d-A)/A]/(2(1-A/n))$ decreases with $A$. Indeed $(1-A/n)\partial_{\log A}Q=-1/[2(1-r)]+AQ/n<0$ by $cQr<.072$. Thus $Q\le n\log n/(n-1)<1.003L$. This supplies the bounds $.657L$ and $\gamma=.121L/n$ for small-coordinate endpoints in four.md, and $.1014L/n$ in owner.md.
3. At the tangency the earlier [smaller-coordinate lemma](../../uniform-partner/body.tex) is stated with a parameter-dependent cap $a\le P$. Cite its **proof** with the uniform cap $.139$. That proof uses $p=.139$ and no finer bound on $a$. The four.md cap $.117$ is admissible even when the actual error differs from the comparison error.
4. Choose maximizers over positive-mass output columns. Unused columns can be counted as unassigned. This avoids dependence on versions of the posterior at null outputs.

## Optional stronger small-single conclusion

The same estimates in single.md suffice for an unassigned column of mass at most $2/d$. Keep the original $R=1.04+.5\log w$ and $Q\ge5.16w$. In the pair budget, for each maximum $m$ and corresponding $0\le x\le1.168m$, the loss
$$F(x,m)=x(1-m)+.186(1-x)^2$$
is convex in $x$. At zero its value is $.186$. The other endpoint $F(1.168m,m)$ is a concave quadratic in $m$, bounded by its tangent at $.5$,
$$.324188416-.180750336(m-.5).$$
This tangent stays above $.186$ for $0\le m\le1$. Summing over the pair with $\sum m_i=1-T$ gives the normalized deficit lower bound
$$Q-3.076376832-2R+T(Q-.180750336-1.168R).$$
Both coefficients are positive already at $w=1$ after substituting $Q\ge5.16w$ and increase thereafter. The constant term is at least $.003623168$.

## Reproduction

From the square9 directory run

~~~sh
python3 -B high/four.py
python3 -B high/owner.py
python3 -B counter/audit.py
~~~

Both original scripts passed. The owner small-error and large-error bounds were about $.119387$, $2.538383$, and $1.198600$. The independent [audit](audit.py) passed 173 strict rational interval comparisons and re-enclosed the prior lower bounds on 200 and 1,000 intervals as $.3614174230$ and $.3355436228$ or better. It uses a positive exponential series with geometric tail and inversion, independently of the original alternating Taylor sums. The logarithm uses a positive series after extracting powers of two. This tests numerical endpoints and finite interval claims. The monotonicity arguments, assignment conditions, and deletion identities still require mathematical review.
