# Locating the last switch to within a bounded error in the error-count parameter

This refinement of [the leading asymptotic argument](README.md) applies on its entire window $1\le A=d\eta\le KL/\log L$ with $L=\log d$ and any fixed $K$. Write $M_e=1+(d-2)C/\log(d-1)$ for the simple erasure construction using $d-1$ inputs.

**Claim.** Every channel that beats or ties symmetry and is inequivalent to it satisfies
$$M_2\le M_e+O(1/L).$$
In particular the square optimum is $\max(M_s,M_e)+O(1/L)$ uniformly in the window. At the final global transition,
$$
 A_*=\frac{L}{W_0(L/e)}+O(1/\log L),
$$
where $W_0$ is the positive real Lambert function and $A_*$ is the symmetric error parameter at that capacity. This identifies the transition to vanishing additive error in $A$, although no exact finite-dimensional location is claimed.

## Lower bound on the deficit using any chosen pair of rows

Retain the notation $D=d-M_2$, $D_i$, $a_i$, $x_i$, $\beta_i$ of the main proof. In particular $D\le D_*=O(L/\log L)$ and
$$
 \sum_i|a_i|\le2d(e^\delta-1)=O(L^2).
$$
Set $\rho=(1-1/d)/L$, $g_0(t)=b(t)-\rho h(t)$, $D_0=d\rho\delta$. Use the main proof's identity with the new entropy multiplier and zero shift. This gives
$$
 D-D_0=d\mathbb E\sum_i\beta_i g_0(u_i)
  +\sum_i a_i^2[D_i+\rho H(a_i)-\rho\delta].
$$
The row-reserve proof applies unchanged since $\rho L\to1$. Every bracket is nonnegative, and each equals $D_i+O(1/L)$.

Fix any two distinct rows $I=\{i,i'\}$. We claim
$$
 d\mathbb E\sum_{j\notin I}\beta_j g_0(u_j)\ge -O(1/L). \tag{7}
$$
This suffices to prove
$$
 D-D_0\ge D_i+D_{i'}-O(1/L). \tag{8}
$$
Indeed $d\mathbb E\beta_i g_0(u_i)=(1-a_i^2)[D_i-\rho(\delta-\log x_i)]$ for active rows, and $x_i(2-x_i)(\delta-\log x_i)$ is bounded uniformly with continuous extension at zero.

### Proof of (7)

Use $m_0=\max_j u_j$ and let $j_0$ be a maximizing coordinate.

* If $m_0\le 1/4$, then $g_0(t)\ge c(t-1/d)$ throughout $[0,1/4]$ with $c=\rho-1/d>0$. This is the tangent at $1/d$, since $g_0(1/d)=0$. Convexity holds up to $\rho/2$, and on $[\rho/2,1/4]$ the difference is concave with nonnegative endpoint values for large $d$. Thus
$$
 \sum_{j\notin I}\beta_j g_0(u_j)
 \ge -c\left(\sum_{i\in I}u_i+e^\delta-1+\frac1d\sum_j|a_j|\right).
$$
Here positive $a_j$ are at most $e^\delta-1$. The first term after averaging and multiplying by $d$ costs $O(c)$ by the posterior mean. The rest costs $o(1/L)$ since $d\Pr(m_0\le1/4)=O(D)$ by the collision deficit.

* If $m_0>1/4$ and $j_0\in I$, use $g_0(t)\ge -O(1/(dL))$. In fact $g_0(t)\ge0$ on $[1/d,1]$ since $(1-t)/\log(1/t)$ is increasing. For $t<1/d$ use $g_0(t)=t(1/d-t)+\rho t\log(dt)\ge-\rho/(ed)$. The probability of this case is at most $4\sum_{i\in I}p_i=O(1/d)$, so (7) holds on this event.

* Suppose $m_0>1/4$ and $j_0\notin I$. Put $\epsilon=1-m_0$. The high entry contributes at least $(2-e^\delta)(m_0-\rho)\epsilon$ using $h(1-\epsilon)\le\epsilon$. For $\epsilon\ge1/L$ this is at least $\epsilon/5$ for large $d$. The negative contribution on all other entries is at most $2\rho\epsilon\log(1/\epsilon)$ when $\epsilon\le1/e$, or $2\rho/e$ otherwise. This follows by Jensen on the mass with $dt<1$ as in the main proof. Thus the sum is nonnegative in this range.

  For $\epsilon<1/L$ the high entry contributes at least $c_0\epsilon$ with $c_0=1-4/L$. Distribute $c_0 t$ to each unselected off-high entry of size $t$, costing at most $c_0\epsilon$ overall. For $t<1/d$,
$$
 \beta_j g_0(t)+c_0 t
 \ge \beta_j\rho\,t\log(dt)+c_0 t
 \ge -\frac{\beta_j\rho}{ed}\exp(-c_0/(\beta_j\rho)).
$$
The terms with $t\ge1/d$ are nonnegative. For $\beta_j\le1+1/L$ the exponential is $O(1/d)$. At most $O(L^3)$ indices violate this by the bound on $\sum|a_i|$, and for these the exponential is $O(1/\sqrt d)$ since $\beta_j\le2$. Thus the total negative part after distributing the high contribution is at most $O(1/(dL))$ per posterior. This proves (7).

## Either two maxima collide, or two diffuse columns must be paid for

The main proof shows that a competitor inequivalent to symmetry with $D\le D_*$ must have a diffuse output (maximum posterior below $\tau=L^{-1/4}$).

If any two rows can place their posterior maxima in the same used output column, choose this pair in (8). Then $D_i+D_{i'}\ge (1-r_i)+(1-r_{i'})\ge1$ where $r_i$ denotes the maximal posterior for row $i$. This already gives the desired bound $D-D_0\ge1-O(1/L)$.

Otherwise the chosen maxima give a bijection between the $d$ input rows and $d$ output columns. All rows are active since a missing row would have every column as a maximizing choice. If two diffuse outputs occur, the corresponding pair has $D_i+D_{i'}\ge2-2\tau>1$. It remains to exclude precisely one diffuse column in this bijective case.

Suppose it has mass $q$. Its maximizing row $i$ has $p_i\le e^\delta r_i/d$ by the row entropy identity. Also $p_i\ge q r_i$, hence $dq\le e^\delta$. In the proof of (5) in the main note, the diffuse loss is then bounded by $-O(\kappa+L^{-1})= -o(1)$ in place of $-\kappa D-o(1)$, just using $\sum\beta_i u_i\le2$. The prior term for row $i$ alone after absorbing (2) is at least $1-o(1)$ since $r_i<\tau$. All remaining terms are nonnegative. This contradicts $D\le D_*$.

## Consequences

The bounds above give $D\ge D_0+1-O(1/L)$. Direct expansion shows
$$
 d-M_e=1+D_0+O(1/L),\quad
 M_e-M_s=\frac{A(\log A-1)}L-1+O(1/L)
$$
uniformly on the window. This proves the claimed envelope estimate and forces exact symmetry whenever $A(\log A-1)< L-B$ for a sufficiently large constant $B$ independent of $d$. The erasure example beats symmetry when $A(\log A-1)>L+B$. By the leading result $A_*\sim L/\log L$, so both comparisons apply around the final switch. The positive solution of $A(\log A-1)=L$ is $L/W_0(L/e)$ and the derivative is $\log A\sim\log L$ there, yielding the asserted $O(1/\log L)$ uncertainty.

The same argument sharpens the shape of the result in that bounded window. The best **singular** value, given for large $d$ by the known input-budget curve with $d-1$ inputs, agrees with $M_e$ up to $O(1/L)$ there. Thus the unresolved advantage of the full-rank asymmetric problem over the larger of symmetry and the singular benchmark is at most $O(1/L)$. This does not identify which asymmetric channel wins at a fixed finite $d$.
