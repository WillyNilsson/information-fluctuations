# An exact square envelope near the last transition

Research argument under review. Use the notation and estimates of the [scaling-window proof](README.md). Write $L=\log d$, $n=d-1$, $\delta=L-C$, $A=d\eta$, where $\eta$ is the symmetric-channel error at capacity $C$. Set $B_k=(k-1-1/(k-1))/\log(k-1)$.

**Claim.** For every fixed $K>0$, all sufficiently large $d$ and $1\le A\le K L/\log L$, the exact square maximum is
$$
 \max\{M_s,1+B_n C\}.
$$
The second expression need only be realized where it is at least the first. There the corresponding optimizer uses $n$ inputs and an erasure in addition to the symmetric tangency channel. Apart from label permutations, duplicate input rows, unused symbols and splitting identical posteriors, these are the only optimizers. The two formulas cross just once in a window with $K>1$. The upper symmetric branch for $A<1$ is already known. No explicit numerical dimension cutoff is claimed.

## Setup

It suffices to consider a sequence of putative exceptions tending to infinity. By the scaling-window proof we may take $A\ge .9 L/\log L$, since below this symmetry wins uniquely. The reduced-input line lies strictly below symmetry in that earlier range: at $A=1$ the line for $d$ inputs is tangent and higher, and throughout $1\le A\le .9 L/\log L$ the difference between the reduced-input line and symmetry is $(A\log A-A)/L-1+o(1)$ by expansion. In the retained range $C$ lies strictly below the join for $n$ inputs, so the reduced-input line is attainable. Assume a contender beats or ties both. If it has fewer than $d$ active rows the [input bound](../uniform/unrestricted.tex) already settles the question. Use $d$ active rows below.

Retain $x_i=dp_i$, $D_i=E_i(1-u_i)$, $D=d-M$, where $u_i$ is the posterior and $E_i$ conditions on input $i$. Use $Y_j=dq_j$ for scaled column masses. We have $D=O(L/\log L)$ and $x_i\le e^\delta=1+O(L^2/d)$. The preceding scaling-window proof settles the case with no diffuse column. Let $\tau=L^{-1/4}$, and call a column diffuse if its largest posterior entry is below $\tau$.

## A bound after removing a few rows

Put $\mu=B_d/d=(1+o(1))/L$. Put $c_d=\mu L+1/d-1>0$. The unweighted uniform-reference inequality $\sum b(v_i)\ge\mu\sum h(v_i)-c_d$ holds on the simplex by the Potts inequality, with $b(s)=s(1-s)$ and $h(s)=-s\log s$. The line deficit is $D_0=d-1-B_d C$. Write $G(u)=c_d+\sum[b(u_i)-\mu h(u_i)]$ and $f(x)=x\log x+1-x$. Directly,
$$
 D-D_0=d E G(u)+\sum_i[(1-x_i)D_i-\mu f(x_i)].
$$
The offset $dc_d=1+B_d L-d$ cancels exactly. The competing line permits $D-D_0\le (B_d-B_n)C=1-\mu+o(1/L)$.

For any selected set $I$ of bounded size put $s=\sum_{i\in I}u_i$. Normalize the complementary entries by $1-s$ and apply the uniform-reference inequality with zero padding. Restoring their scale gives
$$
 G(u)\ge \sum_{i\in I}[b(u_i)-\mu h(u_i)]-\mu h(1-s).
$$
This first estimate discards the nonnegative quadratic scaling gain. For rows outside $I$ the sum of row terms above is at least $c\mu\sum_{i\notin I}(1-x_i)^2-o(1/L)$ for an absolute $c>0$. Indeed rows above one cost at worst $O(\delta D+\mu d\delta^2)=o(1/L)$. Below one put $w=-\log x_i$. The conditional entropy bound $\delta+w\le D_i(1+L+w-\log D_i)$ gives $D_i\ge .65\min(w,2)/L$ for $w\ge d^{-1/4}$ by substitution, whereas $f(x_i)/(1-x_i)\le\min(w/2,1)$. For smaller $w$ the total cost and sum of squares are negligible since $\sum(1-x_i)_+\le d(e^\delta-1)$.

Thus for any bounded $I$,
$$
 D-D_0\ge \sum_{i\in I}[D_i-\mu(1-x_i)]-\mu d E h(1-s)
    +c\mu\sum_{i\notin I}(1-x_i)^2-o(1/L). \tag{1}
$$
We used $x_i(\delta-\log x_i)+f(x_i)=1-x_i+x_i\delta$. Since $h(1-s)\le s$, its scaled expectation is bounded.

## Localization of the collision

By (1), any fixed number of rows have $\sum_{i\in I}D_i\le1+o(1)$. Write $m_i$ for the largest posterior entry in row $i$. Give each row with $m_i>\tau=L^{-1/4}$ a column attaining its maximum. Each unassigned row has $D_i\ge1-\tau$. Each group of $k$ rows assigned to the same column costs at least $k-1$ since $D_i\ge1-m_i$. Two missing columns force a cost at least $2-o(1)$ on at most four rows. Thus exactly one column is diffuse and all other $d-1$ columns are used. Its scaled mass satisfies
$$
 cL/\log L\le Y_0=O(L/\log L).
$$
Indeed the scaling-window proof of (6) charges $1-o(1)$ outside the diffuse term, while the pointwise diffuse bound there is $W\ge-O(\log L/L)$ and $D\le D_*$. The upper bound follows from $d E\sum b(u_i)\le e^\delta D$.

Now assign **every** row to its largest entry outside column 0. Denote these maxima by $r_i$. For a row whose actual maximum occurs in column 0, $x_i\le e^\delta\tau$ by the log identity. Its conditional contribution $W_{i0}u_{i0}=x_i W_{i0}^2/Y_0$ is $o(1/L)$. Hence $D_i\ge1-r_i-o(1/L)$ always. The same counting argument forces exactly one pair $I$ sharing a column, called $j_*$, and all other columns besides 0 and $j_*$ have one assigned row each. We get
$$
 \sum_{i\in I}r_i=1-o(1),\quad D_i=1-r_i+o(1)\ (i\in I),\quad
 \max_{i\notin I}D_i=o(1).
$$
The last estimate follows by adjoining the worst other row to (1). Thus all other assigned columns have peaks $1-o(1)$ uniformly, so the pair's coordinates there are uniformly $o(1)$. At $j_*$ their sum tends to one.

In particular $dE h(1-s)=o(1)$ for this pair. Indeed $Y_{j_*}=O(1)$ by its large paired posterior mass, and on other columns the combined scaled pair mass tends to zero. For each member with $r_i$ bounded below, $E_i u_i=r_i-o(1)$ forces $W_{i j_*}\to1$. For any member with $r_i\to0$, $x_i\le e^\delta\max(r_i,\tau)\to0$. Apply this argument along converging subsequences.

For a pair member with $r_i$ bounded below, its actual maximum is $r_i$. Set $w_i=\log(r_i/x_i)$ and $T_i=E_i(1-u_i/r_i)$. The conditional Jensen bound at the rescaled maximum gives
$$
 \delta+w_i\le T_i(1+L+w_i-\log T_i).
$$
It follows by applying $-s\log s\le1-s$ to $s=u_i/r_i$ and Jensen on the remaining weight $1-s$, using $E_i(1/s)\le d r_i/x_i$. In particular
$$
 D_i\ge1-r_i+\mu(r_i-x_i)-o(\mu).
$$
To check the last implication take subsequences. When $T_i/\mu\to\infty$ the result is immediate. Otherwise $w_i\le T_i/\mu+o(1)$ and $1-\exp(-w_i)\le w_i$. In this case the inequality has strict slack of order $\mu$ unless $w_i\to0$. When $r_i\to0$ the lower bound follows directly from $D_i\ge1-r_i-o(\mu)$.

Substitution into (1) gives at least $1-\mu-o(\mu)$ since $\sum_{i\in I}r_i\le1$, with the additional quadratic penalty for all other rows. As the reduced-input line allows at most $1-\mu+o(\mu)$, we conclude $x_i=r_i+o(1)$ on the pair, and $x_i=1+o(1)$ uniformly elsewhere. Thus $Y_{j_*}=1+o(1)$. Every unpaired row places probability $1-o(1)$ on its own column, since the other columns have its posterior uniformly small. Their assigned column masses therefore also satisfy $Y_j=1+o(1)$.

Finally every row, even a tiny member of the pair, has entropy $o(1)$ since
$$
 H(W_i)+\sum_j W_{ij}\log Y_j=\delta .
$$
Each row must put $1-o(1)$ on one informative output, since $Y_0\to\infty$ and all other $Y_j=1+o(1)$. If a tiny pair member chooses a different output, reassign it to that peak, so the doubled group moves there. We now have $n$ groups with exactly one doubleton. Their scaled prior masses using factor $n$ are uniformly $1+o(1)$, the merged posteriors at the informative outputs are uniformly near the corresponding vertices, and the remaining posterior has maximum $o(1)$.

## The merged channel has an exact reserve

Use capital $P_i$ for the grouped prior on $n=d-1$ letters, with grouped rows given by conditional averaging. Write $a_i=nP_i-1=o(1)$, $\beta_i=1-a_i$, $S=\sum a_i^2$, $U$ for the grouped posterior, and $M'$ for the grouped moment. The grouped row divergences equal $C-k_i$, where $k_i=0$ except for the doubled group, for which $k_i$ is the within-group average KL divergence of its two original rows from their mixture. This is the entropy chain rule. In particular all $k_i\ge0$. The grouped prior need not achieve the grouped capacity.

Use the loss identity (1) of the scaling-window proof at dimension $n$ and its tangency values $l=1/[n(n-1)]$, $v=1-1/n$, $\lambda=B_n/n$, $\theta=nl+\lambda\log v$, $m=-vl$, $g(u)=b(u)-\lambda h(u)-\theta u$. Put $Z_j=n q_j$ and $\delta'=\log n-C$. The modified identity is
$$
 1+B_n C-M'=
 \sum_j Z_j\sum_i\beta_i[g(U_{ij})-m]
 +\sum_i a_i^2[D_i'+\lambda H(a_i)-\lambda\delta'-\theta]
 +\lambda\sum_i (1-a_i^2)k_i. \tag{2}
$$
Here $D_i'$ and $H(a)$ use the scaling-window notation. For verification, $nE h(U_i)=(1+a_i)(\delta'+k_i-\log(1+a_i))$, and at tangency $nm+\theta+\lambda\log n=1-1/n$. The second sum is at least $.4\lambda S$ since $H(0)=1/2$, $\delta'=o(1)$ and $\theta=o(\lambda)$.

For an informative column let the reference $w$ have $v$ at its assigned group and $l$ elsewhere. For the diffuse column take $w_i=1/n$. Define $J(u,w)=u\log(u/w)-u+w$. The first term in (2) is bounded below by
$$
 c\lambda\sum_j Z_j\sum_i J(U_{ij},w_{ij})-o(\lambda)S \tag{3}
$$
for a fixed $c>0$. Here and below $c$ may decrease. To prove this, use $g(w_i)=m$ and the exact expansion
$g(w_i+\Delta)-m=g'(w_i)\Delta+\lambda J(w_i+\Delta,w_i)-\Delta^2$.
All the slopes in a column coincide. Quadratic errors are negligible relative to the column entropy remainder times $\lambda$. Indeed on the small coordinates ($w_i=l$ or $1/n$), when $U_i\le n^{-1/2}$ use $\Delta_i^2\le2\max(U_i,w_i)J_i$. For $U_i>n^{-1/2}$, $J_i\ge(.5\log n-1)U_i$ and $U_i=o(1)$. For the large coordinate use the log-sum inequality on all other coordinates to get $\sum_{\rm other}J_i\ge J(1-U_{\rm big},1/n)$ and the same two ranges. Thus at least $.8\lambda\sum J_i$ remains for large $n$.

In an informative column with winner $j$, the linear term is $g'(v)\sum_{i\ne j}(a_j-a_i)\Delta_i$. The slope is bounded. Using $.4\lambda J_i$ and minimizing each tilted term gives a loss at most $O(l/\lambda)n^{o(1)}(n a_j^2+S)$ since $\max|a_i|=o(1)$. Here the elementary tilt bound is $J(u,w)+z(u-w)\ge-w z^2\exp(|z|)/2$. Summing with weights $Z_j=1+o(1)$ costs $o(\lambda)S$. In the diffuse column the slope is $g'(1/n)=O(\lambda)$ and the tilt coefficients are $-a_i g'(1/n)$. This costs $O(\lambda/n)S$ before multiplication by $Z_0=O(L/\log L)$. This proves (3).

Consequently the left side in (2) dominates a fixed positive multiple of
$$
 \lambda\left[S+\sum_i k_i+\sum_j Z_j\sum_i J(U_{ij},w_{ij})\right]. \tag{4}
$$
In particular, if the doubled group's merged row has total probability $r$ away from its own informative column and $r\ge n^{-1/4}$, then the left side is at least $c r$. In fact the log-sum inequality for that group's off-diagonal cells gives
$$
 \sum_{j\ne i}Z_j J(U_{ij},w_{ij})
 \ge J((1+a_i)r,\ \sum_{j\ne i} Z_j w_{ij}),
$$
where the second argument is $O(L/n)$, so the right side is at least $.6r\log n$ for large $n$.

## Splitting cannot repay its cost

Let the doubled group have label $i$, and denote its merged row by $V$. Write $W$ for a randomly chosen original row in this group according to the conditional prior. Set $e_W=1-W_i$, so $E e_W=r$ and $\max e_W=o(1)$. The exact gain from splitting is
$$
 M-M'=(1+a_i)E\sum_j (W_j-V_j)^2/Z_j .
$$
Since all $Z_j$ are bounded below by a positive constant, this is $O(E(e_W+r)^2)=o(r)$. Thus $r\ge n^{-1/4}$ is excluded by (4).

Suppose $0<r<n^{-1/4}$. If $e_W\ge n^{-1/8}$ then the log-sum inequality gives
$$
 D(W\Vert V)\ge J(e_W,r)\ge e_W(\tfrac18\log n-1).
$$
Hence the squared Euclidean distance is $o(\lambda)D(W\Vert V)$ in this case. If $e_W<n^{-1/8}$, for all off-diagonal entries use
$(W_j-V_j)^2\le2n^{-1/8}J(W_j,V_j)$. For the diagonal entry use the same inequality for $e_W,r$, then log-sum. Thus the squared distance is again $o(\lambda)D(W\Vert V)$, uniformly including tiny prior shares. Averaging proves $M-M'=o(\lambda)k_i$. The case $r=0$ gives two identical rows immediately.

By (4) no nontrivial split can beat or tie the line. An equality case has identical split rows and a grouped channel achieving the reduced-input line. Its classification follows from the input bound. This completes the exact comparison.

## The switch

At $A=1$ the reduced line is strictly below symmetry, whereas at $A=K L/\log L$ for fixed $K>1$ it wins by $K-1+o(1)$. On this range the symmetric derivative with respect to capacity is $d\lambda$, strictly increasing as $A$ increases, starting at $B_d>B_{d-1}$. Indeed for the symmetric parameters $\lambda=2(1-dl)/\log(v/l)$ the derivative in $l$ has the sign of $(1-dl)/(vl)-d\log(v/l)>0$ here. Hence exactly one crossing occurs and it is the last one before full capacity, by the earlier upper-arc theorem. It is determined by the scalar equation $M_s=1+B_{d-1}C$.

This argument leaves the square problem further below capacity open. It gives no universal starting dimension. Its proof uses the scaling estimates of the companion manuscript, including the pointwise diffuse bound and the absence of competing channels without a diffuse output.
