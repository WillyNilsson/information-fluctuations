# Explicit near-saturation estimate from a shifted count

This note gives effective constants for the low-capacity line in large dimensions. It replaces the concentration and final multiplier argument of [the asymptotic shell proof](../../low4/README.md) by counting the errors left over in a shifted comparison. The inputs are the [wide comparison](../../uniform/shifted.tex), its [signed extension](../../uniform-low/signed-low.md), and the ordered comparison in [dual.md](../../uniform-high/dual.md) with the modifications in [fifteen.md](../../uniform-high/fifteen.md). The claims below are conditional on those analytic and computer-assisted estimates.

Write $k=d-2$, $n=k+1$, $L=\log k\ge15$, $B=(k-1/k)/L$, $h=20\exp((L-15)/6)$, $h_0=3$, and $\epsilon=.002$. Let $\phi(t)=t\log t-t+1$ and put
$$F(r)=\sum_{j=1}^n a_j\phi(r_j),\qquad G(r)=\sum_{j=1}^n a_j(r_j-1)^2.$$
Take arbitrary positive scales $a_j$ and any finite law of nonnegative rows $r$ with $Er=\mathbf1$.

**Claim.** If $1-\epsilon\le F(r)\le1$ on every row then
$$h_0+E(G-h_0 F)\le B.$$
Equality requires full saturation and the permutation law of [the profile theorem](../../uniform/classification.tex).

## Deletion, existence and first-order conditions

First we shall use the following deletion bound on at most $k$ columns for the *sublevel* $F\le1$:
$$h+E(G-h F)< B-.6/L.$$
Here is the justification for this particular shift. In the [relaxation argument](../../low4/audit.md) the shifted multiplier $s$ is at least $h$. Each high $H>1$ has positive price $2(H-1)-s\log H$, hence $H>37$ because $2(37-1)/\log37<20$. A row with a high binds by strict convexity in that cost. An all-low row cannot have $s>h$, by the same minimum-price argument in Section 3 of [the sublevel proof](../../uniform-small/relaxation.md). Indeed such a row would attain $Q=Q'=0$ with $Q(t)=t-h-V+\sum a_j W(\lambda_j,t)$, $V=E(G-h F)$. The proof there uses $H>12$ on the highs and $P/P'\le\lambda$ from $s\ge2$. Thus the [wide comparison](../../uniform/shifted.tex), range 2 with $\theta=.6$, applies with zero omitted error and proves the deletion bound.

For the shell, take a contender meeting or exceeding $B$ at shift $h_0$. Since $\delta_i=1-F_i\ge0$, it also meets or exceeds $B$ at shift $h$. By deletion, every column has shifted gain
$$v_j=a_j E[(r_j-1)^2-h\phi(r_j)]>.6/L.$$
If $H_j$ is its maximum, $a_j\phi(H_j)\le1$ and $v_j\le a_j(H_j-1)$. Thus for fixed $d$ the scales cannot tend to zero, nor to infinity where the ratio of squared deviation to $\phi$ tends uniformly to 2. Attainment follows by compactness, reducing the weights to at most $n+1$ rows by linear programming. The permutation law is a feasible witness. We may work on a maximizing vertex and decompose other maximizing weight vectors into such vertices afterwards.

At this vertex we use the compatible price and scale equations in [the multiplier argument](../../low4/audit.md), allowing also the possibility of an all-low row for now. Here are details for that extension. Write $A=\sum a_j$. If $A<1-\epsilon$, the lower-cost axis vertices and single-coordinate upward displacements span a neighborhood of the mean as in the cited proof. In the exceptional equality case for the axis test, scaling all the columns by $1/(1-\epsilon)$ would strictly raise the positive gain. For $A\ge1-\epsilon$ use the same upward displacements and a constant row below one at the lower cost. At $A=1-\epsilon$ this row is the origin.

First exclude mixed zero-one rows from the support. At fixed scales the convex hull of feasible rows with their objective values is compact. Its upper boundary above the mean admits a supporting affine function since the mean lies in the interior of its projection. Write its slopes as $a_j\lambda_j$. Every supported row attains equality. In every column some supported entry lies below one by the positive gain and the mean, so switching to its upper cost mate gives $\lambda_j>0$. If a supported row has both a one in column $i$ and a zero in column $j$, with all entries in $\{0,1\}$, decrease its one by $t>0$. If its original cost is one, also raise its zero to $w$ defined by $a_j(1-\phi(w))=a_i\phi(1-t)$ on the low branch. Then $w=O(t^2)$ as $1-\phi(w)\ge w$ there. At cost below one no compensation is needed for small $t$. Either way the objective minus the affine support increases by $a_i\lambda_i t+O(t^2)$, impossible. A mixed zero-one row used only as a test is a limit of feasible tests with a positive nonunit entry, by perturbing a one when the cost is below one and raising a zero otherwise.

Append spanning tests and any finite set of feasible rows excluding mixed zero-one rows as tests of zero weight. For zeros use the chart $z=1-\phi(r)$. At these rows other than the origin some positive entry differs from one, permitting a strictly inward cost derivative even after moving all zeros inward. If the origin occurs, its cost is $A$ and the scale direction can make its derivative strictly inward too. The scale may increase at the lower endpoint and decrease at the upper one. This works for test rows as well as supported rows. Adjust the test and original weights for the centered means and normalization exactly as in the cited argument. The resulting prices are bounded from the spanning tests, and all non-origin multipliers are bounded by their positive nonunit entries. A supported origin multiplier is bounded by the summed scale equation and its positive mass (merge identical rows). The finite intersection argument gives compatible support on the full shell by continuity.

Thus there are prices $\lambda_j>0$, row multipliers $s_i$ and a common supporting value $V=E(G-h_0F)$ with
$$G(r)-h_0F(r)-\sum a_j\lambda_j(r_j-1)\le V$$
on the shell and equality on supported rows. At positive entries $2(r_{ij}-1)-s_i\log r_{ij}=\lambda_j$. At a zero $s_i\le0$. Also
$$ E[(r_j-1)^2-s_i\phi(r_j)]=0,\qquad
\bar s=E s_i=h_0+V-E[(h_0-s_i)\delta_i].$$
If $\delta_i>0$ then $s_i\le h_0$. A price is positive by switching a supported low to its high cost mate, as its squared deviation increases. Unit entries are excluded by first-order stationarity. At most one entry per row is high by strict convexity in its cost.

An all-low row cannot have $s_0>h_0$ here unless every row is already saturated. In fact $F_0=1$, and the all-low row attains the low maximum at each coordinate after pricing the cost at $s_0$. Subtract $(s_0-h_0)F$ from the priced support equality on every row. Each high row has value at least the all-low value, so its high priced at $s_0$ must reach at least the corresponding low maximum, strictly positive by $\lambda>0$. By strict convexity on the high cost ray and value zero at cost zero, the cost derivative there is strictly positive, giving $s_i>s_0$. There is at most one all-low row by row count. This proves the assertion. If every row is saturated the [profile theorem](../../uniform/classification.tex) settles the claim, so assume some row is not.

## The retained count and the total scale

Use $b=B-h$, $c=b/k$, so $.999/L<c<1/L$. Retain the rows with $s_i>h$, all high rows. Put
$$e=\sum_{s_i\le h}p_i(h-s_i),\qquad v=\sum_{s_i>h}p_i(s_i-h)=\bar s-h+e\ge b+(1-\epsilon)e.$$
This is where the difference between shell and exact saturation matters. For retained rows put $x_i=s_i-h$, $\pi_i=p_i x_i/v$. At price $\lambda_j$ use the low maximizer $U(\lambda_j,s)$ of $(r-1)^2-s\phi(r)-\lambda_j(r-1)$ over $[0,1]$ and its value $W_s$. For any high in this column write $u=U(\lambda_j,s)$, $\Delta=(H-u)(H+u-s)$. The scale equation and balance give $P=E W_s=\sum_{\rm high\ in\ j}p_i\Delta_i$, exactly as in the profile proof.

We recall the count from [the signed extension](../../uniform-low/signed-low.md) with its square remainder kept. On retained rows put $T_i=c\Delta_i/P_i$, $Y_i=x_i^2/(c\Delta_i)$ at the respective price. Choose $\alpha_i=1$ for $Y_i\le.9$ and $.68$ otherwise. Then $\alpha_i^2Y_i\le.9$. Write $D_t=(W_h-W_t)/(t-h)$, $K_t=W_h-bD_t$, $f_{it}=x_i K_t/(c\Delta_i)$, at the first row's price. Use the nonnegative potentials $\mathcal G(t),\mathcal J(t)$ there and put
$$E_{it}=2\alpha_i-1-\alpha_i^2 f_{it}
 +[\mathcal G(t)(b/x_i-1)+\mathcal J(t)-\mathcal J(s_i)]/L.$$
For all retained partners $t$ we have $E_{it}\ge0$. This directed estimate requires only the scalar high equations and ranges just stated, with $H>37$ automatic on retained rows. As $P_i\le E_\pi K_t+e$ and the potential terms have nonpositive average over independent draws from $\pi$, expanding the square gives
$$
 nc\ge \sum_{\rm ret}p_iT_i
 \ge b+(.1-\epsilon)e
 + v E_{\pi\otimes\pi} E_{it}
 + \sum_{\rm ret}p_i(T_i-\alpha_i x_i)^2/T_i .
$$
Each column contributes at most $c$ to the first sum. In fact **every** column is represented by a retained high: otherwise the upper bound drops to $kc=b$, contrary to $e>0$ (some row has positive slack).

Suppose for now that an all-low row occurs. Then every column has exactly one high and all highs are retained. For all retained rows $p_iT_i=c$. We show $A<1-\epsilon$, contradicting the all-low cost. Call a high small if $H<\exp(.45L)$. On any such row $x<2H/\log H<.01b$, since $H>37$ and $b>.999e^L/L$. At this price, for $w=\min(1,b/(t-h))$ the bound in the signed extension gives
$$ K_t\le (1-w)\lambda+\lambda^2/[2(B-2)]. $$
Now $\mathcal J(s_i)=0$, $\mathcal G(t)\ge.14(1-w)$, and
$$\alpha_i^2 f_{it}\le .9(1-w)\lambda/x_i+
 \frac{x_i\lambda^2}{2c\Delta_i(B-2)}.$$
The first term is at most $.14(1-w)(b/x_i-1)/L$ because $\lambda<2e^{.45L}$ and $1.8 L^2e^{-.55L}<.14\cdot.99\cdot.999$ for $L\ge15$. The second is at most
$$\frac{2x_i}{.44c(B-2)}<.10,$$
using $\Delta_i\ge H(H-s_i)>.44H^2$, $x_i<2e^{.45L}/(.45L)$, $c>.999/L$ and $B-2>.999e^L/L$. Therefore $E_{it}>.25$ in every orientation with a small first row.

Each such row contributes to the last two terms of the count at least
$$ .25 p_ix_i + c(1-\alpha_i p_i x_i/c)^2 \ \ge\ c\min_{z\ge0}(.25z+(1-z)^2)>.23c.$$
Since $nc-b=c$, there are at most four small highs. Their scales sum to at most $4/\phi(37)<.042$. For the other columns the deletion estimate yields
$$ .6/L < v_j\le a_j p_j H_j^2,\qquad
 p_j H_j>.6(\log H_j-1)/L,$$
since lows have nonpositive gain, and here $p_j$ denotes the mass of the unique high row in the column. Hence
$$
 \sum_{\rm other}a_j
 \le\sum_{\rm other}\frac{p_j L}{.6(\log H_j-1)^2}
 \le\frac{L}{.6(.45L-1)^2}<.757.
$$
This is incompatible with an all-low row.

## Paying for nonsaturation when every row is high

There is now at most one row with $s\le h$, in a repeated column. Apply the ordered comparison of [dual.md](../../uniform-high/dual.md) with [fifteen.md](../../uniform-high/fifteen.md). The hypotheses on signs hold: a negative row must share its high with a retained row, all other highs exceed 37, and its own high is at least $\exp(1)$ by the equal-cost switch. If there is no negative row, the same low and high cost-mate tests as in those files hold since they preserve cost.

Here we use the letters of those two references, independently of the preceding count. With their $c=B/n$, column shift $j$, functions $f,\alpha$ and potential $\mathcal P$, write
$$R_s(t)=2f-s+\alpha(B-t)
 -\frac{f^2}{cX(A_H+j)}(W_t+j z_t),\quad X=H-u,\quad A_H=H+u-s,\quad z_t=1-U(\lambda,t).$$
The ordered comparison says $R_s(t)\ge\mathcal P(s)-\mathcal P(t)$ and uses no mean bound until averaging. For our application the same formulas give
$$0\le\alpha\le1,\quad
 R_s(t)-\mathcal P(s)+\mathcal P(t)\ \ge\ .005(3-s)_+ .$$
For clarity, these are the details of the slack in that comparison.

* The small nonnegative-row coefficient satisfies $\alpha=(7/6)(p-1)_+w/B<1$ by $\max(1,p)^2wL/B<.96$, $w=s+1$, $s<B/L^2$. The negative-row coefficient is $.5L/B$. On the regular rows the nonzero choices are $\delta_+/Y$ off center ($\delta<1$ when positive, $Y\ge1/.99$), or $\phi(U_B)/Y$ on center ($Y\ge .91L$). Thus the bound holds throughout.
* For $0\le s\le3$, $2f-s-\mathcal P(s)\ge w+.1$. The proof in fifteen.md spends only $w$ in covering the loss against a nonnegative partner. Below $B/7$ the term $\alpha(B-t)$ pays the excess of $pw$ over $w$, through $B$ the $Q/(B/7-2)$ bound suffices, and above $B$ the discriminant test spends $.85w$ beyond the $.15w$ loss. At a negative partner the comparison is no worse than at zero by the $.99$ clipping. Thus $.1$ is left over.
* For $s=-w<0$ the intercept is $.5+.01w$. The loss for $t\le B/5$ is at most $.37L$ including the negative self-pair, covered by $\alpha(B-t)\ge.4L$. Above $B/5$ it is at most $.001(1+w)$, and above $B$ the discriminant in the reference spends another $.49$. More precisely, for $t>B$ the discriminant also works with $.48$ in place of $.49$, since
$$ (.48+.5L)^2<4(.48)\,.8B/(2L+1) $$
at and above 15. This leaves $.019+.009w\ge.005(3+w)$.

Consequently, by the ordered count,
$$
 B\ge\bar s + E\alpha\,(\bar s-B)+.005 E(3-s)_+
 \ \ge\ B+(.005-2\epsilon) E(3-s)_+ .
$$
Here we used $\bar s\ge B-\epsilon E(3-s)_+$. Thus $s\ge3$ everywhere. In the case $s=3$ the second bullet still gives a strict $.1$ surplus. Hence $s>3$ on every row, forcing exact saturation. Applying the profile classification finishes the proof.
