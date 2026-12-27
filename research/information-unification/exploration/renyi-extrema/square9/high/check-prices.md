# Independent audit of the line argument

Scope is [prices](../root/prices.md), [window](../root/window.md) and their [rational certificate](../root/certificate.py). I found no substantive error. This audit relies on the earlier input theorem and upper-window reductions for the other cases. It does not certify their proofs.

## Identities and constants

The normalization gives exactly the two row equations by subtracting the informative baseline $ub$ from the common divergence. Mean row excess equals $D(M_2-1-BC)/(C-ub)$ since all centered prices have zero mean. The high expansion follows by substitution from
$$ (r-k)(\phi(r)-b)-(r-l)k\phi(r/k)=L g(r). $$
After rescaling, coefficients of $h\phi(x)$ and $f(y)$ exceed $.99999$ since $x>.58$, $k\ge423$. A high entry leaves $k$ terms bounded below by $-1.2$ each, giving $y\ge-1.2$. Two highs contradict $1.2k<.4D$. Jensen is valid on the whole real axis, including negative arguments. The derivatives of $f,f_1$ have upper bounds $.88,.62$, respectively, so their possibly negative left derivative poses no problem.

I checked the following slack estimates independently.

* For the no-high case $ar/k<.7881$, $P/k>.8211$. The two lower bounds for $Z/k$ using $L>6.04$ are $.594$ and $.5679$. The final upper bound in units $k^2$ is below $-.006$ even taking the larger common cost $2.88n$ at the minimal $Z$.
* For $Y<0$, at $k=423$ the two margins $k/2-.015-1.32(L+1)^2-.34k$ and $4(.079)(.34)(.6)k-(L-.9999)^2$ both exceed $1.7$. For $Y>0$ the two small-$t$ square completion constants are below $.395$ and $.199$. At $L=14$ the large-$t$ lower bound on $M$ exceeds $L/6$ by more than $.309$.
* In the high estimate with $.58<x\le1$, the bounds $1.30$ and $.23$ follow at the left endpoint. For $y>0$ the retained coefficients of $y^2$ and $z^2$ exceed $1.09$ and $.263$. For $y\le0$ the elementary sum-of-squares estimate gives the weaker $1.07$ and $.13$, sufficient since $zy\ge0$. This distinction is worth spelling out. For $x>1$ and $y\ge0$ up to $.4$, the retained coefficient of $z^2/x$ exceeds $.152$. At $x=6$ the coefficient of $5+t$ in the derivative lower bound exceeds $.2249$.
* For the narrower window, $W<1.032$ and the two bounds for $a_i$ on either side of $d=500$ are $1.196$ and $1.181$. At the minimal common mass the denominator correction is below $.0252$ and $m>1.583$. The minimum in the new high estimate is above $.0325$. The common ratio bound is below $.345$. In the residual case, at $h=0,.79$ the lower bound for the $H$ contribution exceeds $.693-.69h$ by more than $.0025$ and $.007$, respectively. The loss of the low terms is below $.00349$. The final concave difference $.693-.69h-.0035-(1.035-h)^2/1.58$ exceeds $.011$ at both endpoints.

## Replays

From this directory run

```sh
(cd ../root && python3 -B certificate.py)
python3 -B price-stress.py
```

The exact check reported 251 low boxes with certified margins above $1424091\cdot10^{-10}$ and 500 high intervals above $167160186\cdot10^{-10}$. I checked the outward rounding and tails. In the exponential series each omitted term is at most $14/72$ times its predecessor. In the logarithm series dropping the odd denominators in the geometric tail is conservative. Low boxes use the upper exponential at the lower endpoint to bound $M_0$ below because $E/(E-1)$ decreases. The omitted boxes have lower $t$ above upper $L$. In the high check both $\phi(x)/(x-1)^2$ and $\log(x)/(x-1)$ decrease by their integral representations. The first interval's cap at one is valid since both quadratic minima occur below $.46$.

The independent floating-point stress test evaluates the original row expression directly with capacities recomputed from proposed rows, not requiring a full channel extension. It sampled 29,275 admissible cases at seven dimensions from 425 to $10^8$, including both sides of 500, nearly singular output masses, contacts, no-high rows and large common coordinates. Every noncontact normalized excess was negative. The largest positive contact discrepancy was $4.21\cdot10^{-16}$. This is a diagnostic only.

## Application

The bracket of [owner](owner.md) gives $A_\times<.955\log d$. In the remaining upper window the standard entropy bound yields $\log d-C<.154351$ at 425 and below $.138265$ from 500 onward by monotonicity. An active row of divergence $C$ attains likelihood at least $\exp C$ on any maximizing output, so such outputs have mass at most $\exp(-C)$. The large unassigned output is therefore exactly in the range of the window lemma once the distinct, multiple-collision and small unassigned cases have been treated. The line is strictly below symmetry above the crossing. At the crossing equality in these price bounds forces $a_i=1$ throughout, hence $q_i=C/(D+nb)=C/((k-1)L)$, and each informative location has equal total row weight. This argument alone gives no classification below the crossing.

## Quarter-nat extension

I also audited [wider.md](../root/wider.md) and [wider.py](../root/wider.py), including the newly activated common-output case. No substantive error found. Run

```sh
(cd ../root && python3 -B wider.py)
```

The exact certificate reported 1,481 low boxes with margin above $228526\cdot10^{-10}$ and 700 high intervals with margin above $27517852\cdot10^{-10}$. Its series bounds and monotonicities extend to $L\le16$ and $x\le8$ as written. In the high estimate I checked the new lower coefficient for $t^2$ via $.99998\cdot1.1-.11\cdot.04>1.095$. At $x=8$ the derivative coefficient exceeds $.2522$, and the expense derivative is below $.1156$. The split at $1.14$ has slack above $.0014$. At $x<1$ the minimum in the large-$y$ case is above $.02779$. The smaller-$y$ split has retained coefficients above $.2315,1.0915$ when $y>0$ and $.0959,1.0705$ when $y\le0$. In the low estimate the $Y<0$ curvature margin exceeds $1.82$ at $k=423$, and the two small-$t$ completion multipliers are below $.347$ and $.327$.

The scaled mass and total bounds are below $1.352$ and $1.053$. The no-high, $V\le1$ case has $Z/k>.5238$ and final margin above $.0026$ in units $k^2$. The remaining $V>1$ comparison at $H$ has surplus above $.0025$ over $.63-.615h$ at both ends $h=0,.8$ and the low contribution costs below $.003983$. The endpoint differences after the common payment exceed $.069$ for $m\ge2$ or $.033$ for $v\le.87$. Finally $p_0>.87/1.055>.824$ and the weighted log-likelihood bound gives $x>.778\cdot1.24^{.82/.18}>2.07$ in the last case, more than the $1.5$ used. The residual first term exceeds $.94$.

## One-nat shifted-cost comparison

I audited [band.md](../root/band.md) and [band.py](../root/band.py) independently. I found no substantive error. For reproduction run

```sh
(cd ../root && python3 -B band.py)
python3 -B band-stress.py
```

The exact certificate passed, with 2,467 low boxes and 780 and 700 intervals below and above $x=1$ respectively. The certified margins were above $90437,261482083,94470258$ times $10^{-10}$. I verified the outward bounds, the geometric remainder for the order-189 exponential, the atanh tail for the logarithm, the signs of both reciprocal substitutions in the low test and the orientation of the interval bounds in each high test. In particular $E/(E-1)$ decreases and the first upper endpoint for $s$ increases with $x$ while the second decreases. In the first interval above one the artificial cap $t/z\le1$ is harmless for minimizing the lower quadratics because both free minima are below $.503$.

The independent [row-level diagnostic](band-stress.py) computes $C$ directly, solves for $\gamma$ by bisection and evaluates the original expression (1). Among 13,763 admissible rows over seven dimensions from 425 to $10^8$, including 880 with a high and $v>.50$, every noncontact had negative normalized excess. The largest positive contact discrepancy was $4.21\cdot10^{-16}$. These diagnostics do not substitute for the inequalities.

The following details may help in preparing the proof for readers.

* For $m$ retain the subtracted part of the shifted cost. The denominator for its lower bound at $q_0=7/d$ has correction over $L-1+.262$ at most $2/k+(1+L)/k+7(1-.262)/d<.03355$. This gives $m>6.57$. Also $(L-1+.00004)/(L-2)<1.248$. Direct expansion gives $nU=BD$ and (3), and the row average of (1) is precisely $\gamma(M_2-1-BC)$.
* The common ratio at $1+.08k$ is below $.193B$. The cost of the $r\le1$ terms in (2) is below $.0195k^2$ by $n+1.25k/L+.10kB$. For $r>1$ and $c\le.78D$ the bracket divided by $k$ exceeds $.171$ in both ranges. For $a\le1$ use $.22-(.221+.06+1/k^2)/L-1/k$, and for $a\ge1$ use $.22-(.242+3.5/k^2)/L-3.5/k$. The corresponding $Z/k$ in the no-high case exceeds $.164$. The four corner tests in the $H$ comparison have slack exceeding $.017$ after rounding the $1/k$ loss up to $.003$.
* For $Y<0$, the small positive $e$ bounds at $1.3$ give $2.2ad_0/e<1.302$ and $[p(1-l)-1.1d_0^2]/e^2>.0552$. The remaining large-$e$ margin at $1.3$ and $k=423$ exceeds $.00067$. At $e=1.5$ the ratio $1.1d_0^2/p<.699$ has small slack. The difference $.8d_0-.92p$ at $e=2.5$ is below $.130$. In the $Y>0$ case the function $b_1-t$ is decreasing since $.10996875/(1+.25e)^2<1/(1+e)^2$. Substitution in the test at small $w$ gives a square-completion factor below $.257$. In the remaining compact range, the use of $u^2\le.262u$ after expanding the full square is valid for both signs of $Y_*b_2-u$.
* The new high expansion uses the unshifted $Y$ and the derivative ceiling of $f$ exactly once, with extra expense bounded by $.8\cdot.32/k<.000606$ times $e_+^2/(1+.25e_+)$. The lower bound $h>.779$ for $x\le1$ already implies $x>.22$. In the $Y<0$ extension the tail coefficient is below $.255$. For $x>1$ and $t=-Y>0$, $x\ge8$, the derivative coefficient for the first term is at least $.99995s(s+4)/(5+s)^2>.252$ for $s=\log x$. The last expense has derivative at most $.06(1+.2/x)^2<.064$. Equality requires the two original contacts, forcing $a_j=1$, $V=1$ and uniform total mass on the high positions. This gives the claimed equality family.

Combined with [one.md](one.md), this settles the assignment and remaining large-output comparisons through an entropy deficit of one nat. This audit covers the price argument. The new posterior estimates still merit independent review.
