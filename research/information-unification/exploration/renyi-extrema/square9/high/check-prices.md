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
