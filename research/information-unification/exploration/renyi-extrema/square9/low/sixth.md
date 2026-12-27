# An explicit unrestricted low-capacity line from $\log(d-2)\ge26$

This replaces the threshold and fraction in [adjusted.md](adjusted.md). Use $k=d-2,\ n=k+1,\ L=\log k,\ B=(k-1/k)/L$ and take $L\ge26$. Define
$$ m=L/2-\tfrac12\log L-2.835,\qquad U=m+1+\log(m/2),\qquad
 A_*=\frac{L}{.956 U^2}+\frac{399e^{-1-.32L}}{.32 L}. $$

**Claim.** For $0<C\le .96/A_*$, in particular for $0<C\le3L/19$, the largest square-channel moment under a capacity-achieving prior equals $1+BC$. The optimizer is the permutation channel with independent erasure described in [transfer.md](transfer.md), with the same equivalences. The statement imposes no conditions on the input or output masses. The bound $.96/A_*$ grows as $.22944 L$. Like the other notes in this directory it is a written proof conditional on the cited comparisons, with directed arithmetic for some scalar estimates.

## The scale estimate

Use the shell optimization and existence argument of [shell.md](shell.md) with $h_0=12,\ \epsilon=.62$. For a shell contender take $n$ columns and for a square-channel contender take $d$ columns. In either case normalized costs are at most one with each column having mean likelihood one, and
$$ \xi+E(G-\xi F)\ge B\quad\text{for all }\xi\ge12 $$
if the contender is at least as good as the proposed optimum. For square channels this uses $F=1$ on every active input and scales $a_j=q_j/C$.

At the shift $h=h_*(L)$ of [the enlarged deletion estimate](root-shift.md), deleting one column in the first case or any two in the second gives $n$ selected columns with $v_j(h)>.3/L$ as in transfer.md. Here $v_j(h)=a_jE[(r_j-1)^2-h\phi(r_j)]$. Their maxima $H_j$ obey $u_j=\log H_j-1>.32L$. Indeed at $H=e^{1+.32L}$ the increasing squared-deviation to entropy ratio is at most $H/(.32L)\le h$, since $e^{.18L}\ge6.25e\sqrt L$ at and above 26.

Now delete any 399 columns in the first case or 400 in the second. Use the same estimate with $k'=k-398$, $L'=\log k'>25$, $h'=h_*(L')$, and $B'=(k'-1/k')/L'$. Then
$$ \sum_{\rm deleted}v_j(h')>B-B'+.6/L' >
   [398(.96)+.6]/L>400(.956)/L, $$
by the derivative bound in [many.md](many.md). Thus at most 399 selected columns have $v_j(h')\le.956/L$. Each has $a_j\le1/\phi(H_j)<e^{-1-.32L}/(.32L)$.

On all other selected columns, with $c_j=a_jE\phi(r_j)$ and $u=u_j$, keeping the entropy debit gives
$$
 \frac{a_j}{c_j}<\frac{L}{.956 u^2}\left(1-\frac{h' u}{H_j}\right)
 \le\frac{L}{.956 u^2}(1-e^{m-u})\le\frac{L}{.956 U^2}.
$$
Indeed $h'u/e\ge e^{L/2-.001}(.16)/(e\sqrt L)>e^m$. For the last step use $u>m$ and $\sqrt{1-e^{m-u}}\le1-\frac12 e^{m-u}\le u/U$, as in adjusted.md. Summing and using $\sum c_j\le1$ gives $A=\sum_{\rm selected}a_j<A_*$. Since $U(26)>.42(26)$ and $U'>.48$, we have
$$ L A_*<\frac{1}{.956(.42)^2}+\frac{399}{.32}e^{-1-.32(26)}<6.05 .$$
In particular $A<.233$ in both laws.

## Ordered comparison on the shell

All rows in the shell have a high, since $A<.38$. Thus the existence, support and sign arguments of shell.md and [the multiplier audit](../../low4/audit.md) apply. Use the ordered count in [fraction.md](fraction.md) with the following constants. We spell out the changes so that only the original ordered estimates and the new deletion estimate are needed for numerical inputs. In [fifteen.md](../../uniform-high/fifteen.md) put $P(-w)=.9+.30w$ for $w>0$. Where there is a negative row, increase each small nonnegative high's column shift if necessary to enforce $d_s\le.30$. This changes no cost-mate test and the estimates for variable shifts in fifteen.md apply. There is a unique nonnegative high in each column if such a row is present. Every high is then at least $e$ by the switch and lower shell cost, so the partner test at zero suffices for negative partners by clipping. These statements also hold for the repeated column.

We claim throughout that $\alpha\le.08$ and
$$ R_s(t)-P(s)+P(t)\ge.69(12-s)_+ , $$
strictly at $s=12$. For $12<s<B/L^2$ use the same formulas as in fifteen.md, with $\alpha^2\le(7/6)^2(.96)(s+1)/(LB)$.

On $s\ge B/L^2$ use $b=H/s,\ c=(1-e^{-L})/L$. We have
$$ b>(\log s)/2\ge(L-3\log L-.001)/2>.31L,\qquad
 Y=cX A_H/s^2\ge cb(b-1)>2.18 ,$$
where $A_H=H+u-s$ now uses the low root $u$. If $Y\ge1/.30$ the original $f=s$ works unchanged. The nonzero choices for $\alpha$ in this region are $\varphi(U_B)/Y$ at the center, where $Y\ge.91L$, or $\delta_+/Y$ away from the center. For the latter, (9) in [dual.md](../../uniform-high/dual.md) with the constants in fifteen.md gives
$$ \alpha L\le 1.15/(1-1.15(1+2\log L)/L)\quad (S\le1),\qquad
 \alpha L\le1.35\quad(S\ge1),$$
using $S(1-\log S)\le1$. Both give $\alpha<.08$.

For $Y<1/.30$, use $f=s\sqrt{.30Y},\ \alpha=0$, so $d_s\le.30$. We have $b<.378L$ by testing $cb(b-1)$ there and $s<B$ since $2b>\log s$ and $\log B>.756L$. Thus
$$ \lambda/s< 2b-\log(sb)\le-.244L+2\log L-\log(.378)+.001<1.15 .$$
The second step uses monotonicity in $b$ and the lower bound on $s$. Hence the loss on nonnegative partners, at most $.30\max(214,1+1.15s)$, is strictly below the intercept $(2\sqrt{.30(2.18)}-1)s-.9$.

Finally for $s\le12$ take $f=16,\ \alpha=1500 L/B<.08$. With $w=(-s)_+$ the bounds in fraction.md give a loss at most $960L$ through $B/5$ and at most $544L(1+w)/(t-2)\le.001(1+w)$ thereafter. Indeed those arguments on $0\le s\le3$ use only nonnegativity in the estimates on the high, while the negative-row estimates scale by $f^2$. The loss through $B/5$ is paid by $\alpha(B-t)$. Above $B$ one can spend an additional five units from the intercept since
$$ (5+1500L)^2<4(5)(.8)B/(2L+1) $$
at 26 and the right side increases faster. The intercept $2f-s-P(s)$ is at least $19.1$ at $0\le s\le12$ and $31.1+.70w$ on the negative axis. Subtracting $5+.001(1+w)$ leaves the required slack.

The ordered count gives $B\ge\bar s+E\alpha(\bar s-B)+.69E(12-s)_+$. Since $\bar s\ge B-.62 E(12-s)_+$ and $.69>1.08(.62)$, we have $s>12$ on every row. The shell maximizer therefore saturates and the profile theorem applies.

## Transfer

At $C\le.96/A_*$ the remaining mass is $q_0\ge.04$, so $0\le r_0\le25$. The increasing ratios give $(r_0-1)^2\le12\phi(r_0)$ strictly off one, and $\phi(r_0)\le2.36(r_0-1)$ when $r_0>1$. Write $\delta=(q_0/C)\phi(r_0)$ and $Z=\sum_{\rm selected}a_j(r_j-1)$. For $r_0>1$ we have $\delta\le2.36|Z|\le2.36 A<.62$. For $r_0\le1$, we have $\delta\le Z$. If $\delta>.62$ then Jensen would give
$$ 1-\delta\ge A\phi(1+Z/A)\ge .233\phi(1+.62/.233)>.38 ,$$
impossible. The selected columns meet the shell bound. Thus the original square-channel moment obeys the line and equality requires $r_0=1$ on every active input, giving the classification as in transfer.md. The witness fits because $U<L$ implies $A_*>1/L$ and, more precisely, $.96/A_*<.96(.956)L$.
