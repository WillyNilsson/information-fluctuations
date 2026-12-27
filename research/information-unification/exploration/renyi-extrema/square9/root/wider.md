# A quarter nat below the maximum with one large output

This strengthens [the window lemma](window.md). Use the notation of [prices.md](prices.md), in particular $k=d-2\ge423$, $n=k+1$, $L=\log k$, $B=(k-1/k)/L$. Assume a capacity-achieving prior with $d$ positive output masses,
$$ C\ge\log d-.25,\qquad dq_0\ge1.6,\qquad q_i\le e^{-C}\quad (1\le i\le n). $$
Then $M_2\le1+BC$ with equality only on the reduced symmetric design with independent erasure, up to the usual equivalences. The number of inputs is unrestricted. In particular this covers a single unassigned output of mass at least $1.6/d$ in that range.

## Enlarging the scalar estimates

Keep the same $D,b,K,U,g$ and normalization. Increase the scale cap to $1.36$, replace the coefficient $.08$ in $P(a)$ by $.11$, and use $f_1$ from window.md, quadratic with coefficient $1.1$ up to $t_0=.62/2.2$ and then linear with slope $.62$. Both scalar estimates hold with these changes, the lower domain of $y$ in the second now $-1.36$. We give the changes to the proof explicitly.

For $r>1$ and $c\le.7D$, $ar<.80k$ by splitting at $.55k$ and using $.7(L-.9999)/(L-1.598)<.795$. Also $P(a)>.816k$. Thus (2) of prices.md holds with $.016$ in place of $.03$. For $c<0$ use $(U-F)/B>c+U/B>3.6$ and $f_1(c)\le1.1(1.36)^2$.

For $0\le r\le1$, use the low scalar argument with $1.496$ replacing $1.32$. At $Y<0$ the lower quadratic is now $.32akY^2-\tau eY+.109e^2$, since $k/2-.015-1.496(L+1)^2>.32 k$. Its discriminant is negative at $a\ge.6$ by the same monotonicity. At smaller $a$ use $|e|>.4$ and $\tau|Y|<.013$. For $Y>0$ the test (3) uses $.11$ instead of $.08$ and $0\le e\le.36$. At $t\le.5$ use
$$ (1.3/k)[.015+1.496 L^2+(L-.9999)^2/(.44\cdot.996)]<.5. $$
For $L\ge16$ and $t\le L/2$, use $Y\le t\exp(-L/2)$ and $3.8L^2\exp(-L/2)<.5$. For $t>L/2$, $L\ge16$,
$$ M>L/2-1-.015-1.496\cdot4/\exp(1)>(.36/1.36)L. $$
The [rational check](wider.py) covers $6.04\le L\le16$, $.5\le t\le L$. All equality conditions persist.

For $r>1$, $c>.7D$ now gives $x=r/k>.51$ by monotonicity. In (4) use $f_1$ and $.11$. Take $.99998$ in both positive terms since $1-1/(.51 k^2)>.99998$.

* When $y\ge t_0$, use $(x-1)t_0+.99998\cdot.62^2/4.4$ for the sum of the first two terms. At $x\ge1.14$ this exceeds $.11x$. On $1\le x\le1.14$, $h>.699/(1+.2\log x)$, hence $|a-1|<.41$. On $x<1$, $h>.699$, $|a-1|\le.36$. Use the bound $(x-1)t_0+.99998\cdot.62^2/4.4+.698\phi(x)-.11\cdot.36^2 x>.027$ by minimizing explicitly in $x$.
* For $y<t_0$ and $x\le1$ we have $h>.943$ and $x>.693$. The estimate $xe^2\le (1.30|z|+.23|y|)^2/x$ from prices.md applies. At $y\le0$, apply the same weighted square inequality. The coefficients remaining on $z^2,y^2$ exceed $.09,1.07$ respectively, with $zy\ge0$. At $y>0$ the two terms in the numerator have opposite signs so the squares add without a mixed term. Use $\phi(x)\ge.53 z^2$ for $x\le.82$ by $1/(1-u)\ge1+u$ in the integral remainder, and $\phi(x)\ge z^2/2$ thereafter. The retained coefficients exceed $.231$ and $1.091$ respectively. Since $4\cdot.231\cdot1.091>1$, the mixed term is covered strictly except at the contact.
* For $x>1$ and $0\le y<t_0$ use the same estimate as in prices.md, now with $h\ge.943/(1+.2\log x)$. In units $z^2/x$ the available coefficient is at least $.99998\cdot.943/(2\cdot1.2)>.11\cdot2\cdot1.2^2$, and the $y^2$ comparison is immediate.
* For $x>1$, $t=-y\in(0,1.36]$, we still have $h\ge.99998\min\{1,(5+t)/(5+\log x)\}$. Use (5) with coefficients $1.095$ and $.11$ in place of $1.096$ and $.08$. The same rational check goes through $x=8$ on 700 intervals. At $x\ge8$ the derivative of the first term exceeds $.252(5+t)$, whereas the derivative of $.11(z+.2\log x)^2/x$ is below $.116$. Thus the left side increases there. The tails of both series in the check use the same geometric bounds as before, now with $16/72$ for the exponential and $(7/9)^2$ for the logarithm.

## The row comparison

We have $a_i< e^{.25}(L-1+.00004)/(L-1-.25)<1.36$, $W=\sum a_i/k<1.055$ and $m>1.58$ as in window.md. Use $v=m(V-1)/k$. If a high entry occurs and $v\le.30$, the Jensen argument in window.md applies unchanged. With no high entry and $V\le1$, use the corresponding argument in prices.md with $.024$ in place of $.021$ (since $c\le1.36(1+L)/k$ at $r\le1$). Indeed $Z=\sum(r_i-1)_+>.52k$ by $D\le.024n+1.36(L+1)Z$ and the remaining loss is at least
$$ .016kZ-.024nB-1.36Z>0. $$

Otherwise $V>1$ and every $h_i=a_i r_i/k<.8$, since $v>.30$ when there is a high entry. For the maximal informative likelihood $H$ we have $x=H/k\ge\exp(C)/k>.778$. Put $h=ax$ at this entry. As in window.md the maximal contribution to the loss, meaning the contribution at $H$, is at least
$$
 (U-F-Bc)/k^2\ge .775(1-1.11/L-h)+.996h[(1-1/k^2)/L-1/k]>.63-.615h.
$$
Every other $r_i>1$ contributes positively. All $r_i\le1$ together contribute more than $-.024nB/k^2>-.004$.

If $m\ge2$ then $v^2/m\le(1.055-h)^2/2<.626-.615h$ by the endpoint checks at $0,.8$. If $v\le.87$, use $v^2/m\le\min(.87,1.055-h)^2/1.58<.626-.615h$ by checking $0,.185,.8$.

Finally suppose $m<2$ and $v>.87$. Now the common coordinate of the row has probability $p_0=mV/(m+kW)>.82$, while $h<.185$. The likelihood there is at most $1/q_0$ with $q_0\exp C\ge1.6\exp(-.25)>1.24$. Since the mean log likelihood under the row equals $C$, necessarily $p_0<1$ and
$$ H\ge\exp(C)(q_0\exp C)^{p_0/(1-p_0)},\qquad x>1.5 .$$
In the last display for the contribution at $H$, replace $.775$ by $1.49$. Even the first term alone exceeds $.93$, more than $.004+1.055^2/1.58$. This proves strict loss in all residual cases. As before, equality in the Jensen case forces exactly the reduced erasure design.

Run `python3 -B wider.py` here for the two scalar checks.
