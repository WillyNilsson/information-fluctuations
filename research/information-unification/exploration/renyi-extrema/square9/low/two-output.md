# Replacing two large outputs by one shell coordinate

**Endpoint conclusion.** Assuming the earlier numerical inputs and [the new shell bound](endpoint-425.md), for $d=425$ and $0<C\le5\cdot10^{-10}$ nats the unrestricted second likelihood moment at a Shannon-optimal prior has exact maximum
$$ 1+B C,\qquad B=(423-1/423)/\log423 .$$
The optimizer is the 424-symbol permutation channel with independent erasure, up to relabeling, inactive inputs and splitting identical rows. No hypothesis is made on either marginal. This is a short interval, but the argument treats the case of two outputs having much larger mass than $C$. A bound on the second largest scale derived only from the $423$-column gap would give a much smaller interval.

## 1. Bounding the scales outside the two largest outputs

Use $a_j=q_j/C$ for output probabilities $q_j$, and likelihood ratios $r_j$ under the input prior. Pad unused output columns with scale zero and likelihood one. The means equal one. On every active input,
$$
 F=\sum_j a_j\phi(r_j)=1,\qquad \phi(t)=t\log t-t+1 ,
$$
by equality of row divergences. Define $G=\sum_j a_j(r_j-1)^2$, so the second moment is $1+C\mathbb E G$. A contender reaching the proposed maximum has $\mathbb E G\ge B$. Order the 425 outputs by decreasing scale, indexed $0,1,\ldots,424$. Write $v_j=a_j\mathbb E[(r_j-1)^2-2\phi(r_j)]$ and $c_j=a_j\mathbb E\phi(r_j)$.

For $1\le i\le423$, deleting the first $i+2$ outputs leaves at most $423-i$ columns with row costs at most one. By the [exact relaxation values](../../uniform/classification.tex) and their [upper endpoints](../../uniform-small/all.log),
$$
 v_0+v_1+\sum_{j=2}^{i+1}v_j\ge B-E_{423-i}>.1379 i ,\tag{3}
$$
where $E_0=2$. These are 423 rational checks against the table in [endpoint-425.py](endpoint-425.py).

For $j\ge2$ of positive scale define $x_j>0$ by $a_j\phi(1+x_j)=1$, taking $1/x_j=0$ at zero scale. These reciprocals are decreasing in $j$. For any $r\le1+x_j$ we have $(r-1)^2\le(2+2x_j/3)\phi(r)$ by the integral Taylor bound. Consequently $v_j/x_j\le2c_j/3$, and also $(v_0+v_1)/x_2\le2(c_0+c_1)/3$ since $a_0,a_1\ge a_2$. Summation by parts in (3) yields
$$
 .1379\sum_{j=2}^{424}1/x_j
 \le (v_0+v_1)/x_2+\sum_{j=2}^{424}v_j/x_j\le2/3 .
$$
Thus the total scale off the pair obeys
$$
 A_R=\sum_{j=2}^{424}a_j
 \le\sum_{j=2}^{424}(2/x_j^2+2/(3x_j))
 \le\frac{8}{9(.1379)^2}+\frac4{9(.1379)}<50 .\tag{4}
$$
In particular this estimate is independent of the tiny gap $B-E_{423}$.

We will use the following row estimate. If the total scale in a block is at most $A$, its signed displacement $Z=\sum a_j(r_j-1)$ satisfies
$$ Z^2\le 2A+2Z/3 .$$
This follows by Jensen from its cost at most one and $\phi(1+t)\ge t^2/(2+2t/3)$ on $t\ge-1$.

## 2. A bounded second output

If $a_1\le43$, the scale outside column zero is below $93$ by (4). The displacement in that block satisfies $|Z|<14$. Therefore $q_0\ge1-93C$ and $r_0=1-CZ/q_0$ obeys
$$ (q_0/C)\phi(r_0)\le 14^2 C/[2(1-93C-14C)]<100 C\le5\cdot10^{-8} .$$
Also $(r_0-1)^2\le12\phi(r_0)$ strictly off one. The other 424 columns are in the shell. Its bound gives $\mathbb E G\le B$ with equality only if $r_0=1$ throughout and the other columns are the classified permutations.

## 3. Combining a pair of large outputs

Now assume $a_1>43$. Put
$$
 Q=q_0+q_1,\quad A=Q/C,\quad \kappa=q_1/q_0\in(0,1],
 \qquad r_1=1+s+t,\quad r_0=1+s-\kappa t .
$$
These equations define $s,t$ uniquely on each row, and $\mathbb E s=\mathbb E t=0$. Since $Q\ge1-50C$, (4) and the displacement estimate on the remaining columns give $|s|<10.35 C/Q<10.4C$. The bound $a_1\phi(r_1)\le1$ gives $|r_1-1|<.224$ because $43(.224)^2>2+2(.224)/3$. Thus $|t|<.225$.

Write $D=A\kappa t^2$. The pair contributes row reward $A s^2+D$. Its cost is exactly
$$
 A\phi(1+s)+J,\qquad
 J=D\int_0^1\frac{1-x}{\,1+s+(1-\kappa)xt-\kappa x^2t^2/(1+s)\,}\,dx .\tag{5}
$$
This follows by Taylor expansion of $\phi$ about $1+s$. The two first derivatives cancel and the weighted sum of reciprocals in the second derivative has the indicated denominator. It is positive because both original entries are positive and so are all intervening points. The denominator is at most $1.25$, so $D\le2.5 J\le2.5$.

Define one new column, with
$$
 \gamma=\max(C,1-\kappa),\qquad
 r'=1+\gamma t,\qquad
 a'=(1-18C)A\kappa/\gamma^2 .
$$
It is positive and has mean likelihood one. The floor $C$ keeps the construction finite even at $\kappa=1$. The row reward is $(1-18C)D$, while the row cost is $(1-18C)U$ with
$$ U=D\int_0^1\frac{1-x}{1+\gamma xt}\,dx .$$

Here is the useful estimate,
$$ (1-14C)U\ \le J\ \le (1+18C)U .\tag{6}$$
Indeed $1+\gamma xt\ge.775$. Subtract this denominator from the one in (5). The difference is at most $10.625 C$ since $|\gamma-(1-\kappa)|\le C$. It is at least $-13.135 C$ since
$$ \kappa t^2/(1+s)=D/[A(1+s)]<2.51 C. $$
Thus the ratio of denominators lies in $[1-17C,1+14C]$, and taking reciprocals gives (6).

The lost cost from replacing the pair is
$$
 \delta=A\phi(1+s)+J-(1-18C)U .
$$
By (6) it is at least $A\phi(1+s)+4C U$. It is also below $55C+37C$ by the bound on $s$, $A\le1/C$, and $36U\le36J/(1-14C)<37$. In particular $\delta<5\cdot10^{-8}$. The lost reward satisfies
$$
 A s^2+18C D \ \le\ 12\delta ,
$$
strictly unless $s=t=0$. Indeed $s^2\le3\phi(1+s)$ here, and $D\le2.5U$ by $1+\gamma xt\le1.25$. This is precisely where shrinking the new scale by $1-18C$ pays for the denominator changes in (6).

## 4. Conclusion and general form

Keep all columns off the pair and use the new column in its place. The result is a law on 424 columns with row cost $1-\delta$ and means one. The shell theorem therefore gives $\mathbb E G\le B$. Equality in this case would require $s=t=0$ throughout, making the new column constant and contradicting positive gain on every shell column. This rules out the entire two-large-output case for equality. In Section 2 equality gives the announced witness, which is feasible as $C<422\log423/424$.

This proof used the dimension only through (3)–(4) and the shell theorem. In particular any other instance with total scale below $50$ outside the two largest outputs and a shift-12 shell of width $\epsilon\le5\cdot10^{-8}$ has the same transfer through $C=\epsilon/100$. The two-column replacement is made in the shell optimization, where arbitrary scales are allowed. Its scale is not asserted to be an output probability divided by $C$ in a valid channel.
