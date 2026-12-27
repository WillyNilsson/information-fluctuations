# Comparing unequal columns by a weighted cost inequality

Throughout $d\ge425$, $k=d-2$, $n=k+1$, $L=\log k>6.04$, $l=1/k$, $B=(k-l)/L$, $\phi(r)=r\log r-r+1$, $b=\phi(l)$ and $D=\phi(k)-b$. Use $0\log0=0$.

**Theorem.** For any finite channel with $d$ positive output masses at a capacity-achieving prior, assume
$$ \log d-C\le1,\qquad d q_0\ge7,\qquad q_j\le e^{-C}\quad (j>0). $$
Then $M_2\le1+BC$. Equality requires the symmetric $n$-input permutation channel of error $1/n$ with independent erasure, up to relabeling, duplicate rows and inactive inputs. The normalized assumptions (N) below suffice as well.

This is a further extension of [the movable-origin argument](arc.md). The cost when the origin is overshot now depends on the weight of the individual output. This avoids paying for all the low coordinates as if each had the largest possible weight. It also permits a smaller collection of exact arithmetic tests than subdividing the weight variable would require.

## Normalization and row prices

Set $u=1-q_0$. With $a>0$, $e=a-1$, $e_\pm=\max(\pm e,0)$ put
$$ p(a)=.06e_-^2+\frac{.17 e_+^2}{1+.25e_+},\qquad d_0(a)=\frac{.32 e_+^2}{1+.475e_+}. $$
Choose $\gamma$ by
$$ \gamma(C-ub)+\sum_{j=1}^n d_0(\gamma q_j)=D,\qquad a_j=\gamma q_j,\quad m=\gamma q_0,\quad W=\sum_j a_j/k. $$
The left side increases continuously from zero to infinity if $C>ub$. We use
$$ C>ub,\quad a_j\le3.5,\quad W\le1.25,\quad m\ge6.5,\quad q_0>e^{-C},\quad e^C/k>.367. \tag{N}$$
In fact $L-1<D/k=L-1+(1+L)/k^2<L-1+.00004$, so $W\le(D/k)/(C-b)<1.25$ and $a_j\le\exp(1)(D/k)/(C-b)<3.5$. Since $d_0(a)/a\le.262$ on this range, monotonicity in $q_0$ gives
$$ m\ge 7\cdot.995(L-1)/(L-1+.034+.262)>6.5 $$
by $\log(d/k)\le2/k$ and $1-b=(1+L)/k$.

Use $r_j$ for the informative likelihoods and $V$ for the common likelihood. On every active row, equal divergence and stochasticity give
$$ c_j=a_j(\phi(r_j)-b)+d_0(a_j),\qquad \sum_j c_j+m\phi(V)=D,\quad \sum_j a_j r_j+mV=kW+m. $$
Set $K=k+l-B,\ U=K(1-l),\ P(a)=K-B p(a),\ g(r)=r^2-1-Br\log r,\ F(a,r)=a g(r)-P(a)(r-1)$. Since $E r_j=E V=1$, the desired excess multiplied by $\gamma$ is the average of
$$ \sum_j F(a_j,r_j)+m[(V-1)^2-B\phi(V)]. \tag{1}$$
We will bound (1) on every row.

Define the convex function $f$ with derivative at most $.8$ by
$$ f(y)=\begin{cases} y^2 & y\le0,\\1.1y^2&0\le y\le t_0,\\.8y-.8^2/4.4&y\ge t_0,\end{cases}\qquad t_0=.8/2.2 . $$
Let $f_a(c)=f(c_+)+1.25 c_-^2/a$. The scalar estimates below for $0<a\le3.5$ use $c=a(\phi(r)-b)+d_0(a)$.

* On $r\le1$ or $c\le.78D$, $F\le U-B f_a(c)$ with equality only at $a=1,r=l$.
* Otherwise, if $y=(D-c)/k\ge-1.25$, $F\le-kU+kB f(y)$ with equality only at $a=1,r=k$.

The second case, called high, occurs at most once on each row since any subset has total cost at least $-1.25k$ and $.56D>1.25k$. This bound also gives $y\ge-1.25$. For any $k$ of the other terms,
$$ \sum f_{a_j}(c_j)\ge k f\big(\sum c_j/k\big). $$
If the sum is nonnegative, apply Jensen to the positive parts. If it is negative apply Cauchy–Schwarz to the negative parts using $\sum a_j\le1.25 k$.

## Paying the common term

Let $v=m(V-1)/k$. On a row with a high and $v\le.50$, $V\le1+.08k$. The increasing ratio $(V-1)^2/\phi(V)$ is strictly below $.20B$ on this range (at one take its limit). At the upper endpoint use $\phi(1+.08k)\ge .08k(L+\log(.08)-1)$ and $\log(.08)>-2.53$. Thus the preceding inequality gives an upper bound on the informative sum of
$$ kB[f(y)-f(y-m\phi(V)/k)]\le.8Bm\phi(V). $$
This proves the claim strictly unless $V=1$.

Since $nU=BD$, in all other cases it suffices to show
$$ \sum_j(U-F-Bc)>m(V-1)^2. \tag{2}$$
Direct expansion yields
$$ U-F-Bc=U+B(ab-d_0)+(r-1)[P+a(B-1)-ar]. \tag{3}$$
For $r\le1$ this is minimized at zero, with value at least $-1-a/L-.08Ba$ by $Kl\le1$, $1-B(1-b)\ge-1/L$ and $d_0-p\le.08a$. The latter bound follows on clearing denominators for $0\le e\le2.5$ (the ratio $(d_0-p)/a$ increases there). The total negative part on these entries costs less than $.0205 k^2$.

For $r>1$ and $c\le.78D$ set $h=ar/k$. For any $z>0$ with $L+\log z>0$, use $\log(r/(kz))\ge1-kz/r$ to obtain
$$ h\le\frac{.78D/k+az}{L+\log z},\qquad
 [P+a(B-1)-ar]/k\ge 1+(a-1-p-a/k^2)/L-a/k-h. $$
This last lower bound exceeds $.17$ by the following estimates. For $a\le1$ use $z=1$ and $p\le.06$. For $1\le a\le3.5$ use $z=.6$, so $h\le.78+1.093(.6a-.38)/L$ by $-\log .6<.511$. The concave function $a-1-p-1.093(.6a-.38)$ is above $-.242$ by its endpoints. Also $ab\ge d_0$.

First consider a row with no high and $V\le1$. With $Z=\sum (r_j-1)_+$, both $m(V-1)^2$ and $m\phi(V)$ are at most $3.5 Z$ by stochasticity. For $r\le1$ we have $c<.98$. For $r>1$, $a\log r\le3.5L$ by the bound on $ar$ (use $z=1$ and the increase of $a\log(1.37k/a)$). Thus $D\le.98n+3.5(L+1)Z$ and $Z>.16k$. This proves (2) by $.17kZ-.0205k^2>3.5Z$.

For the other rows $V>1$. If there is a high then $v>.50$, so every $h\le W-v<.75$. The bracket in (3) is still positive since $p\le .06+.262a$ gives
$$ [P+a(B-1)-ar]/k\ge1-1.06/L-h+(.737/L-1/k)a. $$
Take the maximal informative likelihood $H$ and use $x=H/k$, $h=ax$ there. We have $H\ge e^C$ since $V\le1/q_0<e^C$. Thus $x>.367$, $x-1/k>.364$ and $x-1/k>.993x$. The required payment in units of $k^2$ is at most
$$ .0205+(1.25-h)^2/6.5. $$
If $h\ge.8$ this is less than $.17\cdot.364$, covered by (3) since there is no high. For $h\le.8$ the maximal entry alone contributes at least
$$ .364(1-1.06/L-h)+.993 h(.737/L-1/k). $$
This exceeds the payment. Indeed bound the last $1/k$ loss by $.003$ and use the minimum of the two affine expressions at $1/L=0,1/6.04$. Both dominate the convex payment at $h=0,.8$.

This proves (2). Equality in (1) requires a single high, $V=1$, and equality in all scalar inequalities. Every scale is one, with likelihood $k$ at that high and $l$ elsewhere. Balancing the means gives equal weights on the $n$ possible high positions. The normalization then gives $q_j=C/[(k-1)L]$ for $j>0$, as claimed.

## Low scalar estimate

If $r>1$ and $c\le.78D$, use (3) and $f_a(c)\le c$ at $c\ge0$. At $c<0$ use
$$ (U-F)/B\ge U/B+a\phi(r)>5,\qquad f_a(c)\le1.25a\le4.375 . $$

For $r\le1$ let $Y=r-l,\ \tau=K/B\in[L-1,L-.9999],\ J=r\log(r/l)-r+l$. Then
$$ (U-F)/B=a(J-Y^2/B)-\tau eY+p(a)(1-r),\qquad c=d_0+a(J-LY). $$
Use $f(d_0)\le.92p$. For $0<e\le1.5$ use $1.1d_0^2/p<.70$ by monotonicity. Thereafter $d_0>t_0$ and $.8d_0-.92p$ increases to a value below $.8^2/4.4$ at $e=2.5$, by differentiation. This handles $Y=0$.

For $Y<0$, $J\ge kY^2/2$ and $0\le J-LY\le(L+1)|Y|$.
* For $e\le0$, the required difference is at least $.36akY^2-\tau eY+.059e^2$. If $a\ge.75$ use $4\cdot.36\cdot.059ak>\tau^2$ since $(L-.9999)^2/k$ decreases. If $a<.75$ use $\tau|Y|<.013$.
* For $0<e\le1.3$, use $f(c)\le1.1c^2$ and expand. The remainder is at least
$$ .20akY^2-(.303L+2.303)e|Y|+.054e^2. $$
Indeed $k/2-.015-1.1\cdot2.3(L+1)^2>.20k$, $2.2ad_0/e<1.303$ and $[p(1-l)-1.1d_0^2]/e^2>.054$ by the endpoint bounds. Its discriminant is negative at all $k\ge423$ by monotonicity.
* For $1.3<e\le2.5$, $f(c)\le.92p+.8a(L+1)|Y|$. After division by $a$ the remainder exceeds
$$ .077p/a-\max(0,.8(L+1)-(L-1)e/a)/k>0 $$
by $p/a$ increasing and the bounds at $e=1.3$, $k=423$.

For $Y>0$ put $w=\log(kr)$, $M_0=J/Y=w/(1-e^{-w})-1$ and $j=LY-J\in[0,1]$. Thus $M_0\ge\max(w/2,w-1)$ and $M_0\le L$. Write $t=e/a$ at $e\ge0$.

If $c\ge0$ then $e>0$ and by convexity $f(c)\le .92p(1-aj/d_0)$. Putting $b_1=.92p/d_0$, the difference divided by $a$ is at least
$$ .077p/a + [(b_1-t)L+(1-b_1)M_0-.015Y+.9999t-p/a]Y. $$
Here $.48<b_1<.66$ and $b_1-t$ decreases to a value above $-.06$, still positive at $e=1$. At $e\le1$ the bracket is positive since $.9999t-p/a\ge.86t$ (use $b_1>.48$ directly for $t<.1$). For $e\ge1$ we have $.9999t-p/a>.428$ by clearing denominators. Thus the displayed expression exceeds
$$ .0052+[-.06L+.14w+.4]Y>0 $$
since the adverse term is bounded by $.14\exp[-(1-.06/.14)L-.4/.14-1]$ on optimizing over $w$.

If $c<0$, it suffices to show
$$ M_0-.015Y-(L-.9999)t+
 \frac{.17t^2(1-r)}{(1-.75t)Y}-
 \frac{1.25}{Y}\left(Y(L-M_0)-\frac{.32t^2}{1-.525t}\right)_+^2>0,
 \qquad 0\le t\le5/7. \tag{4}$$
Indeed when $e\ge0$ divide by $aY$ and use $p/a=.17t^2/(1-.75t)$ and $d_0/a=.32t^2/(1-.525t)$. When $e<0$ take $t=0$ since the cross term helps.

For $w\le.5$ complete the square in $t$, using $Y\le1.3w/k$, $r<.004$ and
$$ (1.3/k)[.015+1.25 L^2+(L-.9999)^2/(.68\cdot.996)]<.5 .$$
For $L\ge52$ and $w\le.78L$ use $Y\le w\exp(-.22L)$, $r<.004$ and $2.75L^2\exp(-.22L)<.5$. For larger $w$ with $L\ge52$ use $Y(L-M_0)^2\le4/\exp(1)$ and
$$ .78L-1-.015-1.25\cdot4/\exp(1)>(5/7)L . $$

Here is the remaining rational calculation, which eliminates $t$ before any subdivision. On a box with upper bounds $H,Y_*,R$ for $L,Y,r$ and lower bound $m_*$ for $M_0$ write $b_2=H-m_*$ and $u=.32 t^2/(1-.525t)\le.262$. Then
$$ \frac{(Y(L-M_0)-u)_+^2}{Y}\le
 \frac{(Y_* b_2-u)_+^2}{Y_*}
 \le Y_* b_2^2-(2b_2-.262/Y_*)_+u. $$
For the last inequality, either the coefficient of $u$ vanishes or expand the full square and use $u^2\le.262u$. Set
$$ A=H-.9999,\quad a_0=m_*-.015Y_*-1.25Y_*b_2^2,\quad
 P_0=.17(1-R)/Y_*,\quad Q_0=.40(2b_2-.262/Y_*)_+ . $$
Jensen for the reciprocal shows that (4) is at least
$$ a_0-A t+(P_0+Q_0)t^2/(1-\zeta t),\qquad
 \zeta=(.75P_0+.525Q_0)/(P_0+Q_0) $$
with $\zeta=0$ for a zero denominator. Multiply by $1-\zeta t>0$ and minimize the quadratic on $[0,5/7]$. The [rational check](band.py) does this on a subdivision of $6.04\le L\le52$, $.5\le w\le L$. It uses the lower endpoint of $w$ to bound $M_0$ below by monotonicity, and the upper $w$ and lower $L$ to bound $Y,r$ above.

## High scalar estimate

Put $x=r/k,\ z=x-1,\ h=ax,\ b_0=(1+L)/k^2,\ Y=(D-a(\phi(r)-b))/k=y+d_0/k$. Since $c>.78D$, $r>1$ and $a\le3.5$, we have $x>.22$ by monotonicity. Moreover, for $x\le1$,
$$ h(L-1)\ge h(L-1+\log x)>.78(L-1)-3.5b_0-.915/k $$
so $h>.779$. Directly
$$ F+kU=-k^2 zY/L-a(r-l)k\phi(x)/L+B p(a)(r-1),\qquad Y=(L-1)(1-h)-h\log x-e b_0. $$
Since $f(y)\ge f(Y)-.8d_0/k$ and $1-1/(k^2x)>.99996$, it suffices to show
$$ zY+.99996 f(Y)+.99996 h\phi(x)\ge x p(a)+\frac{.00061 e_+^2}{1+.25e_+}. \tag{5}$$

For $.22<x<1$ and $a\ge1$ put $X=1-x$, $s=(h-x)/X$. When $Y\ge0$,
$$ \max(0,(.779-x)/X)\le s\le u(x)=\min\left(\frac{2.5x}{X},\,1+\frac{-\log x}{X(5.04+\log x)}\right). $$
Since $X<.78$, we have $zY+.99996 f(Y)\ge-.228X^2$ by minimizing the quadratic and using the slope on the tail. The [rational check](band.py) proves
$$ .99996(x+sX)\phi(x)/X^2-\frac{(.17+.00061/x)s^2}{x+.25sX}>.228 \tag{6}$$
on the displayed interval. The left side is concave in $s$, so it suffices to check both endpoints. On a box $l_1\le x\le h_1$, enlarge the interval using $h_1$ for the lower bound and the first upper bound, and $l_1$ for the second upper bound. Use $h_1$ to bound $\phi(x)/X^2$ below by monotonicity, and replace $x,X$ in the two linear forms by $l_1,1-h_1$.

For $Y<0$ set $s_0=\min(s,u(x))$. Then $s\le s_0+.29|Y|/X$ since $5.04+\log(.22)>1/.29$, and
$$ s^2\le1.35s_0^2+3.86\cdot.29^2 Y^2/X^2. $$
Here the lower bound on $s$ also holds for $s_0$, since the second upper bound is greater than one. The check verifies (6) with $1.35$ multiplying the expense and zero on the right. Use $h\ge x+s_0 X$ and the smaller denominator at $s_0$. The tail coefficient $3.86\cdot.29^2(.17+.00061/x)/x$ is less than $.26$, which is covered by $.99996 f(Y)/X^2$. This proves (5).

For $x\le1$ and $a<1$, $Y\ge5(1-h)\ge5\max(1-x,x|e|)$. When $Y\le t_0$, $zY$ costs at most $.2Y^2$ and $.06xe^2\le.06Y^2/(25x)$. For $Y\ge t_0$ use $f(Y)\ge.40Y$, $1-x<.221$ and $.06xe^2\le.012Y$.

For $x\ge1$, $a\ge1$ we have $1.25\ge -Y\ge5(z+xe)$, so the quadratic alone pays. For $x>1$, $a<1$, $Y\ge0$, use $(x-1)t_0+.99996\cdot1.1 t_0^2>.06x$ at $Y\ge t_0$. For $0\le Y<t_0$,
$$ h\ge.927/(1+.2\log x),\quad x e^2\le(2\cdot1.2^2 z^2+2\cdot.2^2Y^2)/x,\quad
 x\phi(x)\ge z^2\max(1,\log x)/2 . $$
The first two inequalities follow from the identity for $Y$ and $1-h\le.2(Y+\log x)$. The last follows by differentiation, as in [the first price argument](prices.md). The coefficient of $z^2/x$ left over exceeds $.99996\cdot.927/(2\cdot1.2)-.06\cdot2\cdot1.2^2>0$, sufficient since $zY\ge0$.

Finally let $x>1,\ a<1,\ t=-Y\in(0,1.25]$. As in prices.md, $x|e|\le z+.2\log x$ and $h\ge\min(1,(5+t)/(5+\log x))$. It suffices to show
$$ .99995\min\{1,(5+t)/(5+\log x)\}\phi(x)+.995 t^2-zt-.06(z+.2\log x)^2/x>0 . $$
For $x\ge8$ the derivative of the first term exceeds $.252(5+t)>t+.064$, with the last expense having derivative below $.064$. On $1<x\le8$ the check divides by $z^2$ and minimizes both quadratic lower bounds in $t/z$. The first box uses the continuous limit at one and both minima below one. This proves the high estimate with equality only at $x=a=1$.

## Certificate

Run `python3 -B band.py` here. The check accepts 2,467 low boxes, 780 intervals below one (including infeasible intervals) and 700 above. The exponential series through degree 189 has remaining ratio at most $52/190$. The logarithm on $[1,8]$ uses twice the inverse hyperbolic tangent with geometric tail ratio at most $(7/9)^2$. These are exact rational comparisons. The other inequalities are written arguments.
