# An unequal-mass comparison with a movable origin

Let $d\ge425$ and suppose a channel has $d$ positive output masses under a capacity-achieving prior. The input alphabet may be any finite set. Put $k=d-2,\ n=k+1,\ L=\log k,\ l=1/k,\ B=(k-l)/L,\ \phi(r)=r\log r-r+1,\ b=\phi(l),\ D=\phi(k)-b$. All logarithms are natural. Use $0\log0=0$.

**Theorem.** Suppose
$$ \log d-C\le.60,\qquad d q_0\ge4.8,\qquad q_j\le e^{-C}\quad(j\ne0). $$
Then $M_2\le1+BC$. Equality requires the symmetric $n$-input channel with error $1/n$ and independent erasure, up to relabeling, duplicate rows and inactive inputs. More generally the same conclusion holds under the normalized conditions specified below.

The new step compared with [the first price argument](prices.md) is to allow the origin in the scalar cost to depend on the scale of that output. The adjustment is quadratic on the large side only. This keeps the total cost identity exact while allowing an individual scale more than twice that of an informative output at equality.

## Normalization

Write $u=1-q_0$. For a positive scale $a$ let
$$ e=a-1,\qquad p(a)=.06(e_-)^2+.14(e_+)^2,\qquad d_0(a)=.32(e_+)^2. $$
Here $e_+=\max(e,0)$ and $e_-=\max(-e,0)$. Take $\gamma>0$ uniquely determined by
$$ \gamma(C-ub)+\sum_{j=1}^{n}d_0(\gamma q_j)=D,\qquad a_j=\gamma q_j,\quad m=\gamma q_0,\quad W=\sum_j a_j/k. $$
The left side increases from zero to infinity when $C>ub$. We will only need the normalized conditions
$$ C>ub,\quad a_j\le2.1,\quad m\ge4.3,\quad W\le1.136,\qquad q_0>e^{-C},\quad e^C/k>.548. \tag{N}$$
Indeed $D/k=L-1+(1+L)/k^2<L-1+.00004$ and $L>6.04$. The hypothesis gives $W\le(D/k)/(C-b)<1.136$, $a_j\le e^{.60}(D/k)/(C-b)<2.1$. Since $d_0\le.388$, the lower bound on $m$ follows by using $D-.388n$ in the numerator, $C=\log d$ and then the smallest $q_0$ by monotonicity,
$$ m\ge\frac{4.8\cdot.995(L-1-.388\cdot1.003)}{L-1+.034}>4.3. $$
Use $\log(d/k)\le2/k$ and $1-b=(1+L)/k$ in the denominator.

On a row define $r_j$ to be its likelihood on informative coordinates, $V$ that on the common coordinate 0, and
$$ c_j=a_j(\phi(r_j)-b)+d_0(a_j),\qquad \sum c_j+m\phi(V)=D,\qquad kW+m=\sum a_j r_j+mV. $$
Set $K=k+l-B,\ U=K(1-l),\ P(a)=K-Bp(a),\ g(r)=r^2-1-Br\log r,\ F(a,r)=a g(r)-P(a)(r-1)$. As in prices.md, $nU=BD$ and it suffices to prove
$$ \sum F(a_j,r_j)+m[(V-1)^2-B\phi(V)]\le0. \tag{1}$$
Averaging over the prior gives $\gamma(M_2-1-BC)$ since every likelihood has mean one.

Define a convex function with derivative at most $.62$ by
$$ f(y)=\begin{cases}.90y^2&y\le0,\\1.1y^2&0\le y\le t_0,\\.62y-.62^2/4.4&y\ge t_0,\end{cases}\qquad t_0=.62/2.2. $$
Use the following scalar estimates proved below, writing $c=a(\phi(r)-b)+d_0(a)$ with $0<a\le2.1$.

* On $r\le1$ or $c\le.82D$, $F\le U-B f(c)$ with equality only at $a=1,r=l$.
* Otherwise, with $y=(D-c)/k\ge-1.14$, $F\le-kU+kB f(y)$ with equality only at $a=1,r=k$.

A high entry, meaning the second case, is unique on its row because every subset has total cost at least $-1.136k$ and $.64D>1.136k$. It automatically has $y\ge-1.14$.

## Closing the row estimate

Let $v=m(V-1)/k$. On a row with a high and $v\le.60$, $V\le1+.14k$. The increasing ratio $(V-1)^2/\phi(V)$ is at most $.38B$, strictly off one, by evaluating at that endpoint and using $\log(.14)>-1.97$. Jensen on the other $k$ terms of (1) leaves at most
$$ kB[f(y)-f(y-m\phi(V)/k)]\le.62 Bm\phi(V) $$
before adding the common term. This gives (1) strictly unless $V=1$.

For the other rows, it suffices to show
$$ \sum (U-F-Bc)>m(V-1)^2 . \tag{2} $$
The identity
$$ U-F-Bc=U+B(ab-d_0)+(r-1)[P+a(B-1)-ar] \tag{3}$$
is exact. At $r\le1$ it is minimized at zero. There it is bounded below by
$$ -1-a/L-.18 B(e_+)^2 $$
using $Kl\le1$ and $1-B(1-b)\ge-1/L$. All such terms together contribute more than $-.023k^2$ since $(e_+)^2/a\le1.21/2.1$ and $W\le1.136$.

If $r>1$ and $c\le.82D$, then $h=ar/k\le(.82D/k+a)/L$ by $\log(r/k)\ge1-k/r$. Consequently
$$ [P+a(B-1)-ar]/k\ge .18-\frac{.18+.17+.00004+2.1/k^2}{L}-2.1/k>.115. $$
Also $ab\ge d_0$. For a row with no high and $V\le1$, put $Z=\sum (r_j-1)_+$. Then $m(V-1)^2$ and $m\phi(V)$ are at most $2.1 Z$. At $r\le1$, $c<.424$. At $r>1$, $a\log r\le2.1L$ by the bound just given on $ar$ and monotonicity of $a\log(1.04 k/a)$. Therefore $D\le.424n+2.1(L+1)Z$ and $Z>.31k$. This gives (2) by $.115kZ-.023k^2>2.1Z$.

In the remaining cases $V>1$. If there is a high then $v>.60$ so every $h\le W-v<.536$, and the bracket in (3) still exceeds $.115k$ by $P/k\ge1-1.17/L$. Take $H$ maximal among informative likelihoods and use $x=H/k$, $h=ax$ at this entry. We have $H\ge e^C$ since $V\le1/q_0< e^C$, so $x>.548$. The remaining cost after paying for the low terms, in units of $k^2$, is at most
$$ .023+(1.136-h)^2/4.3. $$
For $h\ge.8$ this is less than $.115\cdot.545$, already covered by $H$. For $h\le.8$ the contribution at $H$ is at least
$$ .545(1-1.17/L-h)+.995h[(1-1/k^2)/L-1/k]. $$
Here $1-1.17/L-h>0$. This is at least $.438-.384h$ through $h=.64$, and at least $.545(1-h)-.003$ after $.64$. To see this, the coefficient of $1/L$ is $-.63765+.995h(1-1/k^2)$. At $.64$ it is still negative, but at worst $-.00086$ thereafter. The two affine bounds dominate the remaining cost by checking the endpoints of each interval. This proves (2).

Equality in (1) therefore requires the scalar contacts, with all scales one and exactly one high on each row. The positions of the high have equal total prior by mean balance. The normalization recovers $q_j=C/[(k-1)L]$ for $j>0$, as required.

## Low scalar estimate

At $r>1$ and $c\le.82D$, (3) and $f(c)\le c$ at $c\ge0$ suffice. At $c<0$ use
$$ (U-F)/B\ge U/B+a\phi(r)>5,\qquad f(c)\le .90\cdot2.1^2. $$

At $r\le1$ let $Y=r-l,\ \tau=K/B\in[L-1,L-.9999],\ J=r\log(r/l)-r+l$. Then
$$ (U-F)/B=a(J-Y^2/B)-\tau eY+p(a)(1-r),\qquad c=d_0+a(J-LY). $$
At $Y=0$ the assertion follows from $f(d_0)\le.127(e_+)^2$, by evaluation at $e=1.1$ and monotonicity of $f(s)/s$ for $s>0$.

First let $Y<0$. Use $J\ge kY^2/2$ and $0\le J-LY\le (L+1)|Y|$.
* For $e\le0$, the required difference is at least $.36akY^2-\tau eY+.059e^2$. For $a\ge.75$ use $4\cdot.36\cdot.059ak>\tau^2$ since $(L-.9999)^2/k$ decreases. For $a<.75$ use $\tau|Y|<.013$.
* For $0<e\le.9$, expand $f(c)\le1.1c^2$. The remaining difference is at least
$$ .25akY^2-(.204L+2.204)e|Y|+.048 e^2 . $$
Indeed $k/2-.015-1.1\cdot1.9(L+1)^2>.25k$, $.704\cdot.9\cdot1.9<1.204$ and $.14(1-l)-1.1\cdot.32^2\cdot.9^2>.048$. Its discriminant is negative at all $k\ge423$ by monotonicity.
* For $.9<e\le1.1$ use $f(c)\le .127 e^2+.62a(L+1)|Y|$. This leaves at least
$$ .0126 e^2-\max(0,.62a(L+1)-(L-1)e)/k>0 $$
by the endpoint bounds at $e=.9$ and $k=423$. The coefficient inside the maximum decreases with $e$, and at $.9$ the ratio to $k$ decreases.

Now take $Y>0$ and set $t=\log(kr)$, $M_0=J/Y=t/(1-\exp(-t))-1$, $j=LY-J\in[0,1]$. We have $M_0\ge\max(t/2,t-1)$ and $M_0\le L$. Put $M=M_0-.015Y$.

When $c\ge0$ necessarily $e>0$. By convexity $f(c)\le.127 e^2-.396 a j$. The difference divided by $a$ is at least
$$ .0126e^2/a + [ .396L+.604M_0-.015Y-((L-.9999)e+.14e^2)/a ]Y . $$
If $e\le.65$ the bracket is positive, since $.396>.65/1.65$ and $(.9999e-.14e^2)/a$ covers $.015Y$ when $e\ge.1$ (for smaller $e$ the $L$ term suffices). Otherwise the expression is at least
$$ .0032+[-.128L+.302t+.32]Y>0, $$
as the adverse part is bounded by $.302\exp[-(1-.128/.302)L-.32/.302-1]<.0013$ on optimizing over $t$.

When $c<0$ and $e\ge0$ we have $|c|=j+je-.32e^2\le j(1+j/1.28)$. It suffices to show
$$ M-.90Y(L-M_0)^2(1+j/1.28)^2+e(M-\tau)+.14e^2(1-r)/Y>0,\quad 0\le e\le1.1 . \tag{4}$$
At $e<0$, $|c|=a j$, so the case $e=0$ of (4) pays for it after multiplying by $a$, with helpful cross term.

Since $.90(1+1/1.28)^2<2.86$, completing the square settles $t\le.5$ by $Y\le1.3t/k$, $r<.004$ and
$$ (1.3/k)[.015+2.86L^2+(L-.9999)^2/(.56\cdot.996)]<.5. $$
For $L\ge32,\ t\le.70L$ use $Y\le t\exp(-.30L)$ and $4.66 L^2\exp(-.30L)<.5$. For larger $t$ with $L\ge32$ use $Y(L-M_0)^2\le4/\exp(1)$ and
$$ .70L-1-.015-2.86\cdot4/\exp(1)>(1.1/2.1)L. $$
The [rational check](arc.py) handles $6.04\le L\le32$ and $.5\le t\le L$. It lower-bounds $M_0$ at the lower $t$, uses upper bounds on $Y,r,j,L$, and minimizes the resulting quadratic on the indicated interval.

## High scalar estimate

Put $x=r/k,\ z=x-1,\ h=ax,\ b_0=(1+L)/k^2,\ Y=(D-a(\phi(r)-b))/k=y+d_0/k$. Then $x>.39$ by monotonicity and $c>.82D$. The exact identity
$$ F+kU= -k^2 zY/L-a(r-l)k\phi(x)/L+B p(a)(r-1) $$
follows by substitution. Since $f(y)\ge f(Y)-.62d_0/k$ it suffices to show
$$ zY+.99998 f(Y)+.99998 h\phi(x)\ge x p(a)+.00047(e_+)^2. \tag{5} $$
Here $1-1/(k^2x)>.99998$. We will use
$$ Y=(L-1)(1-h)-h\log x-e b_0 . $$

Suppose $.39<x<1$ and $a\ge1$. Write $X=1-x$, $s=(h-x)/X$. When $Y\ge0$,
$$ 0\le s\le u(x)=\min\left(\frac{1.1x}{1-x},\ 1+\frac{-\log x}{(1-x)(5.04+\log x)}\right). $$
In this range $zY+.99998f(Y)\ge-.228X^2$ by minimizing the quadratic and noting $X<.61$. The [rational check](arc.py) proves
$$ .99998(x+sX)\phi(x)/X^2-(.14+.00047/x)s^2/x>.228 \tag{6}$$
for $0\le s\le u(x)$. By concavity it tests the two endpoints. On each interval it uses the right endpoint for $\phi(x)/X^2$, which is decreasing, and the smaller of the two separate upper bounds on $u$. In fact it verifies the endpoint inequalities even for that possibly larger endpoint.

For $Y<0$, $s\le u(x)+|Y|/[X(5.04+\log x)]$. Use $s_0=\min(s,u(x))$ and
$$ s^2\le1.4s_0^2+3.5\cdot.25^2 Y^2/X^2. $$
The check also verifies (6) with $1.4$ multiplying the expense and zero on the right, and $3.5\cdot.25^2(.14+.00047/x)/x<.08$. Since $h\ge x+s_0 X$ and $zY\ge0$, (5) follows. At $x=1$ the same conclusion follows from $Y=-(L-1+b_0)e$ directly for $a\ge1$.

For $x\le1,\ a<1$ we have $h>.819$ by $c>.82D$, and $Y\ge5(1-h)\ge5\max(1-x,x|e|)$. For $Y\le t_0$ the term $zY$ costs at most $.2Y^2$, and $.06x e^2\le.06Y^2/(25x)$. For $Y\ge t_0$ use $f(Y)\ge.31Y$, $1-x<.181$ and $.06x e^2\le.012Y$.

For $x>1$ and $a\ge1$ put $t=-Y$. Here $1.14\ge t\ge 5(z+xe)$, so $x\le1.228$, and the $t^2$ term alone suffices. For $x>1,\ a<1,\ Y\ge0$, use $(x-1)t_0+.99998\cdot1.1t_0^2>.06x$ at $Y\ge t_0$. For $0\le Y<t_0$, the bounds from prices.md give
$$ h\ge.943/(1+.2\log x),\quad x e^2\le (2\cdot1.2^2 z^2+2\cdot.2^2Y^2)/x,\quad x\phi(x)\ge z^2\max(1,\log x)/2 . $$
The retained coefficient of $z^2/x$ exceeds $.99998\cdot.943/(2\cdot1.2)-.06\cdot2\cdot1.2^2>0$, sufficient since $zY\ge0$.

Finally take $x>1,\ a<1,\ t=-Y\in(0,1.14]$. As in prices.md it suffices to show
$$ .99995\min\{1,(5+t)/(5+\log x)\}\phi(x)+.896 t^2-zt-.06(z+.2\log x)^2/x>0 . $$
For $x\ge8$ the derivative of the first term exceeds $.252(5+t)>t+.064$, with the last expense having derivative below $.064$. On $1<x\le8$ the check divides by $z^2$ and minimizes both quadratic lower bounds in $t/z$. The first box uses the continuous limit at one and both minima below one. This finishes the high estimate with equality only at $x=a=1$.

## Certificate

Run `python3 -B arc.py` in this directory. The elementary functions in the 1,930 low boxes, 610 intervals below one and 700 above use rational enclosures. The exponential series through degree 119 has remaining ratio at most $32/120$ and the series for $\log x$ on $[1,8]$ uses twice the inverse hyperbolic tangent with geometric tail ratio at most $(7/9)^2$. All inequalities not included in the script are written arguments.
