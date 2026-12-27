# An explicit line bound for unequal informative masses

Working result. Let $d\ge425$, $k=d-2$, $n=k+1$, $L=\log k$, $l=1/k$, $B=(k-l)/L$, $\phi(r)=r\log r-r+1$, $b=\phi(l)$ and $D=\phi(k)-b$. All logarithms are natural. Take a channel with any finite number of inputs and $d$ positive output masses at a capacity-achieving prior. Distinguish an output of mass $q_0$, and put $u=1-q_0$.

**Theorem.** Suppose $C>ub$, and define
$$ a_i=\frac{Dq_i}{C-ub}\quad(1\le i\le n),\qquad m=\frac{Dq_0}{C-ub}.$$
If $a_i\le1.2$ for all $i$ and $m\ge n/2$, then
$$M_2\le1+BC.$$
Equality requires $a_i=1$ throughout, the reduced symmetric channel with independent erasure, up to relabeling, inactive inputs and duplicate rows. There is no lower bound on the positive $a_i$. For example, on the full proposed family $q_0=1-nC/T$ with $T=(k-1)L$ and $0<C\le2T/(3n)$, one can redistribute the other masses arbitrarily subject only to $q_i\le1.2 C/T$. The result does not assume equality of any of these masses.

## Normalization and comparison

On an active row put $r_i=W_i/q_i$ on informative outputs, $V=W_0/q_0$ and $c_i=a_i(\phi(r_i)-b)$. Equal row divergence and stochasticity give
$$ \sum c_i+m\phi(V)=D,\qquad m(1-V)=\sum a_i(r_i-1). $$
All these likelihoods have mean one over inputs. Set
$$ K=k+l-B,\quad P(a)=K-.08B(a-1)^2,\quad g(r)=r^2-1-Br\log r,\quad F(a,r)=a g(r)-P(a)(r-1),\quad U=K(1-l). $$
Then $D=KL$, $nU=BD$ and $g(k)=g(l)=0$. It suffices to show on each row that
$$ \sum_i F(a_i,r_i)+m[(V-1)^2-B\phi(V)]\le0. \tag{1}$$
Indeed the mean left side is $D(M_2-1-BC)/(C-ub)$. The change from $\phi$ to $\phi-b$ shifts the low-contact cost to zero. This permits combining a high entry estimate with convexity on the rest.

Define the convex function $f(y)=1.1y^2$ for $y\le.4$ and $.88y-.176$ otherwise. We use two scalar inequalities, proved below. Throughout, $0<a\le1.2$ and $c=a(\phi(r)-b)$.

1. For $r\le1$ or $c\le.7D$, $F(a,r)\le U-B f(c)$, with equality only at $a=1,r=l$.
2. For $r>1$ and $c>.7D$, with $y=(D-c)/k\ge-1.2$,
$$ F(a,r)\le-kU+kB f(y) $$
with equality only at $a=1,r=k$.

If a high entry as in 2 occurs, all others have $c_i\le.7D$ because $c_i\ge-1.2$ and $1.2k<.4D$. Also $y\ge-1.2$. For the common coordinate $0\le V\le1+1.2n/m<3.41$, so $(V-1)^2\le 6.82\phi(V)$ by Taylor's theorem. Since $B>69$ and $f'\le.88$, the common loss pays strictly for the increase
$$kB\left[f(y)-f\left(y-\frac{m\phi(V)}k\right)\right]$$
unless $V=1$. Jensen on the other $k$ entries proves (1).

## Rows without a high entry

For $r>1$ and $c\le.7D$ we have $ar<.79k$. This is immediate at $r\le.57k$. Otherwise use
$$ ar\le .7D/(\log r-1)\le .7k(L-.9999)/(L-1.563)<.79k.$$
Also $P(a)>.82k$ since $L>6.04$. Hence, using $B>2$,
$$ U-F(a,r)-Bc=U+aBb+(r-1)[P(a)+a(B-1)-ar]>.03k(r-1). \tag{2}$$
For $r\le1$ use 1 above and $c\le1.2(1+L)/k<.021$ to get $U-F-Bc\ge-.021B$. Write $Z=\sum (r_i-1)_+$. As $nU=BD$, the left side of (1) is at most
$$.021nB-.03k Z+m(V-1)^2.$$
For $r>1$ the estimate $ar<.79k$ gives $a\log r\le1.2L$ (maximize $a\log(.79k/a)$ on this interval), so $c\le1.2L(r-1)$. Thus $D\le.021n+1.2L Z+m\phi(V)$. If $V\le1$, both $m\phi(V)$ and $m(V-1)^2$ are at most $1.2Z$. If $V>1$, convexity gives $m\phi(V)\le(n/2)\phi(3.4)<.9n$ and $m(V-1)^2\le2.88n$. In either case $Z>.55 k$ by $D>k(L-1)$ and $L>6.04$. Substitution gives strict negativity at $k\ge423$.

Equality now requires one high per row, all scales one, $V=1$, and the informative likelihoods a permutation of $(k,l,\ldots,l)$. Mean balance gives uniform total weight on each high position. Conversely these rows with those weights realize the stated bound by the equal-divergence identity.

## Low scalar estimate

For $r>1$ and $0\le c\le.7D$ the result follows from (2) since $f(c)\le c$. When $r>1$ and $c<0$, the same identity gives $(U-F)/B>c+U/B>3.7$ whereas $f(c)\le1.584$.

Take $0\le r\le1$. Put $e=a-1$, $Y=r-l$, $\tau=K/B\le L-.9999$ and $J=r\log(r/l)-r+l$. Then
$$ (U-F)/B=a[J-Y^2/B]-\tau eY+.08 e^2(1-r),\qquad c=a(J-LY). $$
At $Y=0$ the assertion follows immediately. For $Y<0$, $J\ge kY^2/2$ and $|c|\le a(L+1)|Y|$ by the endpoint secant slopes of $\phi$ on $[0,l]$. Thus
$$ (U-F)/B-1.1c^2\ge .34akY^2-\tau eY+.079 e^2.$$
Here $1/B<.015$, and $k/2-.015-1.32(L+1)^2>.34k$ by monotonicity of $(L+1)^2/k$ from 423. For $a\ge.6$, $4\cdot.079\cdot.34ak>\tau^2$ since $(L-.9999)^2/k$ is decreasing. Otherwise $|e|>.4$ and $\tau|Y|<.013$ suffice.

For $Y>0$ put $t=\log(kr)\in(0,L]$, $M_0=t/(1-e^{-t})-1=J/Y$, and
$$ M=M_0-Y[.015+1.32(L-M_0)^2]. $$
Here and in exponentials the exponential base is distinct from the deviation $e$. The result follows if $M>0$ and
$$ M(1+e)-\tau e+.08(1-r)e^2/Y>0\quad(0\le e\le.2). \tag{3}$$
Indeed $0<M_0\le L$ and for negative $e$ the cross term already helps.

We have $M_0\ge t/2$ by convexity of the exponential or the log-mean inequality, and $M_0\ge t-1$. For $t\le.5$ use $Y\le1.3t/k$, $r<.004$ and
$$ (1.3/k)[.015+1.32 L^2+(L-.9999)^2/(.32\cdot.996)]<.5.$$
This proves (3) by completing the square. For $L\ge14$, $t\le.4L$ use $Y\le t\exp(-.6L)$ and the same argument with $4.5L^2\exp(-.6L)<.5$. For $L\ge14$, $t>.4L$ use $Y\le\exp(t-L)$, so $Y(L-M_0)^2\le4/\exp(1)$ and $M>.4L-1-.015-1.32\cdot4/\exp(1)>L/6$. Now $e/(1+e)\le1/6$ suffices.

The [rational certificate](certificate.py) proves (3) on the remaining rectangle $6\le L\le14$, $.5\le t\le L$. On each box use the increasing $M_0$ at the lower endpoint of $t$, and upper endpoints for $Y=(\exp t-1)\exp(-L)$ and $r=\exp(t-L)$ capped at one. Use the upper endpoint of $L$ in the negative terms. The resulting quadratic in $e$ is minimized on $[0,.2]$, which also checks $M>0$ at $e=0$.

## High scalar estimate

Put $x=r/k$, $z=x-1$, $h=ax$, $b_0=(1+L)/k^2<.00004$, and $e=a-1$. By monotonicity on $r>1$, $a\le1.2$ and $c>.7D$ imply $x>.58$. We have
$$ y=L-1+b_0-h(L-1+\log x)-ab_0,\qquad
 e=-\frac{y+L z+\phi(x)}{x(L-1+\log x)+b_0}. $$
The expansion at $k$ is exact:
$$ F+kU=(r-k)(c-D)/L-a(r-l)k\phi(x)/L+.08 B e^2(r-1). $$
It therefore suffices to prove
$$ z y+.99999 f(y)+.99999 h\phi(x)-.08 x e^2\ge0. \tag{4}$$
We record two useful estimates. For $x\le1$, $h>.699$ and if $y\le.4$ then $h>.919$. For $x\ge1$ and $y\le.4$, $h\ge.919/(1+.2\log x)$. They follow from the expression for $y$, $a\le1.2$, $L>6.04$ and $c>.7D$.

If $y\ge.4$, use $|e|\le1$ and the slope $.88$ of $f$. For $x\ge1$ the result follows from $.4(x-1)+.175-.08x>0$. For $x<1$ use $.699\phi(x)+.32x-.225>0$ by minimization at $\exp(-.32/.699)$.

If $.58<x\le1$ and $y<.4$, then
$$ x e^2\le (1.30|z|+.23|y|)^2/x.$$
Indeed $(L+\phi(x)/z)/(L-1+\log x)=1+(\log x)/[z(L-1+\log x)]\le1.30$, by monotonicity of the logarithmic secant and $x>.58$, using continuity at one. If $y\le0$, apply $(u+v)^2\le1.4u^2+3.5v^2$ and $\phi(x)\ge z^2/2$. If $y>0$ the two numerator terms in the expression for $e$ have opposite signs so we can use $x e^2\le(1.30^2 z^2+.23^2 y^2)/x$. The coefficient retained for $y^2$ is above $1.09$. For $z^2$ it exceeds $.25$, using $\phi(x)\ge.54 z^2$ up to $.75$ by the integral remainder, and $\phi(x)\ge.5z^2$ thereafter. This pays for $zy$ strictly unless both vanish.

If $x>1$ and $0\le y<.4$, the same calculation gives $x e^2\le(2\cdot1.2^2 z^2+2\cdot.2^2 y^2)/x$. Use $x\phi(x)/z^2\ge\max(1,\log x)/2$ by Taylor and $(x+1)\log x\ge2(x-1)$. This proves (4).

Finally let $x>1$, $t=-y\in(0,1.2]$. Here
$$ x e^2\le\big[(z+.2\log x)^2+.04 t^2\big]/x,\qquad
 h\ge.99998\min\{1,(5+t)/(5+\log x)\}.$$
The second bound follows by minimizing $(L-1+t)/(L-1+\log x)$ over $L-1\ge5$ and accounting for $b_0$. It suffices to prove
$$ .99995\min\{1,(5+t)/(5+\log x)\}\phi(x)+1.096t^2-zt-.08(z+.2\log x)^2/x>0. \tag{5}$$
For $x\ge6$ the derivative with respect to $x$ of the first term is at least
$$ .99995(5+t)\frac{\log x}{5+\log x}\left(1-\frac1{5+\log x}\right)>.224(5+t). $$
The derivative of the expense $.08(z+.2\log x)^2/x$ is at most $.08(1+.2/x)^2<.09$ by completing a square. Thus (5) increases there since $.224(5+t)>t+.09$.

For $1<x\le6$ the certificate divides (5) by $z^2$ and checks both branches as quadratic functions of $t/z$. On each interval the lower bound for $\phi(x)/z^2$ is at the right endpoint, and the upper bound for $(\log x)/z$ is at the left endpoint. For a box meeting one use the continuous ratio and the fact that both quadratic minima occur below $t/z=1$. The numerical comparisons are exact rational inequalities with logarithms enclosed by the positive series for twice the inverse hyperbolic tangent and exponentials enclosed by Taylor sums with geometric tail bounds. Run `python3 -B certificate.py` here. No Lean verification is claimed.
