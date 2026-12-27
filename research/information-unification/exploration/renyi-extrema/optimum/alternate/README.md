# A dual bound for the two rare outputs in the ternary order-two problem

This is a research proof note and an independent integer certificate. It treats the limiting two-column optimization at classical input and output budgets three and order two. It does not claim a result at other orders or larger alphabets. The argument below states separately which part uses computation.

Run from this folder with Python 3.10 or later.

```sh
python3 compact.py
```

The standard library suffices. My run printed

```
PASS: excess <= 322/1000 for 1/10 <= s <= 4
227820 rectangles evaluated, deepest split at depth 24
```

## Target and one-column benchmark

Write $P(x)=(1+x)\log(1+x)-x$ for $x\ge-1$, with $P(-1)=1$, and $h(x)=x^2-2P(x)$. The symbols $x,y$ denote **deviations** of likelihood ratios from one. Suppose an arbitrary distribution of pairs satisfies
$$
 E x=E y=0,\qquad sP(x)+SP(y)=1,\qquad 0<s\le S.
$$
The second equality holds pointwise on the support. Put $c=sP(x)$ and $1-c=SP(y)$. The target is to bound $E[s h(x)+S h(y)]$. This is the excess over 2 in the linear coefficient. Necessarily $s+S\ge1$ because at some point $x+y\le0$, and there both deviations lie in $[-1,1]$ so both costs are at most 1.

For every $X>0$ set $s=1/P(X)$ and
$$
 F(s)=\max_{-1\le l\le0}\frac{s[Xh(l)-l h(X)]}{X-l},\qquad F_*=\sup_{s>0}F(s).
$$
The one-column maximizer $l$ lies strictly inside $(-1,0)$. Indeed $h'(l)(X-l)+h(l)-h(X)$ is strictly decreasing from positive infinity to a negative number. At that root put $\lambda=h'(l)$. Then $s(h(x)-\lambda x)\le F(s)$ for $-1\le x\le X$, by concavity on the negative part, convexity on the positive part, and equality at $l,X$. For the compact certificate we only need $F_*>0.322$, which follows already from $X=13,l=-1$, giving $13/P(13)-2(1+13/P(13))/14>0.3224$. For example, $\log14<2.6391$ suffices for the weaker strict bound $>0.322$.

## Elementary remainder

For $z=\log(1+y)$ put $J=(2/3)yP(y)-h(y)-\kappa P(y)^2$. We have $J(0)=J'(0)=0$ and
$$
 J''(y)=(4/3-2\kappa)(z-1+e^{-z})-2\kappa z^2.
$$
For $y\le0$ choose $\kappa=2/9$ and use $e^{-z}\ge1-z+z^2/2$. For $0\le y\le2.6$ choose $\kappa=1/6$. Indeed $(z-1+e^{-z})/z^2=\int_0^1(1-u)e^{-zu}\,du$ is decreasing and exceeds $1/3$ at $z=\log 3.6$. Thus $J\ge0$ on both ranges, including $-1$ by continuity. Since $S\ge1/2$ and $P(2.6)>2$, this covers every possible $y$.

The increasing function $g(1+y)=y^2/P(y)$ satisfies $g(1)=2$ and $g(3.6)<1.86^2$. The increase follows by integrating the Taylor remainder $P(y)/y^2=\int_0^1(1-u)/(1+uy)\,du$. Hence $|y|\le u\sqrt{1-c}$ times $\sqrt2$ on the negative branch or $1.86$ on the positive branch, where $u=1/\sqrt S$.

## Exact inequality verified by compact.py

For $1/10\le s\le4$, let $P(X)=1/s$ with $X>0$. This implies $3/4\le X\le9$. All possible deviations satisfy $-1\le x\le X$. Choose multipliers
$$
 \lambda_1=X-2.3P(X)/X+0.08/S,\qquad
 \lambda_2=(2/3)(1-0.11)/S .
$$
Subtract $s\lambda_1 x+S\lambda_2 y$ inside the expectation. This has zero mean. The first-column residual is $B_0-0.08sx u^2$, where
$$
 B_0=s h(x)-sXx+2.3x/X
     =2.3x/X-2c-sx(X-x).
$$
The second-column residual is at most $(2/3)(0.11-c)y-\kappa(1-c)^2u^2$ by the elementary remainder. Thus the sum is at most $B_0+Au-Bu^2$. For $y\ge0$ use
$$
 A=1.24(0.11-c)_+\sqrt{1-c},\qquad
 B=(1-c)^2/6+0.08sx.
$$
For $y\le0$ use
$$
 A=0.943(c-0.11)_+\sqrt{1-c},\qquad
 B=2(1-c)^2/9+0.08sx,
$$
where $0.943>2\sqrt2/3$. The code proves for both branches
$$
 B_0+\max_{0\le u\le\sqrt C}(Au-Bu^2)\le322/1000,
 \qquad C=\min\{P(X),2,P(X)/(P(X)-1)\},
$$
where the last entry in the minimum is ignored if $P(X)\le1$. This upper limit follows from $S\ge\max(s,1-s)$.

### Why the integer enclosures are rigorous

* All fixed-point numbers use denominator $D=2^{32}$. Python integer floor division gives the directed lower product or quotient even for negative values. Negating the floor at the negative numerator gives the corresponding upper operation. All denominators in the interval dispatch are positive.
* For an integer argument $n=D(1+x)>0$, normalize $n/D$ to $2^k m$ with $1\le m<2$, $-32\le k\le3$. Downward rounding of $m$ to a multiple of $1/D$ changes its logarithm by less than $1/D$. For $1\le v/D\le2$, write $a=(v-D)/(v+D)\le1/3$. Then $\log(v/D)=2\sum_{j\,\mathrm{odd}}a^j/j$. The sum through 39 loses less than $21/D^2$ because the 20 floors each lose less than $1/D^2$ and the remaining tail is at most $2(1/3)^{41}/(41(1-1/9))<1/D^2$. Thus the signed linear combination for $\log m+k\log 2$ before final division by $D$ has absolute error below $1/D+693/D^2$. Its possible overestimate is below $693/D^2$ because rounding the mantissa can only lower the true log. Subtracting one unit from the final floor and adding six units encloses the truth. The exceptional $n=0$ uses $P(-1)=1$.
* Rectangles have $X\in[a,b]$ and $x\in[l,r]$, split at $x=0$. The program clips $r$ at $b$ and uses the monotone costs on each branch. Let $p\le P(X)\le q$, $g\le P(x)\le h$, $c_-\le c\le c_+$. Empty rectangles outside $x\le X$, $1/4\le P(X)\le10$ or $c\le1$ are discarded. Since $p/(p-1)$ decreases above 1, replacing $P(X)$ there by the lower bound is safe. For $l\ge0$ the base is bounded above by $2.3r/a-2c_- -l(a-r)_+/q$. For $r\le0$ use $\min(0,l^2-2g)/q-b l/p+2.3r/b$, using $h(x)\le0$ for $x\le0$. A lower bound on $sx$ is $l/q$ for nonnegative $l$ and $l/p$ otherwise.
* $A$ is rounded up and $B$ down, including the sign of the $sx$ term. For $A\ge0$, the quadratic maximum is $A^2/(4B)$ if $B>0$ and $A^2\le4B^2C$. Otherwise use $A\sqrt C-BC$. Integer square root plus one gives an upper enclosure and the comparison of the critical point uses exact cross multiplication. A negative $B$ causes no exception.
* Every unresolved box is split into two closed boxes meeting at their common midpoint. Exhausting the stack proves the bound over the continuum. An unresolved box at the depth guard raises an error and cannot print PASS. There is no sampling or floating-point arithmetic.

## Analytic tails, separate from the certificate

For $s\ge4$ also $S\ge4$. For either weight $w\in\{s,S\}$ subtract the linear term $x/2$ from $w h(x)$, with the appropriate deviation. For $x\ge0$ convexity gives an upper bound by endpoint values at zero and at $P(X)=1/w$. Since $X<0.8$ and $g(1+X)\le2+2X/3$ by its tangent, the latter endpoint is at most $X/6$. On $x=-z\le0$, $h(-z)\le-z^3/3$ by the log series. Maximizing $z/2-wz^3/3$ gives $1/(3\sqrt{2w})$. Thus both coordinates together cost less than $0.268$.

For $s\le1/10$ let $L=1+l$ from the one-column optimum above and put $c_*=sP(l)$. Use $\lambda_1=\lambda+0.8/S$ and $\lambda_2=(2/3)(1-c_*)/S$. We have $S\ge0.9$, $X>7$, $c_*\le0.1$, $g(1+y)\le g(3)<3.1$ since $P(2)>1/0.9$. Also $L<0.08$ since
$$
 \lambda = (h(X)-h(l))/(X-l) \ge h(X)/(1+X)\ge h(7)/8 > h'(-0.92).
$$
Here $h(X)/(1+X)$ is increasing by convexity and $h'$ decreases on the negative branch.

When $x\le0$, write $r=1+x$ and $D_1=F(s)-s(h(x)-\lambda x)$. Then $(c-c_*)^2\le1.2sD_1$. For $r\ge L$,
$$
 D_1/s=2\int_L^r(r-z)(1-z)/z\,dz
 \ge(r-L)\int_L^r(1-z)/z\,dz .
$$
The inequality uses two decreasing factors. Cauchy–Schwarz and $(\log z)^2\le(1-z)^2/z\le(1-z)/z$ yield the assertion. For $r<L$, $D_1/s\ge(1-L)(L-r)^2/L$, and the average of $-\log z$ over $[r,L]$ is at most $1-\log L$. The resulting ratio is bounded by $L(1-\log L)^2/(1-L)<1.2$ for $L\le0.08$. Apply the elementary remainder and maximize a quadratic in $\sqrt{D_1}$. The sum of both adjusted residuals is at most
$$
 F(s)+\big(0.8s+1.2s\cdot3.1/9-0.9^2/6\big)/S < F(s).
$$

When $x\ge0$, $A(c)=s(h(x)-\lambda x)$ is convex in $c$ since $x/\log(1+x)$ increases and the positive inverse of $P$ is concave. We have $A(0)=0$, $A(1)=F(s)$. Write $M=sX^2\ge5$, and at $c=0.4$ put $\theta=x/X\in[0.4,\sqrt{0.4}]$ by convexity of $P$ and monotonicity of $g$. Then
$$
 A(0.4)=-M\theta(1-\theta)-0.8+(2+F(s))\theta<0 .
$$
Indeed $F(s)\le s h(X)/(1+X)\le1$ from the chord formula and tangent bound on $g$. For $c\le0.4$ the first adjusted residual is nonpositive. For $y\le0$ the second is at most $c^2/(1-c)\le0.267$ by maximizing the same quadratic with $\kappa=2/9$. For $y\ge0$ it is nonpositive unless $c<c_*\le0.1$. Then it is at most $(2/3)^2\cdot0.1^2\cdot3.1/(4\cdot0.9^2/6)<0.026$.

Finally for $c\ge0.4$, the chord from $0.4$ to $1$ yields $A(c)\le F(s)-B(1-c)$ with $B\ge(0.232M-0.465)/0.6$. The second adjusted residual is at most $(2\sqrt2/3)\sqrt{(1-c)/S}$. The remaining shift subtracts at least $0.8s\cdot0.4X/S$. This covers the mixed term by Young's inequality because
$$
 B\cdot0.8s\cdot0.4X
 \ge (0.232-0.465/5)(0.8\cdot0.4/0.6) M^2/X > 2/9 .
$$
Here $M^2/X\ge1/0.55^2$ since $P(X)\le0.55 X^{3/2}$ for $X\ge7$. To see this, check $X=7$ and then use that $\log(1+X)/\sqrt X$ decreases there and is below $0.825$. These estimates give the two-column upper bound $F_*$ in every regime. They leave the passage from channels to the limiting problem and attainment of the asymptotic coefficient to a separate argument.
