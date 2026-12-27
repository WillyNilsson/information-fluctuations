# One large output in the upper window

Use the notation and scalar estimates of [prices.md](prices.md). Let $d\ge425$ and
$$ \log d-.155\le C\le\log d,\qquad
 C\ge\log d-.139\ \text{if }d\ge500. $$
Suppose the output law at an optimal prior has $d$ positive coordinates and
$$ dq_0\ge1.6,\qquad q_i\le \exp(-C)\quad(1\le i<d). $$
Then $M_2\le 1+BC$. Equality is possible only for the reduced symmetric channel with independent erasure described in prices.md. This holds for any finite number of input rows. In particular it applies when just one output fails to receive a maximizing row and its scaled mass is at least $1.6$. Indeed, an active row attains likelihood at least $\exp C$, so any output where it attains its maximum must have mass at most $\exp(-C)$.

## Bounds on the normalization

Put $w=\sum a_i$, $W=w/k$. Throughout,
$$ a_i\le1.2,\qquad W<1.035,\qquad m>1.58,\qquad \exp(C)/k>.85. $$
Here $D/k=L-1+(1+L)/k^2<L-1+.00004$ and $L>6.04$. Thus $W\le(D/k)/(C-b)<1.035$. For $d\ge500$ use $a_i\le\exp(.139)(L-1+.00004)/(L-1-.139)$. For $425\le d\le500$ use $k/d\le.996$, $1-b>.014$, $\log(d/k)\ge2/d\ge.004$ to get $a_i\le .996\exp(.155)(L-1+.00004)/(L-1-.137)$. To lower-bound $m$ take $C=\log d$ and $q_0=1.6/d$ by monotonicity. The denominator is bounded by $L-1+.026$ since $\log(d/k)\le2/k$ and $1-b=(1+L)/k$. Thus $m\ge1.6\cdot.995(L-1)/(L-1+.026)>1.58$.

## A smaller slope in the high-entry estimate

Both scalar estimates in prices.md also hold for
$$ f_1(y)=\begin{cases}1.1y^2&y\le t,\\ .62y-.62^2/4.4&y>t,\end{cases}\qquad t=.62/2.2. $$
For the low estimate $f_1\le f$ suffices. For the high one it remains to check (4) there with $f_1$ when $y\ge t$. The $y$-dependent part $zy+.99999 f_1(y)$ is increasing there since $x>.58$. For $x\ge1$ use $(x-1)t+.99999\cdot .62^2/4.4-.08x>0$. For $x<1$, $h>.699$, $|a-1|\le.301$, so the lower bound is
$$ (x-1)t+.99999\cdot .62^2/4.4+.698\phi(x)-.08\cdot.301^2 x>0. $$
Its minimum occurs at $x=\exp[-(t-.08\cdot.301^2)/.698]$ and is above $.032$.

## Paying for the common coordinate

We prove (1) of prices.md row by row. Set $v=m(V-1)/k$. If a high entry occurs and $v\le.30$, the Jensen argument with $f_1$ applies. Indeed
$$ (V-1)^2\le .38 B\phi(V), $$
strictly for $V\ne1$. To see this, the ratio of the square to $\phi$ increases by the integral Taylor remainder. At $V=1+.19 k$ the ratio divided by $B$ is bounded above by
$$ \frac{(.19+1/k)L}{(1-1/k^2)(L-2.67)}<.35, $$
since $\log(.19)>-1.67$. If there is no high entry and $V\le1$, use the corresponding argument of prices.md unchanged.

In the remaining cases $V>1$, and every $h_i=a_i r_i/k$ is at most $.79$. Indeed this holds for all the low entries by (2) there and its preceding estimate. If there is a high entry we have $v>.30$, so $\sum h_i=W-v<.735$.

Let $H=\max_i r_i$ where the maximum is over informative coordinates only. The common coordinate satisfies $V\le1/q_0<\exp C$, so $H\ge\exp C$. Put $x=H/k>.85$ and $h=a x$ for the scale at that position. Use the exact identity valid at every entry,
$$ U-F-Bc=U+aBb+(r-1)[P(a)+a(B-1)-ar]. $$
All $r_i>1$ contribute positively since $P>.82k$. At $H$ we have, more precisely,
$$
\begin{aligned}
 (U-F-Bc)/k^2
 &\ge .847(1-1.08/L-h)+.997 h[(1-1/k^2)/L-1/k]\\
 &>.693-.69h.
\end{aligned}
$$
Indeed $x-1/k>.847$, $1-1/(kx)>.997$, and the coefficient of $1/L$ after expansion is negative. Use $L\ge6.04$, $k\ge423$.

All $r_i\le1$ together contribute at least $-.021nB/k^2>-.0035$ in these units. The cost left to pay is
$$ m(V-1)^2/k^2=v^2/m\le(1.035-h)^2/1.58<.693-.69h-.0035. $$
The last inequality follows by checking $h=0,.79$ and convexity. Since $nU=BD$ and $\sum c_i+m\phi(V)=D$, this proves (1) strictly in these remaining cases. The equality statement follows from the sharp scalar contacts in the Jensen case.
