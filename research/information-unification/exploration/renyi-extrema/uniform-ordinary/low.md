# Small contact prices with nonnegative cost penalties

This note is about the stronger unlimited-output problem. Here \(d=k+2\)
is an **input** count. Let \(1\le k\le422\). Use positive probabilities
\(p_i\) and multipliers \(s_i=2+x_i\), with \(x_i\ge0\). Suppose
\[
  \sum_i p_i[(r_i-1)^2-s_i\varphi(r_i)]\le0
   \quad(r_i\ge0,\ \sum_i p_ir_i=1),\qquad
  V=\sum_i p_i s_i\le70.                                    \tag{1}
\]
Suppose every index owns a nonconstant contact in (1), meaning a
column attaining equality with an entry above one on this index.

**Theorem.** If the least contact price is at most \(1/20\), then
\(V<E_k\). The proof gives a strict bound even at \(k=72\), where
\(E_{72}\) is already below the competing constant \(B_{74}\).

In the independent full basis with \(d\) used rare columns and
\(s_i\ge2\), the contacts follow from [the contact test](../uniform-input/contacts.md).
The bound \(V\le70\) holds for a maximizing basis since the \(d\)
columns can be included in the limiting problem with \(d+1\le425\)
symbols, by [the dimension theorem](../uniform/classification.pdf).
The proof in this note does not use stationarity under variation of
the probabilities.

## Two small multipliers

Write \(H_s>1>U_s\) for the roots at price \(\lambda>0\) of
\(2(r-1)-s\log r=\lambda\) when \(s\ge2\). Put \(z_s=1-U_s\),
\(r_s=H_s-1\). The priced objective on one coordinate is
\((r-1)^2-s\varphi(r)-\lambda(r-1)\). Its value on the low
branch is \(W_s=\lambda-(s-2)z_s-z_s^2\), and on the high branch
it is \(-G_s\), where \(G_s=r_s^2-(s-2)r_s-\lambda\). Write
\[
 \Delta_s=W_s+G_s=(H_s-U_s)(H_s+U_s-s).
\]
Every nonconstant contact has just one high and has positive price,
as in [the contact test](../uniform-input/contacts.md). For every \(i\),
\[
  p_i\Delta_{s_i}\ge P(\lambda):=\sum_jp_j W_{s_j}.
  \tag{2}
\]
Indeed use the other lows and balance with a trial high on \(i\),
whose priced value is at least \(-G_{s_i}\). At a contact on \(i\)
there is equality. Moreover \(\sum_j p_j z_{s_j}=p_i(H_{s_i}-U_{s_i})\).
Number the rows from zero in order of increasing multiplier. The
masses are nonincreasing and the prices nondecreasing by
[the ordering property](../uniform-input/exceptional.md#5-ordering-of-the-strong-contacts).
Break ties to put a contact of least price first.

Take this price \(\lambda\le1/20\). Comparing the high of row zero
with all other entries gives
\[
 \frac{G_2}{r_2}
 \le\frac{G_{s_0}}{r_{s_0}}
 =\frac{\sum_{i>0} p_i W_{s_i}}{\sum_{i>0}p_i z_{s_i}}
 \le\frac{W_{s_1}}{z_{s_1}}.                                 \tag{3}
\]
The low quotient decreases in the multiplier as in
[the low-row estimate](../uniform-low/strict-charge.md).
For the high quotient differentiate \(r-(s-2)-\lambda/r\) with
\(r=H-1\). The sign of this derivative in \(s\) is the sign of
\[
 2H[(r+r^2/2)\log H-r^2]+s[r^2-H\log^2 H]>0,
\]
by \(\log H>2(H-1)/(H+1)\) and \(2\sinh(u/2)>u\) at \(u=\log H\).

We use three scalar inequalities, valid up to this price inclusive.
\[
 \frac{G_2}{r_2}>\frac{W_{2+\lambda}}{z_{2+\lambda}},\qquad
 r_2-z_2>.64\lambda,\qquad z_{2+\lambda}^2>2\lambda/3 .       \tag{4}
\]
Here is a rational certificate. At \(t=\sqrt{\lambda}\) take
\[
 X=t+t^2/3+t^3/36-t^4/250,\quad
 Y=t-t^2/3+t^3/32,\quad
 Z=t-5t^2/6+29t^3/72-t^4/10.
\]
Then \(r_2>X,\ z_2<Y,\ z_{2+\lambda}>Z\). For the first test use
the alternating upper bound through degree 14 for \(X-\log(1+X)\).
For the second use the lower bound through degree 8 for
\(-\log(1-Y)-Y\). For the last use the upper bound through degree
12 plus \(Z^{13}/(13(1-Z))\) for \(-\log(1-Z)\).
The script [low.py](low.py) verifies the resulting polynomial signs
and
\[
 XZ(X+Z+t^2)>(X+Z)t^2,\quad X-Y>.64t^2,\quad Z^2>2t^2/3 .
\]
Each polynomial of degree \(n\) is tested by substituting
\(t=(28/125)q/(1+q)\) and multiplying by \((1+q)^n\). All
coefficients are nonnegative and the top one is positive.
All three candidates are in \((0,1)\). These inequalities give (4)
since the two quotients are respectively \(r_2-\lambda/r_2\)
and \(\lambda/z_{2+\lambda}-\lambda-z_{2+\lambda}\).

Hence \(0\le x_0\le x_1<\lambda\) by (3). We also have \(x_i>.4\)
for \(i\ge2\). Indeed, at any fixed price, (2) implies
\[
 \sum_i W_{s_i}/\Delta_{s_i}\le1 .
\]
The ratio decreases in \(s\) as \(\partial_s W_s=-\varphi(U_s)\)
and \(\partial_s\Delta_s=\varphi(H_s)-\varphi(U_s)>0\).
At price \(2/5\) the sum of two such ratios at multiplier 2.05
and one at multiplier 2.4 exceeds 1.01, as [low.py](low.py)
verifies by rational bisection and the logarithm series.

## Cost of the two removed rows

Write \(m=p_0+p_1,\ e=p_0x_0+p_1x_1\) and
\(I=\sum_{i\ge2}p_i/x_i>0\). By (4) and differentiation in price,
\[
 G_2-W_2=\int_0^\lambda(r_2(u)-z_2(u))\,du>.32\lambda^2 .
\]
The two multiplier derivatives are
\(\partial_s G_s=\varphi(H_s)\ge\lambda/2\) by the logarithmic mean
inequality, and
\(-\partial_sW_s=\varphi(U_s)\ge z_s^2/2>\lambda/3\)
for \(2\le s\le 2+\lambda\). On retained rows,
\(W_{2+x}\le\lambda^2/(2x)\) follows by integrating the price
derivative \(z_{2+x}\le\lambda/x\). Consequently
\[
 \begin{split}
 \lambda^2 I/2
 &\ge p_0G_{s_0}-p_1 W_{s_1}\\
 &\ge p_0(G_2-W_2)+(p_0-p_1)W_2+\lambda e/3\\
 &>.16m\lambda^2+\lambda e/3 .
 \end{split}
\]
As \(\lambda\le.05\), we have \(I>.32m+(40/3)e\). With
\(R=1/40\), this proves
\[
  0\le \delta=(Rm+e)/I < .08.                              \tag{5}
\]
The positive correction \(e\) is important here. Dropping the
two rows without paying for it would lose the desired strict bound.

## Counting on the other rows

Assume \(V\ge E_k\). Use \(b=E_k-2,\ B=b+R,\ c=B/k\) and
\(X_i=x_i+C_i,\ C_i=R+\delta/x_i\) for \(i\ge2\).
Then \(\sum_{i\ge2} p_i C_i=R+e\) and
\[
 v=\sum_{i\ge2}p_iX_i=V-2+R\ge B,\qquad
 \pi_i=p_iX_i/v .
\]
At a retained price \(l\), define \(J_s\) and \(D\) by the following
table, with \(s=s_i\) the owner's multiplier and \(Y=H_s-U_s\).

| Range | function \(J_t\) | denominator \(D\) |
|---|---|---|
| \(0<l\le1\) | \(z_t\) | \(Y\) |
| \(1<l\le2.5\) | \(W_t+z_t\) | \(\Delta_s+Y\) |
| \(l>2.5\) | \(W_t\) | \(\Delta_s\) |

All these functions of \(t\ge2\) are decreasing and convex. To see the
curvature, set \(u=U_t,\ w=-\log u,\ D_t=t-2u\). Then
\(W''=uw^2/D_t\) and \(z''=uw(2D_t-tw)/D_t^3\).
For \(w\le1.25\) one has \(2(1-e^{-w})\ge w\) by concavity and
the endpoint value, so \(z''\ge0\). This covers \(l\le1\) by
testing the root at \(w=1.25\). At larger \(w\),
\(D_t^2\ge t\) since \(t\ge2\) and \(e^{-1.25}<.29\), so
\(W''+z''\ge0\). Also \(d_2=-J'_2\le1\) in all cases and
\(d_2\le1/2\) for \(J=z\). Indeed \(-z'_2=uw/(2-2u)\le1/2\).
For \(W+z\) use \(\varphi(u)=1-u-uw\) and split at \(u=1/2\).

Let \(D_y=(J_2-J_{2+y})/y\). These secants decrease from \(d_2\).
On both removed rows they dominate the retained ones. The mean here
includes all rows. Equation (2), balance and (5) imply
\[
 \begin{split}
 p_iD=\mathbb E_p J_{2+x}
 &=J_2-\sum_j p_j x_jD_{x_j}\\
 &\le J_2+R d_2-\sum_{j\ge2}p_j X_j D_{x_j}
 \le J_2+R d_2-B\mathbb E_\pi D_y .
 \end{split}                                               \tag{6}
\]
For the middle inequality, allocate the total correction \(R+e\)
at the retained secants. Its \(R\) portion contributes at most \(R d_2\)
and its \(e\) portion is paid by the two removed rows.

Use \(X^+(x)=x+R+.08/x\) and set
\(K^+=J_2-BD_y+R\) except that \(R/2\) replaces \(R\) at \(l\le1\).
For \(\alpha(x)=.9\) at \(x\le2\) and \(1\) above, write
\[
 F(x,y;l)=2-2\alpha(x)+
 \alpha(x)^2\frac{X^+(x)[K^+]_+}{cD}.
\]
Applying \(2\alpha p_iX_i\le c+\alpha^2 p_i^2X_i^2/c\)
on each retained row and using (6) in its last term gives
\[
  2v\le B+v\mathbb E_{\pi\otimes\pi} F,
  \qquad \mathbb E_{\pi\otimes\pi} F\ge1.                  \tag{7}
\]

## Finite comparison

We use [the retained pair test](../uniform-low/retained.md), with
one fixed shift, and specify the changes so the check can be
reproduced. Write \(P_0(y)=B/X^+(y)\). Then
\(\mathbb E_\pi P_0\le B\sum_{j\ge2}p_j/v\le1\).
Using \(X\) from the [witness equations](../uniform-small/relaxation.md),
take the piecewise corrections as in Section 3 of the retained pair
test, at argument \(r=x/X\), with these coefficients.

* Multiply the tabulated \(z\) by \(1,.85,.65\) respectively for
  \(k<150,\ 150\le k<321,\ k\ge321\). Denote it by \(z_0\).
* Put \(g=0\) on weak rows (\(x<4\)). On regular rows (\(x\ge4\))
  take \(g=\gamma G(r)+.4R/B\), with the same piecewise \(G\) as in
  the retained test. On the consecutive integer intervals cut by
  \(1,10,25,45,60,121,423\), including left endpoints, use
  \(\gamma=.09,.15,.16,.17,.16,.14\) respectively.

The check [low.cpp](low.cpp) proves, on all retained pairs and
independently allowed prices,
\[
 F(x,y;l)+F(y,x;l')<
 2+g(x)(P_0(y)-1)+g(y)(P_0(x)-1)-2z_0(x)z_0(y).
\]
Its right side averages to at most 2, contradicting (7).

Here are the precise domains and verification details.

1. For retained prices the high quotient in (3), with the owner as
   first index, is at most \(W_2/z_2\). The [floor argument](../uniform-cone/smallh.md)
   uses the weaker ceiling \(W_{1.9}/z_{1.9}\) and proves \(l>.25\)
   for \(x\ge.4\), \(l>6.6\) for \(x\ge4\). It uses neither the
   quadratic direction nor a bound on the objective for these floors.
   For weak rows \(l+1-V\le\mathbb E W_s=p_i\Delta_s\le H_s\),
   using \(U_s\le1,\ p_i H_s\le1\). Thus \(H_s-6\log H_s\le71\).
   This gives \(H_s<112,\ l<256\). The check of weak rows starts
   below .4 at the binary64 representation of .399. The only weak
   pruning test uses the high quotient bound at 2, with upper price,
   upper \(x\) and lower \(H\).
2. On two regular intervals use the larger domain \(l,l'\ge3\).
   Sections 3 and 4 of the retained pair proof apply with the
   numerator \(N=xX^+=x^2+Rx+.08\). In particular
   \(2NN''-(N')^2=.32-R^2>0\). The function \(P_0\) decreases
   for \(x\ge.399\) and \(xP_0\) is concave there since the sign
   of its second derivative is that of
   \(.08^2-3(.08)x^2-Rx^3\). The product \(y K^+\) is convex in
   \(y\). Thus the regular corner estimates with the same chord
   allowance prove the entire boxes. The added constant in the
   pressure is always \(R\), covered by \(W_2+R\le l\) for \(l\ge3\).
   The price majorant and ray checks in the retained proof are
   unchanged, using this \(X^+\). No square is skipped.
3. On weak and mixed pairs the checks are as in Section 4.2--4.3
   of that proof. Use the fixed additive term \(R/2\) for the first
   panel and \(R\) on the other panels. The secant of \(W\) is
   increasing in price, and that of \(z\) takes its minimum at one
   of the two price endpoints by [the secant calculation](../uniform-low/compression.md).
   Each denominator is increasing in multiplier and price. The
   regular direction of a mixed pair uses the regular best-price
   bound at the upper weak partner, or .481 on the ray. Both sides
   of each split are checked, including the two possible formulas at
   an endpoint. The intervals in the first table may use either
   formula at a shared endpoint.

The proof uses the directed intervals of
[interval.hpp](../uniform-small/interval.hpp) with the arithmetic
assumptions of Section 8 of the relaxed comparison. With Python 3,
C++17, pkg-config, MPFR and GMP installed, reproduce from this folder
by running

~~~sh
sh ../uniform-cone/replay.sh
sh low.sh
~~~

The first command includes the price-floor certificate. The second
tests the rational signs and all 422 integers. [low.log](low.log)
records the result. The optional command
`sh low.sh --mpfr 1 72 422`
reruns those three integers with MPFR for the elementary operations
too. This is a computer-assisted proof, outside Lean.

