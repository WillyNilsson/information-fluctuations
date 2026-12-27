# Small ordinary prices with one multiplier below two

This is a computer-assisted estimate for the unlimited-output problem.
It applies with or without a high on the exceptional row.

## Statement

Let \(d=k+2\), \(1\le k\le422\), and let \(p_i>0\) sum to one on
\(d\) indices. Suppose that \(s_0=\sigma=2-h\), \(0<h\le3/4\), and
that \(s_i=2+x_i>2\) otherwise. Assume
\[
 V=\sum_i p_i s_i\le70,\qquad
 \sum_i p_i[(u_i-1)^2-s_i\varphi(u_i)]\le0
 \quad(u_i\ge0,\ \sum_i p_i u_i=1),
 \qquad \varphi(u)=u\log u-u+1.                         \tag{1}
\]
Assume each ordinary row \(i>0\) owns a contact, meaning an equality
column with an entry above one on that row and a strictly positive
common price \(2(u_j-1)-s_j\log u_j\). Pick a minimum ordinary
multiplier \(s_a=2+x\). Set
\[
 q=p_0/p_a,\qquad M=\{j:j\ne0,a\},\qquad
 L=\sum_{j\in M}p_j/(p_a x_j).
\]

**Theorem.** Suppose a contact on \(a\) has price
\(0<\lambda\le .05\), high \(H\), exceptional entry \(U\), and
\[
 2+x < \frac{(H-U)^2}{H-U-U\log(H/U)}.                     \tag{2}
\]
Suppose also that \(x\le1\) implies \(L>2/5\). Then
\[
 V<\max\{E_k,B_d\},\qquad
 B_d=\frac{d-1-1/(d-1)}{\log(d-1)},
\]
where \(E_k\) is the witness of the [relaxed comparison](../uniform-small/relaxation.md).

In particular consider a maximizing independent basis of \(d\) ordinary
columns, with the multipliers in (1). By the [row comparison](../uniform-input/nonpositive.md)
every ordinary row has a positive-price contact satisfying (2) with that
row as owner. In detail the comparison first gives such a strong high
at some price. If a nonpositive strong high occurs it is on a minimum
ordinary row and fails (2), so a positive one still qualifies.
An exceptional high has positive price since its entry is above one.
If present, the following two-contact estimate gives \(L>1/2\).
In its absence [the extra-column estimate](../uniform-double/double.md)
gives \(L>2/5\) for \(x\le1\). These are the only uses of the extra
column. In particular any repeated owner is allowed. The other price
regime must be checked separately if the only available contacts
satisfying (2) have prices above .05.


### An unrestricted two-contact bound

Here is a short variant of the [two-contact argument](../uniform-input/twolow.md).
If there are positive-price contacts on 0 and \(a\), then \(L>1/2\).
This assertion requires only (1) with \(0<\sigma<2\), \(x_j>0\),
and the two contacts. It needs no upper bound on the prices or \(V\).

Set \(g(u)=(u-1)^2-2\varphi(u)\). For \(r>0,\ 0\le z\le1,\ b>0\),
\[
 g(1+r)+b^3 g(1-z)<\max(1,b)(r-bz)^2 .
\]
For \(b=1\) use \(\varphi(1+r)\ge(1+r)z-e^z+1\) by convexity and
\(\varphi(1-z)>e^z-1-z\) for \(z>0\) by the power series, strict
from degree four on. When \(z=0\) the first inequality is strict.
For the scaling, \(g(1+t)/t^3=2\int_0^1 v(1-v)/(1+tv)\,dv\)
decreases with \(t>-1\), by the integral remainder for \(\varphi\).
Use the continuous extensions at \(0,-1\). If \(b\le1\) apply
the first case at \(r,bz\). If \(b>1\) use \(r/b,z\) and multiply
by \(b^3\).

Suppose \(L\le1/2\) and put \(b=q/(1+xL)\).
The Hessian at the constant column gives \(q\ge h(1/x+L)\) by
testing ordinary displacements \(1/x_j\) and balancing on 0.
Thus \(bx\ge h\). At the ordinary high write \(1+r,1-z\) for
the entries on \(a,0\). By Cauchy and balance the remaining
low entries contribute at most \(-p_a(r-qz)^2/(2L)\) in (1),
using \(\varphi(1-z_j)\ge z_j^2/2\). Multiplying by \(2/p_a\)
and completing the square gives, with \(s=2+x\),
\[
  (x+1/L)(r-bz)^2+q(bx-h)z^2\le s g(1+r)+q\sigma g(1-z).
\]
At the exceptional high with entries \(1-Z,1+R'\) on \(a,0\)
we likewise have
\[
  (x+1/L)(Z-bR')^2+q(bx-h)(R')^2
       \le s g(1-Z)+q\sigma g(1+R').
\]
If \(q\sigma\ge sb^3\), then \(b^2\le\sigma(1+xL)/s<1\).
Since \(g(1-z)<0\) for \(z>0\), the ordinary contact gives
\(x+1/L<s\), impossible. Otherwise apply the scaled bound with
\(1/b\) at the exceptional contact. It requires
\(x+1/L<q\sigma\max(1,1/b)/b^2\).
For \(b\le1\) the right side is below \(s\) by the case assumption.
For \(b>1\) it is \(\sigma(1+xL)/b<s\), again impossible.

## 1. Scalar restrictions

At fixed \(\lambda>0\) write \(H_t=1+r_t>1>U_t=1-z_t\) for the
roots of \(2(u-1)-t\log u=\lambda\) when \(t>0\). At zero use the
limits from the right. The priced objective subtracts
\(\lambda(u-1)\) from the summand of (1). Its values at the high
and low roots are \(-G_t,W_t\) respectively, with
\[
 G_t=r_t(r_t+2-t)-\lambda,\qquad W_t=\lambda+(2-t)z_t-z_t^2,\qquad
 \Delta_t=G_t+W_t.
\]
There is only one entry above one in any positive-price contact by
[the second variation](../uniform-input/exceptional.md). With
\(s=2+x,\ r=r_s,\ z=z_\sigma\), balance and equality give
\[
 r-qz=\sum_{j\in M}(p_j/p_a) z_{s_j},\qquad
 G_s-q W_\sigma=\sum_{j\in M}(p_j/p_a) W_{s_j}.
                                                               \tag{3}
\]
In particular
\[
   G_s/r\le W_\sigma/z.                                       \tag{4}
\]
Here \(W_t/z_t\) decreases with \(t\) and increases in price by
[the quotient estimate](../uniform-low/strict-charge.md).
On \(t\ge2\) the quotient \(G_t/r_t\) increases with \(t\) by
[the ordinary argument](../uniform-ordinary/low.md), and also
increases in price. Indeed \(G_t'=r_t,\ r_t'=1/(2-t/H_t)\)
in the price. With \(t=2+x,\ r=r_t\), the sign in question is that of
\[
 \frac{r(r^2-r+x)}{1+r}+\lambda .
\]
At fixed \(r\), substitute \(\lambda=2r-(2+x)\log(1+r)\).
This expression decreases in \(x\) since \(r/(1+r)<\log(1+r)\).
Its minimum for nonnegative price is at
\(x=2r/\log(1+r)-2>2(\sqrt{1+r}-1)>r-r^2\), proving positivity.

**First bounds.** The [domain test](domain.cpp) verifies by (4)
that \(x<1\). Thus \(L>.4\). By [the zero-price comparison](../uniform-double/double.md)
and the Hessian at the unit column,
\[
       q W_\sigma(0)\le G_s(0),\qquad q\ge h(1/x+L).
\]
In fact \(x>h\). If \(x\le h\), then using the zero-price displacement
bounds of Section 2 of that comparison,
\[
 q\le \frac{G_{2+h}(0)}{W_{2-h}(0)}
 \le \frac{1+h/6}{1-h/6}<1+.4h<q.
\]
For the middle inequality the high displacement is at most
\(h+h^2/6\) and the low deficit is between \(h/2\) and \(h-h^2/6\).
Hence \(G_{2+h}(0)\le(h^3/6)(1+h/6)\) and
\(W_{2-h}(0)\ge(h^3/6)(1-h/6)\).

The test now uses (2) and (4) together to prove \(h<.29\), then (4)
alone to prove \(x<h+.04\), even \(x<h+.036\) for \(h\le.05\).
For (2) the quotient increases in each entry by its
[reciprocal integral](../uniform-input/nonpositive.md). On a box in
\(h,x,\lambda\), use the high at upper \(x,\lambda\), low at lower
\(h,\lambda\) and lower \(x\) on the left. For (4) the lower bound
on the high quotient uses lower \(x,\lambda\) and the upper bound on
the low quotient uses upper \(h,\lambda\). To exclude offsets
\(x\ge h+c\) use the lower \(h\) plus \(c\) in place of lower \(x\).

**The retained rows.** For every \(t\) at a common price,
\(W_t/\Delta_t\) decreases in the multiplier since \(W_t,G_t\)
are positive and their multiplier derivatives are
\(-\varphi(U_t),\varphi(H_t)\). A trial that uses every low except
one and balances by raising the remaining coordinate gives
\[
  p_i\Delta_{s_i}\ge P=\sum_jp_j W_{s_j}
\]
for each index, since the high minimizes the priced value above
one. Hence \(\sum W_{s_i}/\Delta_{s_i}\le1\). At price \(13/32\)
the test **third** checks that the sum of three ratios at
\(2-h,2+h+c,2.53\) exceeds one, with \(c=.036\) for \(h\le.05\)
and \(c=.04\) for \(.05\le h\le.29\). On each interval it evaluates
all three at upper multipliers. Thus every \(y=x_j\) on \(M\)
exceeds .53. Further, (4) applied at any retained contact shows
its price exceeds .38, even 3 when \(y\ge4\). For these two tests
use lower offsets .53 and 4 respectively and the upper \(h=.29\).

At the selected price of \(a\), \(z_j=z_{2+y}\le\lambda/y\) by
the log series. Its tail bound gives
\[
 \lambda\le y z_j \left(1+\frac{(2+y)\lambda}{2y(y-\lambda)}\right)
          <1.25 y z_j
\]
using \(y\ge.53\) and \(\lambda\le.05\). It follows from (3)
that \(r-qz>.32\lambda\). Consequently
\[
 \frac{G_s}r
 \le (1-\theta)\frac{W_\sigma}z+
            \theta\frac{W_{2.53}}{z_{2.53}},
 \qquad 0\le\theta\le .32\lambda/r.                          \tag{5}
\]
Indeed the total weight on \(M\) in the weighted average of the
low quotients exceeds this upper limit on \(\theta\).
Using (5) in place of (4), the test **offset** proves
\[
       x<h+.030,\qquad x<h+.022\quad(h\le.028).             \tag{6}
\]
For each box in \(h,\lambda\), use lower price and upper displacement
for \(\theta\), with the latter obtained at upper \(h+.04,\lambda\).
Both low quotients on the right use upper price and lower
multiplier. The left side uses the same lower corner as for (4).

**Mass bounds.** We have
\[
       1<q<1.4,\qquad q<1.3\quad(h\le.028).                 \tag{7}
\]
If \(x\le h+.20h^2\), the Hessian bound gives
\(q>1/(1+.20h)+.4h>1\). Otherwise
\(\varphi(s/2)>\varphi(\sigma/2)\). Indeed for \(t=h/2\le.15\),
\(v=t+.4t^2\), Taylor's bounds give
\[
 \varphi(1+v)\ge v^2/2-v^3/6>
 t^2/2+t^3/[6(1-t)]\ge\varphi(1-t),
\]
where \(.4>1.06^3/6+1/(6\cdot.85)\).

Now \(\Delta_s>\Delta_\sigma\). To see this use the stationary
root parametrization of [the ordering proof](../uniform-input/exceptional.md).
With multiplier \(w>0\), let
\[
  t=\tfrac12\log(H_w/U_w),\quad
  A=t\coth t-1,\quad D=\log(\sinh t/t).
\]
Then \(\Delta_w=w^2 t A\) and
\(M=\lambda+2\varphi(w/2)=w(A+D)\).
At fixed \(w\) the first expression increases in \(M\).
At fixed \(M\) its logarithmic derivative in \(w\) is
\(1-D/A>0\), since \(tD'=A\) and
\(A'-D'=1/t-t/\sinh^2t>0\). Hence larger \(w\) and larger \(M\)
give the claimed comparison. At \(\lambda\), equality of the
ordinary owner and the trial comparison on 0 yield
\(q\ge\Delta_s/\Delta_\sigma>1\).

For each upper bound use a two-coordinate trial from
[the near-two exclusion](../uniform-cone/smallh.md)
with the following parameters.

| Upper limit on \(h\) | \(c\) in \(x<h+c\) | \(Q\) | \(r_*\) |
| ---: | ---: | ---: | ---: |
| .29 | .040 | 1.4 | .60 |
| .028 | .022 | 1.3 | .35 |

If \(q\ge Q\), take entries \(1+r_*,1-r_*/q\) on \(a,0\)
and units elsewhere. In units of \(p_a\) the left side in (1)
is bounded below by
\[
 r_*^2-(2+h+c)\varphi(1+r_*)
 +\frac{r_*^2}{q}-q(2-h)\varphi(1-r_*/q).
\]
Its minimum over \(q\ge Q\) is at \(Q\) or infinity by the
derivative test of that note. These two values are affine in \(h\)
and strictly positive at each endpoint by **binary**.

## 2. Paying for the two omitted rows

Write \(R=.028\), \(e=x-qh\), \(m=p_0+p_a\). We claim
\[
  0\le\delta=\frac{R(1+q)+e}{L}<.218.                      \tag{8}
\]
For nonnegativity it suffices to show
\(q(h-R)\le x+R\). When \(h\le.16\) use \(x>h\) and \(q<1.4\).
Otherwise the test **nonnegative correction** checks
\[
 (h-R)(r-.32\lambda)<(x+R)z
\]
on \(h\in[.16,.29],\ x-h\in[0,.03],\ \lambda\in[0,.05]\).
It uses upper \(r\) and lower \(z\) by root monotonicity.
The claim follows from (3) and \(r-qz>.32\lambda\).
For the upper bound, when \(h\le R\) the numerator is at most
\(.022+2.3R=.0864\) by (6) and (7). When \(h\ge R\) it is at
most \(.030+2R=.086\). Use \(L>.4\) in both cases.

Assume for contradiction that \(V\ge\max(E_k,B_d)\).
For \(j\in M\) set
\[
 X_j=x_j+R+\delta/x_j,\quad X^+(y)=y+R+.218/y,\quad
 v=\sum_{j\in M}p_j X_j,\quad \pi_j=p_jX_j/v.
\]
Write \(b=E_k-2,\ B=b+R+.04\,\mathbf 1_{k\ge120},\ c=B/k\).
Then \(X_j\le X^+(x_j)\), the total added weight
\(\sum_{j\in M}p_j(X_j-x_j)=R+p_a e\), and hence
\[
               v=V-2+R\ge B.
\]
For \(k\ge120\), the pair checker also verifies \(B_d-E_k>.04\)
using its enclosure of the witness and the explicit \(B_d\) formula.

## 3. Price bounds after removal

At each retained contact price \(l\) write \(s=s_i\) for the owner's
multiplier, and use the roots and priced values at \(l\) throughout.
Set \(Y=H_s-U_s\) and choose \(J,D,d_*\) from the table.

| Price | \(J_t\) | \(D\) | \(d_*\) |
| --- | --- | --- | --- |
| \(.38\le l\le1\) | \(z_t\) | \(Y\) | \(1/2\) |
| \(1\le l\le2.5\) | \(W_t+z_t\) | \(\Delta_s+Y\) | \(1\) |
| \(l\ge2.5\) | \(W_t\) | \(\Delta_s\) | \(1\) |

Either convention is valid at a shared endpoint. Put
\(D_y=(J_2-J_{2+y})/y\).
For \(y>0\) the secants decrease and lie between \(0,d_*\) by
[the ordinary low-price proof](../uniform-ordinary/low.md).
We use the additional scalar bound
\[
  R D_x+.17\max(0,D_{-h}-D_x)\le R d_*+.01 .                \tag{9}
\]
To see why this suffices, note that \(p_0 h<.17\) by (7)
and \(h<.29\). Balance and equality give
\[
\begin{aligned}
 p_i D=\sum_j p_j J_{s_j}
 &=J_2-v\,E_\pi D_y
   +p_a(qhD_{-h}-xD_x)+
         \sum_{j\in M}p_j (X_j-x_j)D_{x_j}\\
 &\le J_2-B\,E_\pi D_y+R D_x+p_0 h(D_{-h}-D_x)\\
 &\le J_2-B\,E_\pi D_y+R d_*+.01.                          \tag{10}
\end{aligned}
\]
Here \(D_{x_j}\le D_x\) because \(x\) is minimal, and the added
weights are nonnegative by (8).

### Checking the secants

Let \(\bar h\) be the upward endpoint for .29 in **secants** of
[domain.cpp](domain.cpp). Use its upward endpoint for .33 as
\(\bar x\) through price 16 and exact .33 above this price. It suffices to prove
\[
   .142 (d_*-D_{\bar x})-
   .17 (d_*-D_{-\bar h}-\varepsilon)<.01,                 \tag{11}
\]
where \(\varepsilon=.002\) in the first panel and zero elsewhere.
Indeed \(x\le\bar x\), and we show
\(D_{-h}\le D_{-\bar h}+\varepsilon\) below. For \(D_{-h}>D_x\)
use (11), and for \(D_{-h}\le D_x\) use \(D_x\le d_*\).

For \(1.7099\le t\le2\), let
\(u=U_t,\ w=-\log u,\ A=t-2u\). This range includes \(2-\bar h\).
The multiplier derivatives satisfy
\[
 z_t''=\frac{uw[2A-tw]}{A^3},\qquad W_t''=\frac{uw^2}{A}.
\]
In the first panel \(.6\le w\le1.5\) by testing the low equation
at those endpoints. Also
\(2A-tw=t(2-w)-4e^{-w}\ge0\) up to \(w=1.45\), and at least
\(-.038\) through \(w=1.5\), by concavity in \(w\) and testing
at \(t=1.7099\). From \(w=1.45\) on, \(A>1.24\) and \(uw<.37\).
It follows that \(z_t''\ge-.01\). Convexity of
\(z_t+.005(t-2)^2\) now gives the secant claim with loss at most
\(.005\bar h<.002\).

In the second panel \(1<w<2.64\). Up to 1.45 the preceding
nonnegative bound suffices. Above it,
\(A^2-t\ge1.24^2-1.7099>-.18\) by monotonicity in \(t\) at
fixed \(w\). Hence \(2A+w(A^2-t)>0\), proving convexity of
\(W_t+z_t\). The function \(W_t\) alone is convex for all these
multipliers, proving the remaining secant claims.

Through price 16 the checker proves (11) on closed intervals in
price, by evaluating secants of \(J_t+d_*t\) after removing terms
constant in \(t\). The three expressions are
\(t/2-u,\ u(t-u-1),\ u(t-u)\). At larger prices
\(D_{-\bar h}\le1\) by \(-\partial_t W_t=\varphi(U_t)\le1\).
Also
\[
 d_*-D_{.33}
 \le\frac{2.33}{.33}e^{-l/2.33}
 \quad(l\ge16).
\]
Indeed
\(d_*-D_{.33}\le 2.33\,U_{2.33}/.33\) and
\(U_t\le e^{-l/t}\). The test verifies
\(.142(2.33/.33)e^{-16/2.33}<.01\).

## 4. Counting the retained contacts

Set \(P_0(y)=B/X^+(y)\). Then
\(E_\pi P_0\le B\sum_{M}p_j/v\le1\).
For a retained pair with offsets \(y,y'\), use the first owner's
price \(l\) and its quantities from Section 3. Define
\[
  \alpha(y)=\begin{cases}.9& y\le2,\\1&y>2,\end{cases}
  \qquad
  F(y,y';l)=2-2\alpha(y)+
    \frac{\alpha(y)^2 X^+(y)}{cD}
       [J_2+R d_*+.01-BD_{y'}]_+ .
\]
For each retained \(i\), put \(w_i=p_iX_i\).
The inequality \(2\alpha w_i\le c+\alpha^2w_i^2/c\)
followed by (10) to bound one factor \(p_i\) gives
\[
     2v\le B+v E_{\pi\otimes\pi} F,
     \qquad E_{\pi\otimes\pi} F\ge1.                          \tag{12}
\]
Here pick a single contact for each retained index.

The [pair test](pairs.py) verifies the strict reverse of (12) by the
[ordinary comparison](../uniform-ordinary/low.md), with the preceding
\(B,X^+\), price bounds and the following coefficients. Write
\(r_*=y/X\) using the relaxed witness multiplier offset \(X\).
Use \(z_0\) from that comparison, including the scale factors at
\(k=150,321\), except put \(z_0=0\) on weak rows (\(y<4\))
for \(k=1,2\). Put \(g=0\) on weak rows and
\[
                g(y)=\gamma G(r_*)+.08R/B
\]
on other rows. Here \(G\) is the piecewise correction of
[the retained comparison](../uniform-low/retained.md), distinct
from the priced high value. Use \(\gamma=.09,.15,.16,.17,.16,.153\)
on consecutive integer intervals cut by \(1,10,25,45,60,150,423\)
including the left endpoint. For arbitrary allowed prices in
the two orientations the test proves
\[
 F(y,y';l)+F(y',y;l')
 <2+g(y)(P_0(y')-1)+g(y')(P_0(y)-1)-2z_0(y)z_0(y').
\]
The right side averages to at most 2 by independence, \(g\ge0\),
and \(E_\pi P_0\le1\). This contradicts (12).

Here are the changes in the justification of the checker.

* In the regular comparisons \(l\ge3\), and \(W_2+R+.01\le l\)
  by \(z_2>.8\). The extra constant has zero price derivative.
  Hence the regular price majorant and ray estimates of Section 3
  of the retained comparison apply unchanged. With
  \(N=yX^+=y^2+Ry+.218\), we have \(2NN''-(N')^2=4(.218)-R^2>0\).
  The function \(P_0\) decreases on \(y\ge.53\), and \(yP_0(y)\)
  is concave since the sign of its second derivative is that of
  \(.218^2-3(.218)y^2-R y^3\). The same regular interpolation
  allowance therefore applies. All regular squares are checked.
* In the weak and mixed comparisons, the price starts at .38.
  For \(y\le4\), \(l+1-V\le\sum p_j W_{s_j}=p_i\Delta_s\le H_s\)
  as in the ordinary comparison. Thus \(H_s-6\log H_s\le71\),
  giving \(H_s<112,\ l<256\). The only price pruning uses (4)
  with the upper price and lower multiplier 1.71 on its right.
  The two occurrences of the high displacement in its left side
  use a lower corner enclosure, and the offset and price in the
  subtractions are taken at their upper endpoints.
  The multiplier interval now starts at a lower enclosure of .53.
  All denominators, secants and pair targets use the monotonicity
  and interpolation of Sections 4.2 and 4.3 of the retained comparison.
  Both adjacent panels are included at their boundaries.

## 5. Arithmetic and reproduction

[domain.cpp](domain.cpp) uses the outward arithmetic of
[interval.hpp](../uniform-small/interval.hpp), with the assumptions
of Section 8 of the [relaxed comparison](../uniform-small/relaxation.md).
Each bisection covers both closed subboxes or stops on an unresolved
box. The native root estimates are proposals. In the displacement
variable \(u\) the high and low equations have residuals
\(2u-t\log(1+u)-l\) and \(-2u-t\log(1-u)-l\).
On the respective increasing rays above
\(\max(0,(t-2)/2)\) and \(\max(0,(2-t)/2)\) the checker demands
opposite residual signs with directed logarithms. A low upper
endpoint of one is allowed by its infinite residual. The zero
displacements at zero price use their exact limits. Both roots
\(H_t,U_t\) increase with \(t\), and \(H_t\) increases while \(U_t\)
decreases with price. Dyadic endpoints are actual inputs and
rational constants are enclosed outward.

The pair test deterministically generates its C++ source from
[low.cpp](../uniform-ordinary/low.cpp) using the displayed changes.
No optimization package is used. Run in this folder with Python 3,
C++17, pkg-config, MPFR and GMP.

~~~sh
sh domain.sh
sh pairs.sh
sh domain.sh --mpfr
sh pairs.sh --mpfr
~~~

Both default tests use MPFR for logarithms and exponentials with
outward binary64 elementary operations. The option uses MPFR for
elementary arithmetic as well. A short repeat can use
`sh pairs.sh --mpfr 1 2 3 49 72 119 120 150 321 422`.
The [default domain log](domain.log) and [pair log](pairs.log)
cover all scalar boxes and all 422 integers. The latter includes
1,011,888 regular rectangles, 19,947 one-sided regular ray intervals,
216,524 mixed boxes including the mixed tails, and 30,742 boxes
with two weak rows. The [MPFR domain check](domain-mpfr.log)
and [MPFR pair check](full-mpfr.log) are separate replays.

This is a written proof with interval computations outside Lean.
