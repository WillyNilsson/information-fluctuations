# Two multipliers close to reflection about two

Use the notation and hypotheses of [the small-price note](smallprice.md)
through (1), including \(d=k+2,\ 1\le k\le422,\ V\le70\) and a
positive-price contact at each ordinary row. Write
\(s_0=2-h,\ s_i=2+x_i\) for \(i>0\), \(x=x_a=\min_{i>0}x_i\),
\(q=p_0/p_a,\ M=\{j:j\ne0,a\}\).

**Theorem.** Suppose
\[
  0<h\le .75,\qquad 0<x\le h+.04,\qquad
  L=\sum_{j\in M}p_j/(p_a x_j)>1/2.
\]
Then \(V<\max(E_k,B_d)\) with the constants in the small-price note.

This holds at arbitrary positive owner prices and does not require
the additional row comparison (2) of that note. On a full independent
basis at a maximizer, the [reciprocal-mass lemma](half.md) supplies
the hypothesis on \(L\) since \(x<1\). This covers both an exceptional
owner and an extra ordinary column. In particular a competitive
such basis would have \(x>h+.04\).

**Corollary for low prices.** On a full independent basis at a
maximizer the same exclusion holds if a minimum ordinary owner has
a positive price \(\lambda\le .05\) and satisfies (2) of the
small-price note. Indeed its **offset below 1** test first shows
\(x<1\). Hence \(L>1/2\) by [the reciprocal-mass lemma](half.md)
and \(x>h\) by the Hessian and zero-price test below. Then
**h below .29** and the two **coarse offset** tests in
[domain.cpp](domain.cpp) give \(x<h+.04\). No refined offset
test or separate small-price pair run is needed for this corollary.
Moreover once \(x>h+.04\) is known, an ordinary owner with
offset \(y\ge x\) cannot have a positive price \(\le .05\)
satisfying the same strict row comparison. The first scalar test
still implies \(y<1\), and the other three use just \(y>h\),
the high to low quotient bound and that comparison.

## 1. Scalar restrictions

Keep the root notation \(H_t=1+r_t,\ U_t=1-z_t\) and the values
\(-G_t,W_t,\Delta_t=G_t+W_t\) of the small-price note. Write
\(x_*=h+.04\). The Hessian and zero-price test give
\[
     h(1/x+1/2)<q\le G_{2+x}(0)/W_{2-h}(0).
\]
In particular \(x>h\) by the same zero-price displacement bounds
as in Section 1 of that note. For \(h\in[.58,.75]\),
[window.cpp](window.cpp) excludes the remaining interval by
\[
       W_{2-h}(0)h(1/x_*+1/2)>G_{2+x_*}(0).
\]
On a box in \(h\) use the low value at the lower \(h\) and high
value at the upper \(x_*\), by monotonicity.

For smaller \(h\) use these constants on three closed intervals.
Here \(F\) bounds the retained offsets from below and \(m\) bounds
their prices from below. \(R,C\) are the shift and correction ceiling,
\(e_0,e_1\) the allowances at regular and weak owners, \(A\) an
upper bound on \(p_0h\), and \(l_0\) a common trial price.

| Group | \(h\) | \(R\) | \(C\) | \(F\) | \(m\) | \(e_0\) | \(e_1\) | \(A\) | \(l_0\) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A | \([0,.29]\) | .035 | .248 | .525 | .400 | .005 | .005 | .154 | \(13/32\) |
| B | \([.29,.45]\) | .040 | .230 | .600 | .400 | .012 | .021 | .226 | \(5/16\) |
| C | \([.45,.58]\) | .042 | .140 | .700 | .350 | .020 | .040 | .277 | \(3/16\) |

### Retained offsets and prices

At a common price the sum of \(W_{s_i}/\Delta_{s_i}\) is at most
one, by the balanced trial of Section 1 of the small-price note.
Each ratio decreases with the multiplier. At \(l_0\), **third row**
checks that the sum of three ratios at \(2-h,2+x_*,2+F\) exceeds
one. Thus every retained offset \(y=x_j\) exceeds \(F\).

At the owner's price \(l\) the same note gives
\[
             G_{2+y}/r_{2+y}\le W_{2-h}/z_{2-h}.               \tag{1}
\]
The two sides increase with price. The left increases with \(y\),
the right with \(h\). **floor_test** therefore checks \(l>.4\)
for \(y\ge1\) and \(l>6\) for regular owners \(y\ge4\), using
\(h=.58\). It also checks \(l>m\) for all retained offsets in
group A. In groups B and C for \(F\le y\le1\) the test
**third row and price** covers the boxes in \(h,y,0\le l\le m\).
Each box either violates (1) or has three ratios summing to
more than one at \(l_0\), now at \(2-h,2+x_*,2+y\).
The ratio tests use upper multipliers throughout. Inequality
(1) uses lower endpoints on the left and upper \(h,l\) on the
right. This proves \(l>m\) on all retained rows.

## 2. Bounding the correction

Put \(e=x-qh\). We prove
\[
  0\le \delta=\frac{R(1+q)+e}{L}<C,\qquad p_0h<A.           \tag{2}
\]

First, \(q(h-R)\le x+R\). When \(h>R\) it suffices to check
\[
       (h-R) G_{2+u}(0)<(u+R)W_{2-h}(0)                     \tag{3}
\]
at an upper bound \(u\) on \(x\). Indeed \(G_{2+x}(0)/(x+R)\)
increases in \(x\). With \(H=H_{2+x}(0)>1\), the numerator of
its derivative is
\((H-1)^2-2\varphi(H)+R\varphi(H)>0\).
For groups B and C, **mass and correction** checks (3) at \(u=x_*\).

In group A, \(1<q<1.4\) by the **mass bounds** in Section 1 of
the small-price note. The lower bound there uses only \(L>.4\)
and a positive contact on \(a\). The binary trial proving the
upper bound works with the non-strict \(x\le h+.04\) because
the lower estimate at \(x=h+.04\) is itself strictly positive.
It is repeated here. Thus \((qh-x)/(1+q)<R\) for \(h\le.16\)
or \(x\ge1.112h\), since
\[
           \max\{.16(.4),.29(1.4-1.112)\}<2.4R .
\]
For \(h\in[.16,.29]\) and smaller \(x\), **A correction** checks
(3) with \(u=1.112h\).

The upper bound on \(\delta\) in group A follows from \(e<.04\)
and \(2(2.4R+.04)=C\). In groups B and C we have \(h>R\), so
\[
   R(1+q)+e
     < R+x_*-(h-R)h(1/x_*+1/2)< C/2.
\]
The first inequality uses the Hessian bound and monotonicity in
\(x\), and the second is in **mass and correction**.

Finally the total probability is at least \(p_a(1+q+FL)\), so
\(p_0h<hQ/(1+Q+F/2)<A\) for \(Q=1.4\) in group A and
\(Q=G_{2+x_*}(0)/W_{2-h}(0)\) otherwise. The last test uses
the upper endpoint of \(Q\), with the same root monotonicity
as before.

## 3. Effect on the retained contacts

Assume \(V\ge\max(E_k,B_d)\) and set
\[
  X_j=x_j+R+\delta/x_j,\quad X^+(y)=y+R+C/y,\quad
  v=\sum_{j\in M}p_j X_j,\quad\pi_j=p_j X_j/v,\quad
  B=E_k-2+R+.04\,\mathbf1_{k\ge120},\quad c=B/k .
\]
Then \(\sum_{M}p_j(X_j-x_j)=R+p_a e\) and \(v=V-2+R\ge B\).
The comparison \(B_d-E_k>.04\) for \(k\ge120\) is rechecked in
each pair run.

Use the table of \(J_t,D,d_*\) in Section 3 of the small-price
note at the retained owner's price \(l\), extending its first
panel down to \(m\). The [secant bounds](../uniform-ordinary/low.md)
for \(D_y=(J_2-J_{2+y})/y\), \(y>0\), apply on \(0<l\le1\)
in this first panel. In particular these secants are nonnegative,
decrease in \(y\), and are bounded above by \(d_*\).

Use \(e_i^*=e_0\) for a regular owner and \(e_i^*=e_1\) for a
weak owner. The first inequality of (10) of the small-price
note and our new bound give
\[
 \begin{split}
 p_i D
 &\le J_2-B\mathbb E_\pi D_y+R D_x+p_0 h(D_{-h}-D_x)\\
 &\le J_2-B\mathbb E_\pi D_y+R d_*+e_i^* .                  \tag{4}
 \end{split}
\]
For the last inequality we can assume \(D_{-h}>D_x\), since
otherwise the result follows at once. Let \(\bar x\) be the
upward enclosure of the upper endpoint of \(x_*\) on the group.
By (2) and \(A>R\), it suffices that
\[
       (A-R)(d_*-D_{\bar x})-A(d_*-D_{-h})<e_i^*.            \tag{5}
\]

### Checking (5)

Up to terms independent of \(t\), the three formulas for \(J_t+d_*t\)
are \(t/2-U_t,\ U_t(t-U_t-1),\ U_t(t-U_t)\) in order of increasing
price. Their secants from 2 to \(2+y\) equal \(d_*-D_y\).
In groups B and C both secants in (5) are tested directly on
closed boxes in \(h,l\). In group A the denominator at \(y=-h\)
approaches zero. Here use the bound in Section 3 of the small-price
note at its upward enclosure \(\bar h\) of .29, namely
\(D_{-h}\le D_{-\bar h}+.002\) in the first panel and
\(D_{-h}\le D_{-\bar h}\) elsewhere. This is valid since
\(m=.4\) in group A.

**pressureChecks** tests (5) through price 6 with \(e_1\) and
on \([6,16]\) with \(e_0\le e_1\). This suffices since every regular
price exceeds 6. Above 16, \(D_{-h}\le1\) by
\(-\partial_t W_t=\varphi(U_t)\le1\). The check is therefore
\[
   (A-R)\frac{2+\bar x}{\bar x}\exp(-16/(2+\bar x))< e_0 ,
\]
using \(U_t\le\exp(-l/t)\) as in the small-price note.

## 4. Counting and reproduction

Apply Section 4 of the small-price note using our \(R,B,c,X^+\)
and \(P_0(y)=B/X^+(y)\). In its directed pair function replace
the additive .01 in the bracket by \(e_i^*\). Equation (4) gives
the same lower bound of one on the mean of that function. The
strict upper comparison uses exactly the same \(g\) and \(z_0\)
formulas, except that \(z_0\) on weak rows is set to zero for
\(1\le k\le4\).

[windows.py](windows.py) generates the three pair tests from
[pairs.py](pairs.py). The regular price numerator uses the constant
\(R+e_0\) on the enlarged domain \(l\ge3\), where \(W_2+R+e_0\le l\)
since \(R+e_0\le.062<.8^2\). The inequality (4) with that constant
is needed only at actual regular contacts with \(l>6\). The pair
test checks the resulting function on the enlarged domain. For
\(N=yX^+(y)\) we have \(2NN''-(N')^2=4C-R^2>0\). Moreover \(F^2>C\),
so \(P_0\) decreases and \(yP_0(y)\) is concave on \(y\ge F\).
This gives the same interpolation and ray bounds. The weak rows
start at a lower enclosure of \(F\), prices at a lower enclosure of
\(m\), and (1) is tested with the group's upper \(h\) on the right.
The upper price 256 follows from \(V\le70\) exactly as before.
Thus the verified strict pair comparison contradicts the mean bound.

Use the arithmetic assumptions and requirements of Section 5 of
the small-price note. From this folder run

~~~sh
sh half.sh
sh domain.sh
sh window.sh
sh windows.sh
~~~

The first command supplies the reciprocal-mass input on a full
basis. The second includes the curvature bounds used in group A.
The [scalar log](window.log) and [pair log](windows.log) cover
the three groups and each integer \(1\le k\le422\). The pair
run includes 2,938,066 regular rectangles, 59,868 one-sided
regular ray intervals, 685,974 mixed boxes including the mixed
tails, and 62,466 boxes with two weak rows.

The optional replays use MPFR for elementary interval arithmetic
in addition to logarithms and exponentials.

~~~sh
sh domain.sh --mpfr
sh window.sh --mpfr
sh windows.sh --mpfr
~~~

The [MPFR scalar replay](window-mpfr.log) and
[MPFR pair replay](windows-mpfr.log) passed. The two pair runs
have the same totals for all 1,266 group and dimension choices.
Some final printed margin bounds differ in their last digits.

This is a computer-assisted proof outside Lean.
