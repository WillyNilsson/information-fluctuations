# Exceptional row and nonpositive prices in the cone

Use the unlimited-output cone in [the quadratic note](../uniform-cone/quadratic.md), with positive input masses and a dual certificate satisfying
\[
 \sum_i p_i[(r_i-1)^2-s_i\varphi(r_i)]\le0
 \quad\text{whenever}\quad \sum_i p_i r_i=1.                 \tag{1}
\]
Ordinary columns are nonconstant columns attaining equality. Assume \(d\ge3\), \(s_0=\sigma=2-h<2\), so \(s_i=2+x_i>2\) on every other index by the second-order condition at one. Call these other indices ordinary rows. At positive entries use the common stationary price \(\lambda=2(r_i-1)-s_i\log r_i\). A **strong high** on row \(i>0\) means \(r_i>s_i/2\), so the second derivative of that summand is positive.

**Theorem.** Suppose a nonzero quadratic direction is active. Every ordinary column with a strong high has strictly positive price. This assertion uses (1) at fixed masses, independently of any maximization over the masses.

**Corollary.** Assume additionally that a globally maximizing law has a basis consisting of \(d\) independent cost vectors with positive scales, one of them quadratic. Then the other \(d-1\) columns each have a positive price and a different ordinary high. In particular row 0 is low in every ordinary column. The necessary mass bound of Section 3 of [the quadratic note](../uniform-cone/quadratic.md) applies to each of these columns.

We first record consequences which also hold without a quadratic direction. Sections 3 and 4 below prove the new sign assertion.

## 1. Branches and a row comparison

Every ordinary row entry is positive by the infinite derivative at zero. There can be at most one coordinate with strictly positive second derivative by the variation which transfers mass between two entries. If there is such an entry, every other positive entry must have strictly negative second derivative.

If \(\lambda>0\), an above-unit entry must have strictly positive second derivative and is unique. All ordinary entries below one are at the unique low roots. When \(0<\sigma<2\), the same holds on row 0 if low. If \(\lambda\le0\), all ordinary entries are at least one, and row 0 is strictly below one by balance. In particular, if some ordinary row is a strong high, the exceptional low at positive \(U\) has \(U<\sigma/2\).

Here are two useful identities. Define
\[
 b(r)=\frac{r+1}{2}\log r-r+1,\qquad
 B(r)=|b(r)|.
\]
The sign of \(b\) is the sign of \(r-1\), by the strict comparison of logarithmic and arithmetic means. At a positive stationary entry,
\[
 (r-1)^2-s\varphi(r)-\frac{\lambda}{2}(r-1)=-s b(r).          \tag{2}
\]
Since the weighted sum on the left vanishes, if \(\sigma\le0\), row 0 has to be zero in every column. In fact a positive exceptional entry below one would make all nonconstant contributions on the right nonpositive, one strictly negative. An exceptional high at positive price would make them all nonnegative, one strictly positive. An exceptional unit entry would force price zero and the whole column constant.

Now suppose the masses also vary and the selected basis consists of \(d\) independent cost vectors, possibly including a single quadratic direction. Write \(a_j\) for the ordinary scales and \(a_*\) for the quadratic scale, zero if absent. Normalize the latter direction by \(v_i=1/(s_i-2)\) when present. Its common balancing price is \(-2\), since \(2(2-s_i)v_i=-2\). The first variation of the masses gives the following equality on every row,
\[
 \sum_j a_j[(r_{ij}-1)^2-\lambda_j(r_{ij}-1)]
       + a_*(2v_i^2+2v_i)=V,\qquad V=\sum_i p_i s_i.        \tag{3}
\]
Indeed use the argument of [the contact test](contacts.md), rebalancing each column by changing one positive entry and any component for the quadratic column. The positive scales are solved anew using the invertible cost matrix. Entries initially zero need not be moved.

**Every ordinary row has at least one strong high.** Otherwise take such a row \(i\) and subtract \(s_i\) times each row's unit cost in (3). At a positive price the ordinary low on \(i\) gives the maximum on \([0,1]\), strictly above the exceptional value when row 0 is low, since the low roots are distinct. If row 0 is high at \(H=1+x\), then \(\lambda>2(x-\log H)\), so
\[
 x^2-s_i\varphi(H)-\lambda x<-x^2+2x-2\log H<0 .
\]
This is also below the ordinary low maximum. At \(\lambda\le0\) an ordinary weak entry on \([1,s_i/2]\) has priced value nonnegative, by concavity from one up to this stationary point. The exceptional low has strictly negative value, since \((r-1)^2-2\varphi(r)<0\) on \(0\le r<1\). On a quadratic column the function \((2-s_i)v^2+2v\) is maximized at \(v_i\). The two equal row sums would therefore be strictly ordered, a contradiction.

Thus \(d-1\) distinct ordinary columns are needed. With an active quadratic in the basis this proves the corollary once the theorem is established. Without one it leaves at most a single extra column.

## 2. A necessary comparison at a nonpositive strong high

For the rest of the proof take \(0<\sigma<2\), which is necessary for an active quadratic by the cubic test. Fix an ordinary strong high with \(s=s_i>2\) and \(\lambda=-c\le0\). Set
\[
 t=s/2>1,\quad u=\sigma/2<1,\quad q_+=\varphi(t),\quad q_-=\varphi(u).
\]
For \(0\le c\le2q_+\), let \(H(c)\ge t\) be the larger root at price \(-c\), and for \(0\le c\le2q_-\), let \(L(c)\le u\) be the smaller root for row 0. The endpoints of the domains follow by testing at \(t,u\). At the supposed contact the inequalities are strict. Put
\[
 D_+(c)=2t b(H(c)),\quad D_-(c)=-2u b(L(c)),
 \qquad G=D_+(0),\quad W=D_-(0).
\]
Both functions are positive. Equation (2) and the absence of subunit ordinary entries imply
\[
 p_i D_+(c)\le p_0 D_-(c).                                  \tag{4}
\]
At price zero we also have
\[
 p_iG\ge p_0 W.                                             \tag{5}
\]
To see this, use row 0 at \(L(0)\), all rows other than \(0,i\) at one, and balance by increasing row \(i\) above one. The minimum of the unpriced ordinary summand above one is \(-G\), giving (5) by (1).

We prove below that \(q_+\ge q_-\) implies
\[
 \frac{D_+(c)}{G}>\frac{D_-(c)}{W}
 \qquad (0<c\le2q_-).                                       \tag{6}
\]
This contradicts (4) and (5). For \(c=0\) balance and (2) require
\[
 \frac G{H(0)-1}=\frac W{1-L(0)}.                            \tag{7}
\]
Below we also show the left side is strictly larger for \(q_+\ge q_-\).

Consequently, even without an active quadratic, a nonpositive strong-high contact at \(0<\sigma<2\) requires \(q_+<q_-\). In particular \(s<2e\), as \(\varphi(u)<1\).

## 3. Comparing equal-cost parameters

In this section let \(t>1>u>0\) satisfy \(\varphi(t)=\varphi(u)=q\). We need three comparisons,
\[
 \frac G{\sqrt{t}}<\frac W{\sqrt{u}},\qquad
 \frac{D_+(2q)}{\sqrt t}>\frac{D_-(2q)}{\sqrt u},\qquad
 \frac{t-1}{1-u}<(t/u)^{1/6}.                              \tag{8}
\]

### The zero-price comparison

For either \(r=H(0)\) or \(r=L(0)\), write \(r=e^{2x}\). The corresponding parameter \(w\) (\(t\) or \(u\)) equals \(e^x E\), where
\[
 E=\frac{\sinh x}{x},\quad a=x\coth x-1,\quad b_0=\log E.
\]
Direct substitution gives
\[
 \varphi(w)=e^x E(a+b_0),\quad
 r+1-2w=2e^x E a,\quad
 \frac{2w B(r)}{\sqrt w\,\varphi(w)^{3/2}}
     =\frac{4|x|a}{(a+b_0)^{3/2}}.
\]
These last two comparisons use functions of \(|x|\). Specifically the ratio \((r+1-2w)/\varphi(w)=2a/(a+b_0)\) is strictly decreasing with \(|x|\), and the last displayed ratio is strictly increasing with \(|x|\). For the first fact let \(x>0\). The derivative ratio
\[
 \frac{a'}{b_0'}=
 \frac{z(\sinh z-z)}{z\sinh z-2(\cosh z-1)},\qquad z=2x,
\]
is strictly decreasing by the ratios \(2n/(2n-2)\) of the positive coefficients of \(z^{2n}\), \(n\ge2\). This follows by cross-multiplying the derivative and pairing unequal indices. Integration against \(b_0'\) gives the same monotonicity of \(a/b_0\), starting at 2. For the other fact, the derivative of \(x a/(a+b_0)^{3/2}\) has sign \((2b_0-a)(a+xa')>0\), using \(x b_0'=a\).

At the same \(|x|\), the first displayed formula for \(\varphi(w)\) is larger on the positive branch. It increases with \(|x|\) on each branch because \(w=\int_0^1 e^{2xv}dv\) is strictly increasing in \(x\). Thus at equal \(q\), the positive branch has smaller \(|x|\). This proves the first inequality of (8) and also
\[
 \frac G{H(0)-1}=H(0)+1-2t>L(0)+1-2u=\frac W{1-L(0)} .
\]
The left side increases with \(t\), since \(r+1-2(r-1)/\log r\) increases on \(r>1\) by strict concavity of \(\int_0^1r^v dv\). Hence (7) is impossible for all \(q_+\ge q_-\).

### The critical-price comparison and the input ratio

Write \(t=e^{v-\gamma},\ u=e^{-v-\gamma}\), where \(v>0\). Equality of their costs is exactly \(\gamma=v\coth v-1\). Put \(S=\sinh v,\ C=\cosh v,\ w=v/S\). At the common endpoint \(c=2q\), the two roots equal \(t,u\). Hence the second comparison in (8) is \(\sqrt t\,b(t)+\sqrt u\,b(u)>0\). Substituting \(t(\log t-1)=u(\log u-1)=-e^{-\gamma}w\) reduces it to the first of
\[
 e^\gamma>\frac{2C-1+w}{3-w}>
 \frac{\cosh(5v/6)}{\cosh(v/6)} .                            \tag{9}
\]
The outer inequality here is exactly the third comparison of (8).

For the first inequality differentiate \(\gamma+\log(3-w)-\log(2C-1+w)\), which starts at zero. After multiplying the derivative by \(S^4(3-w)(2C-1+w)>0\) the result is
\[
 (4-5C)S^3+(2C^2+1)vS^2+(C-4)v^2 S+v^3 .
\]
This odd function is positive. Its term of degree one and three vanishes. For odd \(n\ge5\) its coefficient multiplied by \(8n!\) is
\[
 8\cdot3^n-24-5\cdot4^n+10\cdot2^n
 +2n4^{n-1}+4n2^{n-1}+4n(n-1)2^{n-2}-32n(n-1).
\]
It vanishes at 5 and 7, is 75264 at 9 and is positive for \(n\ge11\) by grouping the terms with the same base.

For the second inequality of (9), cross-multiply and multiply by \(2S\). In the variable \(z=v/6\) the result is
\[
 \sinh(13z)-2\sinh(11z)-3\sinh z-\sinh(7z)-\sinh(5z)
       +12z(\cosh z+\cosh(5z)).
\]
The terms of degrees one and three vanish. For odd \(n\ge5\) use \(13^n>2\cdot11^n+3+7^n+5^n\), true at 5 and then immediate by division by \(13^n\). This proves (9).

## 4. Between the two prices

First keep \(q_+=q_-=q\). Put
\[
 a(c)=\frac{H(c)}{2H(c)-2t},\qquad
 b_1(c)=\frac{L(c)}{2u-2L(c)} .
\]
Thus \(H'=-a,\ L'=b_1\) and
\[
 D_+'=-\frac{H-1+c a}{2},\qquad
 D_-'=-\frac{1-L+c b_1}{2},\qquad
 D_+''=-\frac{c a'}2,\quad D_-''=-\frac{c b_1'}2 .
\]
I claim
\[
 a'/\sqrt t > b_1'/\sqrt u\qquad(0<c<2q).                    \tag{10}
\]
Indeed \(a'=2tH/(2H-2t)^3,\ b_1'=2uL/(2u-2L)^3\). Write \(D(r)=r-1-\log r\), \(K(r)=r[D(r)/(r-1)^2]^{3/2}\). The root equations give
\[
 tD(H/t)=uD(L/u)=q-c/2 .
\]
Hence (10) is equivalent to \(K(H/t)>K(L/u)\). On \(r>1\), \(K\) decreases strictly since
\((4r+2)D(r)-3(r-1)^2>0\). The latter difference starts at zero and has derivative \(2(r-1/r-2\log r)>0\). For \(R>1>r\) with \(D(R)=D(r)\), write \(R=e^v v/\sinh v,\ r=e^{-v} v/\sinh v\), since \(R-r=\log(R/r)\). Then \(K(R)>K(r)\) reduces to
\[
 \sinh v\cosh(v/3)>v\cosh(2v/3).
\]
In the variable \(z=2v/3\), twice this difference is \(\sinh(2z)+\sinh z-3z\cosh z\), positive by the coefficients \(2^{2n+1}+1-3(2n+1)\) after multiplying by \((2n+1)!\). They vanish for \(n=0,1\) and are positive thereafter. Since \(D(H/t)<D(L/u)\), this proves (10).

By the first inequality of (8) and (10), \(D_+/G-D_-/W\) is strictly concave between the endpoints. It vanishes at zero and is positive at \(2q\) by (8). This proves (6) at equal \(q\).

For larger \(t\), hold \(c\) fixed. The negative logarithmic derivative in \(c\) of \(D_+\) is
\[
 -\frac{\partial_c D_+}{D_+}
 =\frac{\varphi(H)}{2 b(H)(2H-2t)}
 =\frac{\varphi(H)}{(2\varphi(H)-c)[H+1-2(H-1)/\log H]}.
\]
It decreases as \(t\) increases, since \(H\) increases on this branch and the last bracket increases. Integrate from 0 to \(c\), taking limits at the endpoint. Thus \(D_+(c)/G\) only increases, proving (6) for the full range claimed.

### The quadratic obstruction

The signed cubic test in [the quadratic note](../uniform-cone/quadratic.md) gives
\[
 \frac{p_i}{p_0}\le \frac{u}{t}
                     \left(\frac{t-1}{1-u}\right)^3 .
\]
If \(q_+\le q_-\), the right side is at most its value at the equal-cost choice \(t_*>1\) with \(\varphi(t_*)=q_-\). The third comparison of (8) makes this strictly less than \(\sqrt{u/t_*}\). But \(G\) increases with \(t\), by the root formula or direct differentiation at the high stationary point. Thus (5) and the first comparison of (8) give \(p_i/p_0\ge W/G>\sqrt{u/t_*}\). This contradiction forces \(q_+>q_-\), whereas (4)–(7) forbid a nonpositive column with a strong ordinary high in precisely that range. The theorem follows.

## 5. Ordering of the strong contacts

Here is a further consequence for \(s_i>2\) ordinary rows. It applies whether or not a quadratic column is active. For two ordinary rows \(i,j\) admitting strong contacts, distinct \(s_i<s_j\) imply \(p_i>p_j\), and every strong contact price on \(i\) is strictly smaller than every such price on \(j\). Equal \(s_i=s_j\) imply equal masses. This also applies when all rows have multipliers at least two by treating them all as ordinary, with the positive-price restriction already proved in [the contact test](contacts.md).

To prove the assertion, at any fixed strong contact price \(\lambda\), put \(H>U\) for the upper and lower roots of \(2(r-1)-s\log r=\lambda\) on an ordinary row. They are distinct for every ordinary index by the strict second-variation test on the other entries at a strong contact. Set
\[
 Y=H-U,\qquad A=H+U-s,\qquad\Delta=YA .
\]
This is the difference of the priced values at \(U,H\), and \(\partial_\lambda\log\Delta=1/A\) by stationarity. Let \(P\) denote the sum of the priced values weighted by the input probabilities after replacing the owner by its lower root. If \(i\) owns the contact, \(P=p_i\Delta_i\). Also \(p_j\Delta_j\ge P\) for every other ordinary index \(j\). Indeed starting from this lower-root vector, balance by raising entry \(j\). At every ratio above \(U_j\) its priced value is at least the one at \(H_j\). This argument works even at a negative price when the lower root itself exceeds one.

Both \(A,\Delta\) increase strictly in \(s\) at fixed price on this domain. Write \(\theta=\tfrac12\log(H/U)>0\) and again put \(a=\theta\coth\theta-1,\ b_0=\log(\sinh\theta/\theta)\). Then
\[
 Y=s\theta,\quad A=sa,\quad
 \lambda+2=s[1+a+b_0-\log(s/2)] .
\]
At fixed price,
\[
 A_s=\frac{a b_0'-a'b_0+a'\log(s/2)}{a'+b_0'}>0
\]
by the decreasing ratio in Section 3 and \(s\ge2\). Also \(Y_s=1+A_s-2U_s>0\), since \(U_s=-U\log U/(s-2U)\le1/2\) for \(U\le1\) and \(U_s\le0\) for \(U\ge1\). The open two-root domain persists between the two multipliers by monotonicity of \(2\varphi(s/2)\).

Now \(\Delta_i/\Delta_j\) is strictly increasing with price if \(s_i<s_j\). At owner \(i\)'s price it is at most \(p_j/p_i\), and at owner \(j\)'s price it is at least \(p_j/p_i\). Distinct multipliers exclude equality of prices because the same lower-root vector, including the exceptional entry, would have to be balanced by adding both \(p_iY_i\) and \(p_jY_j\) separately, forcing \(A_i=A_j\). Here at a strong contact the exceptional entry is the strictly concave low branch if \(\sigma>0\), and zero if \(\sigma\le0\). The mass order follows from comparison at \(j\)'s price, and for equal multipliers the two price comparisons directly force equal masses.

In particular, when \(0<\sigma<2\), the nonpositive strong contacts, if any, can only occur among the smallest ordinary multipliers. If an ordinary index \(i\) lies in this set then the second-order condition at one implies
\[
 \frac{p_i}{p_0}\le\frac{x_i}{h},\qquad
 \frac{p_i}{p_0}>\frac{u}{t}\left(\frac{x_i}{h}\right)^3 .
\]
The second inequality follows from (5), the first and third inequalities in (8) at the matched \(t_*\), and \(t<t_*\). Thus that index alone exceeds the entire cubic budget of the signed null case.

## Scope

All arguments above are analytic. The sign result for an active quadratic does not cover a nonpositive column in which all ordinary entries lie on the weak branch. In the independent full basis case the row comparison exhausts all available columns and rules out that possibility. Without a quadratic, the argument still gives the row comparison and the restriction \(\varphi(s_i/2)<\varphi(\sigma/2)\) for any nonpositive strong high at \(0<\sigma<2\). It does not settle the numerical optimum of the cone.
