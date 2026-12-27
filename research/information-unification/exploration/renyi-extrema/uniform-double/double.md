# The cost of the extra ordinary column

Consider the full ordinary basis of the [contact problem](../uniform-input/contacts.md) at a maximizer, with \(d\ge3\) positive input masses, \(d\) independent cost vectors of positive scales, and no selected quadratic direction. Suppose the exceptional row has multiplier \(s_0=\sigma=2-h<2\). Put \(s_j=2+x_j\) on all other rows, and let \(a\) minimize the positive \(x_j\). Define
\[
 x=x_a,\qquad q=p_0/p_a,\qquad
 L=\sum_{j\ne0,a}\frac{p_j}{p_a x_j}.
\]

**Proposition.** Suppose \(x\le1\). If the exceptional row has no entry above one, then
\[
                       L>2/5.                                      \tag{1}
\]
Two distinct positive-price columns owned by \(a\) would already imply \(L>1/2\). The proof of (1) uses a small exact polynomial test and a two-dimensional interval test. It does not by itself exclude an exceptional multiplier.

The basic dual condition, at fixed input masses, is
\[
 \sum_i p_i[(R_i-1)^2-s_i\varphi(R_i)]\le0,\qquad
 \sum_i p_i R_i=1,\quad R_i\ge0,\quad
 \varphi(R)=R\log R-R+1.                                      \tag{2}
\]
Use the [exceptional-row identities](../uniform-input/exceptional.md) and [nonpositive-price theorem](../uniform-input/nonpositive.md). Every ordinary row owns a positive-price strong high. At a positive entry the common stationary price is
\(\lambda=2(R_i-1)-s_i\log R_i\).
There is just one extra column. It is either nonpositive in price, or it gives an ordinary owner a second positive price. In the first case, if an ordinary entry is strong, its owner minimizes the ordinary multiplier. In the second case, the two prices must be distinct by independence and uniqueness of the prescribed roots.

## 1. A comparison with matched parameters

Set \(t=1+x/2\), \(u=1-h/2\). At \(\lambda\ge0\), write \(H=1+r>t\) for the strong root on \(a\), and, for \(0<h<2\), \(U=1-z<u\) for the lower root on row 0. Denote the zero-price values of \(r,z\) by \(r_0,z_0\). Put
\[
 G_0(x)=r_0(r_0-x),\qquad W_0(h)=z_0(h-z_0).
\]
These are the negative unpriced value at the high and the unpriced value at the exceptional low. We have
\[
           q\ge h(1/x+L),\qquad q W_0(h)\le G_0(x).             \tag{3}
\]
The first inequality is the Hessian test at one in (2), using ordinary displacements \(1/x_j\) and balancing on row 0. For the second, use the zero-price exceptional low, unit entries except on \(a\), and balance by increasing the latter. The ordinary unpriced value on \([1,\infty)\) has minimum \(-G_0(x)\). This argument also excludes \(\sigma\le0\) by using exceptional entry zero, giving \(q(1-\sigma)\le G_0(x)\), whereas \(q\ge2\) and \(G_0(x)\le G_0(1)<1\). Here \(G_0\) increases by differentiation at the stationary high, and \(r_0(1)<1.145\) by substitution. All entries now have to be positive by the infinite derivative at zero.

Choose \(u_*\in(0,1)\) by \(\varphi(u_*)=\varphi(t)\) and put \(h_*=2(1-u_*)\). A star denotes evaluation at that exceptional parameter. The matched comparisons of [Sections 3 and 4 of the exceptional-row note](../uniform-input/exceptional.md) give
\[
  \frac{r_0}{z_{0,*}}<\frac{G_0(x)}{W_0(h_*)}<
    \rho:=\sqrt{t/u_*},\qquad
  \beta_H-\rho\beta_{0,*}>\frac12,                             \tag{4}
\]
where
\[
 \beta_H=\frac{H}{2(H-t)}=\frac{dr}{d\lambda},\qquad
 \beta_0=\frac{U}{2(u-U)}=\frac{dz}{d\lambda}.
\]
In the curvature comparison the matched branches extend to all \(\lambda>-2\varphi(t)\). In detail, the difference decreases in \(\lambda\) by the proof of (10) of that note. Its comparison of \(K(R)=R[(R-1-\log R)/(R-1)^2]^{3/2}\) only uses \(t D(H/t)=u_* D(U_*/u_*)=\varphi(t)+\lambda/2>0\), where \(D(R)=R-1-\log R\). Thus the same derivative sign holds also at positive prices. The limit at infinity is \(1/2\).

We need the stronger estimate
\[
     \beta_H-\rho\beta_{0,*}>2/3\qquad(-2\varphi(t)<\lambda\le0).      \tag{5}
\]
By monotonicity check zero price. For \(R>1>y>0\),
\[
 \frac R{R-1}\ge\frac1{\sqrt{2D(R)}}+\frac23,\qquad
 \frac y{1-y}\le\frac1{\sqrt{2D(y)}}-\frac23 y^{1/3}.
\]
The first follows from \(2D(R)\ge9(R-1)^2/(R+2)^2\) by differentiation and \((R+2)^3\ge27R\). The second follows from \(2D(y)/(1-y)^2\le y^{-2/3}\) by the series in \(1-y\), since the coefficient ratios \((n+2)/(n+3)\) on the left are at most \((n+2/3)/(n+1)\). Also \(1-y^{2/3}\ge(2/3)(1-y)\). Substitute \(R=H/t\) and \(y=U_*/u_*\). The singular terms cancel and the difference in (5) is at least \((1+\rho y^{1/3})/3\).

At zero price \(U_*>u_*^3\). Indeed \(u_*>.55\) since \(\varphi(.55)>\varphi(1.5)\), and \(1-v^3+3v\log v<0\) for \(.55\le v<1\) by its derivative \(3(1-v^2+\log v)\), positive there by concavity of the bracket. Test \(U_*=u_*^3\) in the root equation. Also \(t>2-u_*\) since the cost of the same downward displacement is higher, and \((2-u_*)^3u_*\ge1\) on this range. Hence \(\rho y^{1/3}>1\), proving (5).

## 2. What a small L would force

For now assume \(L\le1/2\). At the positive-price contact on \(a\), write \(z_j=1-U_j\) for the other ordinary low deficits. They satisfy \(0<z_j<\lambda/x_j\), by the price equation. Thus
\[
           r-qz=\sum_{j\ne0,a}\frac{p_j}{p_a}z_j<L\lambda.     \tag{6}
\]
We claim that
\[
                  q>1+x/2,\qquad h<x,\qquad h<7/8.              \tag{7}
\]
To see this first let \(h\ge h_*\). Then \(q<\rho\) by (3) and (4), since \(W_0\) increases in \(h\). At every nonnegative price, \(\beta_0\le\beta_{0,*}\). In fact the derivative of \(U/(s-2U)\) with respect to the multiplier \(s\) at fixed price is \(U(\lambda+2-s)/(s-2U)^3\). Consequently (4) and (6) imply \(r_0-qz_0<0\). Together with (3), this gives \(h-z_0<r_0-x\). If instead \(h<h_*\), then \(z<z_*\) at positive price by the root equation. Applying (4) in (6) with \(z_*\) in place of \(z\) gives \(q>r_0/z_{0,*}\) whenever \(q<\rho\). This is automatic for \(q\ge\rho\), and \(h_*-z_{0,*}<r_0-x\) by (4).

Thus in both cases, with \(k=\max(h,h_*)\) and \(Z=z_0(k)\),
\[
                     q>r_0/Z,\qquad k-Z<r_0-x.                  \tag{8}
\]
At zero price \(k-Z=2-Z-2Z/[-\log(1-Z)]\) increases strictly in \(Z\), and \(Z\) increases in \(k\). Likewise \(r_0-x=2+r_0-2r_0/\log(1+r_0)\) increases in \(r_0\), hence in \(x\), by strict concavity of \(\int_0^1(1+r_0)^u du\). At \(x=1\) the latter expression is below .145, whereas at \(k=7/8\) the former exceeds .15 by testing \(U=.275\) in the low equation. Thus \(k<7/8\). Further,
\[
                    k-Z>k^2/6,\qquad r_0-x<x^2/6.
\]
Test the proposed displacements \(k-k^2/6\) and \(x+x^2/6\) in the zero-price equations. For either sign, the function
\[
  2(w+w^2/6)/(2+w)-\log(1+w+w^2/6)
\]
is strictly positive for \(-7/8\le w\le1\), \(w\ne0\), since its derivative is \(w^3(w+4)/[18(2+w)^2(1+w+w^2/6)]\). This proves \(k<x\).

Finally \(Z<l:=\log(1+r_0)=r_0/t<1\). Indeed for \(0<l<1\),
\[
 2-l-\frac{2l}{-\log(1-l)}>2+(e^l-1)-\frac{2(e^l-1)}l=r_0-x.
\]
For powers \(n\ge2\) the left coefficients are
\(2\int_0^1 u(1-u)\cdots(n-1-u)du/n!\) and the right ones are \((n-1)/(n+1)!\). They agree for \(n=2,3\), then the left successive ratios are at least \((n-1)/(n+1)\), exceeding the right ratios \(n/[(n-1)(n+2)]\) for \(n\ge3\). This proves (7) by (8).

Already two positive prices on \(a\) are impossible under \(L\le1/2\). For \(h\ge h_*\), (4) shows that the derivative of the left side in (6) exceeds \(1/2\), and the derivative of the sum is below \(L\). For \(h<h_*\) use the decreasing ratio in [Section 3 of the repetition test](../uniform-input/repeat.md),
\[
                  \beta_0/(\beta_H-1/2).
\]
At the first price the contact function \(F=G-qW-\sum_{j\ne0,a}(p_j/p_a)W_j\) has \(F=F'=0\), \(F''\ge0\), since it is nonnegative throughout the positive ray by the balanced trial of [the contact test](../uniform-input/contacts.md). Here \(G,W,W_j\) denote, respectively, the negative priced value at the high and the priced values at the lows, with derivatives \(r,z,z_j\). Thus \(\beta_H-q\beta_0\) starts at or above \(\sum (p_j/p_a)\beta_j\), where \(\beta_j=z'_j\). It stays above or equal to the lesser of its initial value and \(1/2\), by the ratio comparison and decrease of \(\beta_H-1/2\). The sum starts below \(L\) and decreases strictly, ruling out a second contact.

## 3. Separating the other ordinary multipliers

For the rest assume \(L\le2/5\). For every \(j\ne0,a\),
\[
       x_j\ge(x^3/L)^{1/4}>5x/4.                                \tag{9}
\]
Indeed at the positive owner price of \(a\), [the ordering proof](../uniform-input/exceptional.md) gives
\[
  \frac{p_j}{p_a}\ge\frac{\Delta_a(\lambda)}{\Delta_j(\lambda)}
       \ge\frac{G_0(x)}{G_0(x_j)}\ge\frac{x^3}{x_j^3}.
\]
The middle step uses the increasing ratio of the two priced differences and the ordinary unit lows at price zero. For the last step, \(G_0(y)/y^3\) decreases. Indeed, writing \(H=e^w=1+r_0(y)\), the sign of \(yG_0'(y)-3G_0(y)\) equals the sign of
\(4(\cosh w-1)-w\sinh w-w^2\), strictly negative by the series. Now \(L\ge p_j/(p_a x_j)\), proving (9). In particular the minimum is unique.

### Nonpositive strong high

Such a high must be on \(a\), with \(h>h_*\) by [Section 2 of the exceptional-row note](../uniform-input/exceptional.md). Let the price be \(-c\), where \(0\le c<2\varphi(t)\le x^2/4\). Other ordinary entries are \(1+y_j\), \(0\le y_j<x_j/2\), with
\[
                 c=(2+x_j)\log(1+y_j)-2y_j.
\]
They satisfy \(x_j y_j\le5c/3\). For \(c>0\), at \(Y=5c/(3x_j)<x_j/2\) the right side is at least \(Y(x_j-Y)/(1+Y/2)>c\) by the logarithmic mean inequality and
\[
        c\left(\frac{5}{3x_j^2}+\frac{1}{2x_j}\right)
            \le 11/30<2/5.
\]
The price function increases up to \(x_j/2\). For \(c=0\) all \(y_j=0\).

Throughout the interval of prices from \(-c\) to zero we still have \(\beta_0\le\beta_{0,*}\). In the derivative formula of Section 2, \(\lambda+2-s\ge -c+h_*>0\) for \(\sigma\le s\le2u_*\), since \(2\varphi(u_*)<h_*\). By (5) and \(q<\rho\), the balance at this high gives
\[
   r_0-qz_0\ge -\sum_{j\ne0,a}(p_j/p_a)y_j+2c/3
              \ge (2-5L)c/3\ge0.
\]
This contradicts \(r_0-qz_0<0\) in Section 2.

### Nonpositive price with all ordinary entries weak

Write the price as \(-c\) with \(c>0\) since otherwise all entries are unit by balance. Let the entries on \(a,0,j\) be \(1+r,1-z,1+y_j\) respectively, where \(0<r\le x/2\) and \(0<y_j\le x_j/2\). The exceptional entry can be on either branch. Put
\[
  b=r/x,\quad D=1-b/4-7b^2/10,\quad B=1+2xD/5,\quad T=1+r/2.
\]
We claim \(qz\le rB\). For each \(j\ne0,a\) use the trial displacement \(Y=xrD/x_j\le4r/5<x_j/2\). By (9) its positive price magnitude is at least
\[
    \frac{Y(x_j-Y)}{1+Y/2}\ge
    xr\frac{D(1-16bD/25)}{1+2rD/5}>c.
\]
For the last step use \(c=(2+x)\log(1+r)-2r\le xr E\), where
\[
 E=1+(2+x)b(-1/2+r/3-r^2/4+r^3/5).
\]
This is the alternating logarithm bound. The strict comparison with \(E\) is the first polynomial test below. Thus \(x_j y_j\le xrD\) and \(qz=r+\sum (p_j/p_a)y_j\le r(1+LxD)\le rB\).

By (7), \(z<z_*=rB/t\le r\) (the subscript here denotes a trial bound). Define
\(\psi(w)=(1+w/2)\log(1+w)/w-1\). By the [signed stationary identity and bounds for this function](../uniform-input/clips.md),
\[
     (2+x)r\psi(r)\le qz\sigma\psi(-z),\quad
     \psi(r)\ge\frac{r^2}{12T^2},\quad
     \psi(-z)\le \frac{[-\log(1-z)]^2}{12}.
\]
Since \(\sigma[-\log(1-z)]=2z-c>0\) and \(c\ge r(x-r)/T\) by the logarithmic mean inequality, we obtain
\[
  2t\le B\left(\frac{2B}t-\frac{x-r}T\right)
      \frac{B}t\left(1+\frac{z_*}2+
                    \frac{z_*^2}{3(1-z_*)}\right)T^2.
\]
Here use the log series at \(z_*\) with the tail bounded geometrically. The second polynomial test proves the strict reverse.

The two polynomial comparisons used above are
\[
 \begin{split}
 &\frac{D(1-16bD/25)-(1+2rD/5)E}{b}>0,\\
 &\frac{12t^4(t-rB)-B^2[2BT-t(x-r)]T
                [6t^2-3trB-r^2B^2]}{x}>0 .
 \end{split}
\]
After cancellation, on the whole closed rectangle \(0\le x\le1,\ 0\le b\le1/2\) the Bernstein coefficients in \(x,2b\) are positive. [weak.py](weak.py) checks this exactly. In degree \((m,n)\), the coefficient at \((k,l)\) of the monomial \(x^i(2b)^j\) is \(\binom{k}{i}\binom{l}{j}/[\binom{m}{i}\binom{n}{j}]\), by the binomial theorem. These coefficients give lower bounds after linear combination because the basis is nonnegative and sums to one. The two minimum coefficients are \(141/2500\) and \(3166553/3125000\).

## 4. A repeated positive-price owner other than a

It remains to consider a basis with every price positive and the exceptional row on the lower branch throughout. Suppose row \(i\ne0,a\) owns two positive prices. In this section abbreviate
\[
 X=x_i,\quad s=2+X,\quad \mu=\max(1,5/(2X)),\quad
 \eta=p_a/p_i,\quad \beta=p_0/p_i.
\]
Then \(\eta\ge\mu\) by the mass order and \(L\le2/5\), and \(\beta=q\eta>(1+h/2)\mu\) by (7). Also
\[
    \varphi(s/2)>\max\{\varphi(t),\varphi(\sigma/2)\}.            \tag{10}
\]
Indeed (9) and (7) suffice since \(\varphi(1+5x/8)>\varphi(1-x/2)\) for \(0<x\le1\). After dividing by \(x^2\) the left decreases and the right increases by Taylor's integral formula, and the inequality holds at one.

At either price \(\lambda\), denote the owner's high by \(H=1+r\), and for a multiplier \(m\) let \(U_m=1-z_m\) be the lower root. Write \(z=z_\sigma\). Use the same priced functions as before, given at these roots by
\[
 G=r(r-X)-\lambda,\quad W_m=\lambda-(m-2)z_m-z_m^2,\quad
 B_m=\lambda z_m-W_m .
\]
At contact, \(G, r\) are respectively the sums of \(W_m,z_m\) on other rows with weights \(p_j/p_i\). Thus
\[
    G/r\le W_\sigma/z,\qquad r\ge\beta z+\eta z_{2+x}.          \tag{11}
\]
The first uses the decreasing low quotient from [the repetition test](../uniform-input/repeat.md). As in that test, \(s\psi(r)\le\sigma\psi(-z)\), hence \(-\log(1-z)>\log H\) and \(H>r/z\ge\beta\). Also \(r>X\) by the stationary equation and the logarithmic mean inequality. Thus \(H>\max(1+X,2.5/X)>33/16\).

The **lower** owner price satisfies
\[
       C=r^2-\lambda r-\sigma\varphi(H)-W_\sigma\ge0.            \tag{12}
\]
At least one must by the mass stationarity equality [of the contact test](../uniform-input/contacts.md), after subtracting \(\sigma\) times unit cost. At every column of another owner, row \(i\) attains strictly less than the exceptional low maximum on \([0,1]\). To propagate (12) to the lower price, use the zero calculation of [Section 2 of the repetition test](../uniform-input/repeat.md). At an upward or tangent zero of \(C\), writing \(w=\log(H/U_\sigma)\), one needs
\[
   \sigma=H g(w),\quad \log H\le\Phi(w),\quad
   g(w)=\frac{(1-e^{-w})^2}{w-1+e^{-w}},\quad
   \Phi(w)=2-\frac{w(1-e^{-w})}{w-1+e^{-w}}.
\]
Here \(g\) decreases and \(\Phi\) increases to 1. Thus \(w<4\) since \(e g(4)<9/8\le\sigma\). But \(e^{\Phi(4)}<33/16\), impossible since \(H\) increases with price.

### Removing both smaller multipliers from the curvature comparison

At the lower price we will check
\[
 A=s[ r-\log H-s\log^2 H/4]<\beta B_\sigma+\eta B_{2+x}.       \tag{13}
\]
Indeed, \(A=\lambda r-G-\lambda^2/4\). By balance and contact, (13) gives
\[
 \sum_{j\ne i,0,a}(p_j/p_i)\,B_{s_j}<\lambda^2/4.
\]
For each remaining ordinary row, \(B_{s_j}=\int_0^\lambda v\beta_j(v)\,dv\), where \(\beta_j=U_{s_j}/(s_j-2U_{s_j})\) decreases strictly. Thus the sum of \((p_j/p_i)\beta_j\) on remaining rows starts below \(1/2\) and thereafter does not increase.

The two ratios \(\beta_0/(\beta_H-1/2)\), \(\beta_a/(\beta_H-1/2)\), now with \(\beta_H=H/(2H-s)\), strictly decrease by (10) and the [ratio argument](../uniform-input/repeat.md). That argument uses \(s/2>m/2\) and \(\varphi(s/2)>\varphi(m/2)\), with the low root below \(m/2\), and works also for \(m=2+x\). Hence \(\beta_H-\beta\beta_0-\eta\beta_a\) stays at least the lesser of \(1/2\) and its initial value, strictly above its initial value if the latter is below \(1/2\). As in Section 2 it starts at or above the remaining sum by the second derivative test at the lower contact. So the contact difference has strictly positive second derivative thereafter. This rules out the repetition, also when the remaining sum is empty.

### Scalar certificate for (13)

For \(H\ge55\) the tail proof of [Section 4 of the repetition test](../uniform-input/repeat.md) still works with \(\sigma\ge9/8\). In detail, testing at zero gives \(W_\sigma\ge\lambda+1-\sigma\), so by (12)
\[
   \lambda\le H-2-\sigma(\log H-1),\qquad
   s\ge\sigma+(H-\sigma)/\log H>H/\log H.
\]
Thus \(A<0\). Since \(W_\sigma/z<\lambda+1\) (use \(W_\sigma/z=\lambda/z+h-z\), \(\lambda=\sigma v-2z\), \(v=-\log(1-z)\), \(v(1-z)<z\)), (11) gives \(\lambda>r(r-X-1)/(1+r)>r/2\), using \(X<2r/\log H-2\). Hence \(U_\sigma<e^{-r/4}\), and \(B_\sigma=\sigma(z-U_\sigma v)-z^2>0\), since \(v e^{-v}\le13.5 e^{-13.5}\). This gives (13).

For the compact range \(33/16\le H\le55\), the same ceiling gives \(0\le\lambda\le55\). Split \(\sigma\) into \([m,n]=[9/8,3/2]\) and \([3/2,2]\). For a fixed price, \(z_s,W_s,W_s/z_s\) are decreasing functions of their multiplier, and \(B_s\) increases on \(0<s\le2\). For the last fact differentiate the integral of \(v\beta_s(v)\) with respect to the multiplier by comparison, using the derivative of \(\beta_s\) in Section 2, and observe that \(B_s(0)=-W_s(0)\) increases up to zero. Moreover
\[
                    B_{2+x}\ge\min(B_2,B_3).
\]
Indeed at fixed positive price put \(v=-\log U_s\), \(f=\varphi(U_s)\). The sign of \(\partial_s B_s=f-\lambda v U_s/(s-2U_s)\) is the sign of
\(2-\lambda (U_s v^2-f)/f^2\), by the price equation. The ratio after \(\lambda\) decreases with \(v\), since its derivative has sign \((3-v)(e^v-1-v)-2v^2<0\) by the series. As \(v\) decreases with \(s\), there can be no strict interior minimum and the endpoint bound follows. All the indicated \(z_s,W_s,B_s\) increase in price, using \(B_s'=\lambda z_s'\).

Consequently necessary tests from (11) and (12) are
\[
 r\ge\mu[z_3+(2-n/2)z_n],\quad
 r^2-\lambda r-m\varphi(H)-W_n\ge0,\qquad
 G z_m\le r W_m.
\]
For (13) use the lower bound
\[
 \beta B_\sigma+\eta B_{2+x}
 \ge \min\left(\mu B_m,\ (r-\mu z_3)B_m/z_m\right)
       +\mu\min(B_2,B_3).                                      \tag{14}
\]
For \(B_m\ge0\) use the first term. Otherwise \(B_\sigma/z=\lambda-W_\sigma/z\ge B_m/z_m\) and \(\beta z\le r-\mu z_3\), giving the second.

[other.cpp](other.cpp) checks these tests and the strict comparison of \(A\) with (14) by bisection of the closed rectangle in \((r,\lambda)\). The program uses the [same outward interval primitives](../uniform-small/interval.hpp) as the relaxation proofs, with a full MPFR option. In each box \(X=(2r-\lambda)/\log H-2\) is restricted by \(2.5/H\le X\le55\) and \(\lambda\le2r-2\log H\). The bracket in \(A\) is \(r-\log H-(2r-\lambda)\log H/4\), increasing in price. If \(2r-2\log H\ge\lambda\) holds even at the smallest \(r\) and largest price, this bracket decreases in \(r\) since its derivative has sign \(\lambda-2\varphi(H)\) and \(\varphi(H)>r-\log H\). This permits the corner upper bound used in the code.

At each endpoint price and fixed multiplier \(s\), low roots are enclosed in the variable \(v\in[0,64]\) by the residual \(sv+2e^{-v}-2-\lambda\). This is initially nonpositive, strictly convex and positive at 64. Use the larger root when \(s<2\) and price zero. A strict negative sign at a positive trial point places it below the desired root, and a strict positive sign places it above. An uncertain sign stops the refinement, retaining the current enclosure. The subsequent endpoint bounds use price monotonicity and continuity. The code only succeeds when each box is excluded or certified. The node and depth limits cause failure if reached on an unresolved box.

## Replay

From this directory use Python 3, a C++17 compiler, MPFR and GMP. The full MPFR option directs even elementary operations and can be dropped for the binary64 variant.

~~~sh
python3 -B weak.py
tmp=$(mktemp -d)
c++ -std=c++17 -O2 -Wall -Wextra -ffp-contract=off -DFULL_MPFR other.cpp \
    $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/other"
"$tmp/other"
~~~

The two versions returned the same counts, 2317 nodes to depth 27 on the first strip and 801 nodes to depth 18 on the second. The exact polynomial checks use degrees \((5,6)\) and \((8,14)\).
