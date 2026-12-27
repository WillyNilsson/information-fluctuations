# Exact relaxed optimization through 423 columns

This is a computer-assisted proof in the finite order-two model. The only numerical inputs in this directory are the inequalities checked by [range.cpp](range.cpp) and [centered.cpp](centered.cpp). No hypothesis about the existence of an optimizer with slack is required.

## 1. Statement

Write
\[
 \varphi(r)=r\log r-r+1,\qquad h(r)=(r-1)^2-2\varphi(r)
\]
with \(0\log 0=0\). In \(k\) columns, choose positive scales \(a_j\) and a finite probability law on rows of nonnegative ratios \(r\), with \(\mathbb E r_j=1\) and \(\sum a_j\varphi(r_j)\le1\) on every row. Let \(R(k)\) maximize \(\mathbb E\sum a_jh(r_j)\), and let \(E_k\) denote two plus the optimum with equal scales.

**Theorem.** For every integer \(1\le k\le423\), we have \(2+R(k)=E_k\). Every optimizer has equal scales. Up to merging identical rows, it is the equal law described in Section 4, with one high per column and a supported slack row. In particular with \(B_{k+1}=(k-1/k)/\log k\) for \(k\ge2\) and \(B_2=2\),
\[
 E_k>B_{k+1}+.0001175\quad(1\le k\le422),\qquad
 E_{423}<B_{424}-.00003916 .
\]
The support restriction in the original channel problem is a separate issue. The relaxed witness has \(k+1\) rows and needs room for splitting the slack row to realize the saturated construction in \(k+2\) symbols. The theorem does not determine the competing saturated value with \(k+1\) rare columns.

## 2. Compatible multipliers in the relaxation

We use attainment, strict growth and the finite support reduction in the [profile and compactness arguments](../generalization/orders.tex) and [relaxation notes](../all-d/rigidity.tex). Indeed, optimizing the weights by linear programming reduces any finite support to at most \(k+1\) points without loss. Take subsequential limits of all weights and scales in the extended half-line. As \(a\to0\), the largest column ratio \(H\) satisfies \(a\varphi(H)\le1\). Thus \(aH\to0\), and the column gain vanishes since \(-1\le h(r)\le r^2\) and \(\mathbb E r^2\le H\). As \(a\to\infty\) the ratios approach one uniformly and \(h/\varphi\to0\), so this gain also vanishes. All other columns have bounded ratios and pass to limits, with discarded columns replaced by constants one. This proves attainment and finiteness. For strict growth an appended column of scale \(a=1/\varphi(T)\) at large \(T\) allows the old scales and weights to be multiplied respectively by \(1-a\) and \(1-1/T\). Put zero in the new column on the old rows. Add weight \(1/T\) at the row with new ratio \(T\) and all old ratios one. The new gain of order \(1/\log T\) dominates the loss \(O(1/T)\). Thus no column of an optimizer is constant.

Fix any maximizing finite law, deleting zero weights. At fixed scales the attainable mean contains a neighborhood of the all-ones vector by strict feasibility there. An affine upper support to the gain at this mean gives prices \(a_j\lambda_j\). Write \(V=R(k)\). Every supported row attains the maximum \(V\) of
\[
 \sum_j a_j[h(r_j)-\lambda_j(r_j-1)]
\]
on the row sublevel set. A nonpositive price is impossible by replacing a subunit entry by one, and zero entries are impossible by increasing them slightly. A unit entry could be decreased for a linear gain at quadratic cost, paid on a binding row by moving a different entry towards one. Each high \(H>1\) requires a binding cost. Indeed in cost coordinates the priced high gain has strictly positive second derivative
\((2\varphi(H)+\lambda_j)/(a_j H\log^3 H)\).
This also excludes two high entries in a row.

Here the supporting prices can be chosen compatible with scale derivatives even in the absence of a slack row. We give the sublevel version of the argument of [interiority](../all-d/interiority.tex). Vary the positive original weights, entries and scales, and allow additional nonnegative weights on any finite set of fixed strictly feasible test rows, initially of weight zero. Include a small cross-polytope about the all-ones vector among these tests. The normalization and centered means have full derivative rank in test weights alone. There is a direction preserving these equalities to first order with all test weights increasing strictly, since their centered vectors have zero interior to their convex hull. One can give every test a positive coefficient and correct the sum by the spanning tests. Restore normalization by decreasing the original weights proportionally, and independently decrease all scales proportionally to make every binding cost decrease strictly. This verifies the Mangasarian–Fromovitz condition. Test row costs remain strict locally.

Weight stationarity gives the support bound on the test rows and equality on all original rows, with normalization multiplier \(V\) by averaging. Entry and scale stationarity with row multipliers \(p_i(s_i-2)\ge0\), for original weights \(p_i>0\), give
\[
 2(r_{ij}-1)-s_i\log r_{ij}=\lambda_j,\qquad
 \mathbb E[h(r_j)-(s-2)\varphi(r_j)]=0,\qquad
 \mathbb E(s-2)=V .
\]
The last equation follows by summing the scale equations and using complementarity. The cross-polytope gives a uniform bound on prices. The mean identity bounds all nonnegative multipliers at the fixed positive weights. The finite intersection property gives compatible multipliers for every strict test, and continuity along segments towards one covers the boundary. The support argument again makes all prices positive. In particular a slack row has \(s=2\) and all its entries are low.

For a fixed price \(\lambda>0\), let \(U_t=U(\lambda,t)\) be the root in \((0,1)\) of \(2(U-1)-t\log U=\lambda\) when \(t>0\), and set \(U_0=0\). The low maximum
\[
 W_t=\lambda-(t-2)(1-U_t)-(1-U_t)^2
\]
is the value at \(U_t\) of \(h(r)-\lambda(r-1)-(t-2)\varphi(r)\), with \(W_\lambda=1-U_t,\ W_t'=-\varphi(U_t)\) where prime here means differentiation in \(t\). On a high at multiplier \(s\) put
\[
 u=U_s,\quad A=H+u-s,\quad \Delta=(H-u)A.
\]
Replacing the high in this priced expression by \(u\) raises it by \(\Delta\). Thus the scale equation and balance give, separately for each column,
\[
 P=\mathbb E W_t=\sum_{\rm high}p_i\Delta_i,\qquad
 P'=\mathbb E(1-U_t)=\sum_{\rm high}p_i(H_i-u_i).
 \tag{1}
\]
Here \(t\) is the multiplier of the random row. Several highs in one column are allowed.

## 3. Excluding small highs without assuming slack

Every high can be replaced in its own row by \(L=U(\lambda,2)\) without increasing the cost. This is immediate for \(H\ge e\). Otherwise let \(w=e^{-v}\) be the low cost mate, so \(\varphi(w)=\varphi(H)\). The identity
\[
 \varphi(1+v)-\varphi(e^{-v})
  =(1+v)[\log(1+v)-1+e^{-v}]\ge0
\]
follows by differentiation of the bracket. Hence \(H\le1+v\). Switching to the mate gives \(\lambda\le H+w-2\le v-(1-w)\) by contact. At multiplier two the entry equation evaluated at \(w\) gives twice the last expression. Therefore \(L\ge w\), proving feasibility in this case too. Comparing with this replacement gives
\[
 h(H)-\lambda(H-1)\ge W_2,\qquad
 \lambda\le h(H)/(H-1),\qquad \lambda\le H-2\log H .
 \tag{2}
\]

In each column some high satisfies \(A\le P/P'\le B_2(\lambda):=W_2/(1-L)\le\lambda\), where \(B_2(\lambda)\) is a price function distinct from the constant \(B_2\). The first inequality uses (1). For the second, \(W_t/(1-U_t)\) is decreasing in \(t\ge2\). Its negative derivative times \(y^2(t-2U_t)\), with \(y=1-U_t,\ z=-\log U_t\), equals
\[
 t(y^2-U_t z^2)+U_t y((1+U_t)z-2y)\ge0
\]
by \(2\sinh(z/2)\ge z\) and \(z\ge 2y/(1+U_t)\). The last inequality follows by integrating the increasing derivative \(1-L\) in price.

We recall the dimension-independent test from [the small-high calculation](../unequal/small.md). For fixed \(H\), along \(s=(2H-2-\lambda)/\log H\), the difference \(A-B_2(\lambda)\) decreases on \(0<\lambda\le(H-1)^2/H\). Indeed \(u\ge1/H\) by evaluating the entry equation there. For \(T=\log(H/u)\le 2\log H\),
\[
 A_\lambda=\frac{1-T^2/[2(e^T-1-T)]}{\log H}
 \le \frac{T}{3\log H}\le\frac23.
\]
For \(T<3\) use the power series \(e^T-1-T\le T^2/[2(1-T/3)]\). Also \(B_2'=1-W_2L/[2(1-L)^3]\ge2/3\) by the series for \(W_2\).

On \(1.1\le H\le8\) evaluate at the first ceiling in (2), and on \(8\le H\le12\) at the second. Both ceilings lie in the monotonicity range. For the first use \(\varphi(H)\ge(H-1)^2/(2H)\). They increase in \(H\) on the indicated intervals. On each closed subinterval the multiplier increases in \(H\) at fixed positive price and decreases in price. Thus opposite corners give bounds on \(s\), using two as a lower floor. Evaluate \(u\) at largest price and smallest multiplier for a lower bound. Subtract the largest multiplier and largest \(B_2\) when bounding \(H+u-s-B_2\). The range program checks strict positivity on 548 leaves via directed low-root residual signs.

For \(H=1+d,\ 0<d\le.1\), one may test at \(\lambda=d^2/3\) since \(h''(1+d)\le2d\). There \(s-2\le.734d\) using \(d-\log(1+d)\le d^2/2\) and \(\log(1+d)\ge d/(1+d)\). If \(z=1-u\le d/4\) the low equation gives
\[
 \lambda\le(s-2)z+sz^2/[2(1-z)]<d^2/3 .
\]
Hence \(z>d/4\). The power series bound \(\operatorname{atanh} t\ge t/(1-t^2/3)\) applied at \(t=(H-u)/(H+u)\) gives
\(A\ge(H-u)^2/[3(H+u)]>.248d^2\).
In contrast \(1-L\le\sqrt{\lambda}<.058\) and \(B_2\le 2(1-L)^2/(3L)<.236d^2\).

The chosen high therefore has \(H>12\). From \(A\le\lambda\) we get \(s(\log H-1)\le H-u-2\), so \(\lambda\ge H-(H-2)/(\log H-1)>3\). All highs at this price have \(H>6\) by (2). Between the smallest high and the chosen high the price ceiling \(H-2\log H\) persists by monotonicity. Hence \(s\ge2+(H-2)/\log H\ge H/\log H\) and
\[
 0<s_H=(2-s/H)/\log H\le (2-1/\log H)/\log H<1 .
\]
Thus \(A_H=1-s_H+U_s' s_H>0\). The smallest high also satisfies the initial comparison with \(B_2\), so all highs exceed 12. By (2) all their \(s\) exceed 6.

A binding all-low row is impossible. Here is the short argument from [the support audit](../support-audit.md). Write \(s_0\ge2\) for that row's multiplier and
\[
 Q(t)=t-2-V+\sum_j a_jW(\lambda_j,t).
\]
Then \(Q(s_0)=Q'(s_0)=0\), whereas at any high row \(Q(s)=a_i\Delta\), \(Q'(s)=a_i(\varphi(H)-\varphi(u))>0\). In particular \(s>s_0\) by convexity. Choose a high of the smallest price and put \(Z=\log H,\ v=-\log u,\ D=Z-1+2u/s\). Then \(Q(s)/Q'(s)=A/D\). This is the average of \(s-t\) weighted by \(Q''(t)\) on \([s_0,s]\). Enlarging to \([0,s]\) can only increase it. Integrating each component twice gives individual quotients \((s-U_j)/(1-\log U_j)\) with \(U_j=U(\lambda_j,s)\). The largest one is \((s-u)/(1+v)\) because the quotient increases with \(U_j\) for \(s>2\). Thus
\[
 H(\lambda+2-s)/s=A(1+v)-D(s-u)\le0 .
\]
In this use of \(Q\), if a column repeats, choose the high with smallest \(A\) in the minimum-price column, so \(A\le\lambda\) still holds. Now \(\lambda\le s-2\) and \(A\le\lambda\) imply \(s\ge(H+u+2)/2\) and \(s(Z-1)\le H-u-2\), hence \(Z<3-8/(H+2)\). This fails at 12 and thereafter. Consequently any supported all-low row has strict slack and multiplier two.


## 4. A witness with two defining equations

The following parameterization avoids differentiating any implicitly optimized value. With two unknowns \(H_*,\epsilon\) set
\[
 X=\frac{H_*-2+\epsilon}{\log H_*},\qquad
 \lambda_*=H_*-2\log H_*-\epsilon,\qquad
 u_*=U(\lambda_*,2+X),\quad L_*=U(\lambda_*,2).
\]
Thus the high equation holds at \(H_*,2+X,\lambda_*\). In this section evaluate every \(W\) at \(\lambda_*\). Define
\[
 \begin{split}
 C&=\varphi(H_*)+(k-1)\varphi(u_*),\\
 p_*&=(1-L_*)/[H_*+(k-1)u_*-kL_*],\\
 D&=W_2-W_{2+X}-X\varphi(u_*)\\
  &=L_*(2-L_*)+u_*(u_*-2-X\log u_*).
 \end{split}
\]
Choose a root of
\[
 H_*\epsilon-L_*(2-L_*)-(k-1)D=0,\qquad W_2-p_*XC=0.
 \tag{3}
\]
For each \(k\) the function **root** in [centered.cpp](centered.cpp) proves existence of such a root with \(H_*>12,\ X>4,\ \lambda_*>3,\ 0<kp_*<1,\ C>k\varphi(L_*)\). It proposes a center \(z\) and a nonsingular preconditioner \(M\), then verifies by interval arithmetic
\[
 -M f(z)+(I-M[f'(z+J)])J\subset \operatorname{int}J
\]
for the residual vector \(f\) in (3) and an explicit box \(J\) about zero. The expression encloses the map \(w\mapsto w-M f(z+w)\) for \(w\in J\). Brouwer gives a fixed point, hence a root. The Jacobian uses
\(dU=-U(d\lambda+\log U\,ds)/(s-2U)\)
and \(dD=(u_*-L_*)d\lambda_*-X\log u_*\,du_*\).
Only existence is required.

Take all scales \(1/C\), the \(k\) positions of the high in \((H_*,u_*,\ldots,u_*)\) with mass \(p_*\) each, and a row of all \(L_*\) with the remaining mass. Balance, binding costs on the highs and strict slack on the last row follow from the construction. In priced gain each ordinary low \(u_*\) loses \(D\) against \(L_*\), and each high gains \(H_*\epsilon-L_*(2-L_*)\). Equation (3) equates the priced values on all rows, so the gain is
\[
 b=kW_2/C=kp_*X,\qquad c=b/k=p_*X .
\]
In particular \(0<b<X\). The proof below shows this is already the unrestricted optimum.

## 5. Centered comparison and equality

For \(x,y\ge4,\ \lambda\ge3\), let \(s=2+x\), take the high root \(H>s\) and low \(u=U(\lambda,s)\), and let \(\Delta(x,\lambda)=(H-u)(H+u-s)>0\). There is exactly one high root above one since the entry function decreases up to \(s/2\) and then increases. At \(H=s\) its value is below three. Set
\[
 K(\lambda,y)=W_2-\frac b y(W_2-W_{2+y}),\qquad
 F(x,y;\lambda)=\frac{xK(\lambda,y)}{c\Delta(x,\lambda)}.
\]

Use the following two corrections \(g,z\) on positive arguments. At the listed knots their **unscaled** values in thousandths are

| argument | 0 | .125 | .25 | .375 | .5 | .625 | .75 | 1 | 1.25 | 1.875 | 2.5 | 3.75 | 6.25 | 8.75 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(g\) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 20 | 55 | 98 | 134 | 140 |
| \(z\) | −450 | −450 | −380 | −315 | −226 | −154 | −85 | 0 | 50 | 118 | 145 | 160 | 170 | 170 |

Interpolate the products \(r g(r)\) and \(r z(r)\) linearly, keeping the functions constant beyond the last knot. Multiply \(g\) by .7 for \(k<150\) and by 1 otherwise. Multiply \(z\) by \(1,.85,.65\) respectively on the ranges \(k<150,\ 150\le k<250,\ 250\le k\).

**Pair lemma.** With \(r=x/X,\ t=y/X\) and independent prices \(\lambda,\mu\ge3\),
\[
 F(x,y;\lambda)+F(y,x;\mu)
 \le 2+g(r)(b/y-1)+g(t)(b/x-1)-2z(r)z(t),
 \tag{4}
\]
strictly unless \(x=y=X,\ \lambda=\mu=\lambda_*\). Sections 6–7 give the proof. The product term allows the bound to be higher when the arguments straddle the center. Its average is nonpositive.

To prove the theorem, take any optimizer from Section 2. In sums over highs index rows by \(i\), denote the price of their high column by \(\lambda_i\), and write \(x_i=s_i-2,\ \Delta_i=\Delta(x_i,\lambda_i)\). By Section 3, \(x_i>4\), and every other row has \(s=2\). Thus
\[
 v=\sum_{\rm high}p_i x_i=R(k)\ge b,\qquad \pi_i=p_i x_i/v .
\]
At every price,
\[
 P(\lambda)=W_2-v\,\mathbb E_\pi[(W_2-W_{2+x})/x]
 \le\mathbb E_\pi K(\lambda,x).
\]
In particular \(P_i=P(\lambda_i)>0\) by (1). Each column contributes exactly \(c\) to the following count, even if it has several supported highs. The elementary tangent inequality is just a square.
\[
 b=\sum_i p_i\,\frac{c\Delta_i}{P_i}
 \ge 2v-\sum_i p_i\frac{x_i^2 P_i}{c\Delta_i}
 \ge 2v-v\,\mathbb E_{\pi\otimes\pi} F(x_i,x_j;\lambda_i).
\]
By symmetry and (4) the last expectation is at most
\[
 1+\mathbb E_\pi g\,\left(\frac b v\sum_i p_i-1\right)
       -(\mathbb E_\pi z)^2\le1
\]
where the functions are evaluated at \(x_i/X\), and the sum includes only high rows. Hence \(b\ge v\), forcing equality throughout. Every high has \(x_i=X\) and \(\lambda_i=\lambda_*\), so all prices coincide and the rows are those of Section 4. Their total high mass is \(v/X=kp_*<1\). Balance gives mass \(p_*\) in each high position. Subtracting two binding costs forces their scales equal, since \(\varphi(H_*)>\varphi(u_*)\), and binding gives \(1/C\). This proves uniqueness after merging.


## 6. The square about equality

Write \(r=1+p,\ t=1+q\) and use \(|p|,|q|\le\delta\), where the verified radius for each \(k\) is one of .005, .0025 or .00125. Here \(g=0\). Freeze a scalar \(w\) satisfying \(wpq=z(1+p)z(1+q)\). The ratio \(z(1+p)/p\) on the two sides equals .255 or .25 times the scale of \(z\), divided by \(1+p\). The interval product of two such bounds contains a permissible \(w\) even if \(pq=0\).

For the first orientation use the polynomial
\[
 T=1+a(p-q)+d(p^2-q^2)-wpq,\quad
 a=1-X\frac{\Delta_x(X,\lambda_*)}{\Delta(X,\lambda_*)},
 \qquad R=c\Delta T-xK .
\]
The binary constant \(d\) can be arbitrary subject to the checks in **central**. The two polynomials obtained by interchanging \(p,q\) add up to the right side of (4). It suffices to prove \(R>0\) except at \(p=q=0,\lambda=\lambda_*\).

At that point, with \(\Phi=\varphi(H_*)-\varphi(u_*)\), equations (3) and Section 4 give
\[
 \Delta=X\Phi-kD,\quad K=p_*\Delta,\quad
 K_\lambda=1-L_*-(b/X)(u_*-L_*)=p_*(H_*-u_*),\quad
 K+XK_y=W_2-b\varphi(u_*)=c\Phi.
\]
Thus \(R\) and its three derivatives vanish exactly. To verify the Hessian, set \(A_0=1/(2-s/H),\ h_0=u/(s-2u)\). Envelope differentiation gives
\[
 \begin{split}
 \Delta_x&=\varphi(H)-\varphi(u),& \Delta_\lambda&=H-u,\\
 \Delta_{xx}&=A_0\log^2 H+h_0\log^2 u,&
 \Delta_{x\lambda}&=A_0\log H+h_0\log u,\qquad
 \Delta_{\lambda\lambda}=A_0+h_0 .
 \end{split}
\]
For \(K\), differentiate its definition using \(W_\lambda=1-U,\ W_s=-\varphi(U)\) and the displayed differential of \(U\) in Section 4. In particular \(W_{\lambda\lambda}=U/(s-2U)\) decreases in price, as does \(\Delta_{\lambda\lambda}\).

The code **Hess** encloses the Hessian in \((p,q,\lambda)\) throughout this square and the price interval \(\lambda_\pm=\lambda_*\pm h,\ h=4\delta\lambda_*\), with \(w\) held fixed. Positive definiteness is certified by \(R_{\lambda\lambda}>0\) and the two-dimensional Schur complement. This proves strict positivity off center in that box. Also
\[
 h\inf R_{\lambda\lambda}>
 \delta\left(\sup|R_{p\lambda}|+\sup|R_{q\lambda}|\right).
\]
Integrating on a segment from the center gives respectively negative and positive price derivatives at the lower and upper faces.

The price extension uses \(T>0,\ y>b\), so \(K\) is a positive combination of two \(W\)'s. Above the upper face \(cT/2>xK_{\lambda\lambda}\) holds by the check on that face and monotonicity. Hence \(R\) remains strictly convex in price there. Below the lower face use a Taylor lower bound on \(\Delta\) with curvature \(\Delta_{\lambda\lambda}(\lambda_-)\), and a quadratic upper bound on \(K\) matching its value and slope at \(\lambda_-\) and its value at 3. This works since for any smooth \(f\) with decreasing second derivative,
\[
 \frac{f(l-z)-f(l)+zf'(l)}{z^2}
 =\int_0^1(1-t)f''(l-tz)\,dt
\]
is increasing for positive \(z\). The resulting quadratic lower bound on \(R\) has positive constant and linear coefficients in \(z=\lambda_- -\lambda\), and its value at \(z=\lambda_- -3\) is positive by **central**. If the quadratic coefficient is negative, use concavity between those endpoints. This finishes the square.

## 7. The rest of the domain

### 7.1. A price certificate at each corner

For each finite corner **Peak** proves \(K\le\xi\Delta\) for the *entire* price ray. The trial high only chooses a trial price \(l\) and positive \(\xi\). Where \(1-b/y<0\), replace \(W_2\) by its tangent at \(l\) in the combination defining \(K\). Otherwise leave it unchanged. The resulting majorant \(\bar K\) has the same value and derivative at \(l\), and its second derivative is positive and decreasing. Put
\[
 p=\xi\Delta(l)-K(l),\qquad q=\xi\Delta_\lambda(l)-K_\lambda(l).
\]
The default test verifies \(p>0,\ \gamma=\xi/2-\bar K''(l)>0,\ 2p\gamma>q^2\). Since \(\Delta_{\lambda\lambda}>1/2\), the quadratic lower bound on \(\xi\Delta-\bar K\) proves positivity to the right. To the left take \(a=3\) or an intermediate endpoint, and \(z=l-a\). Test
\[
 \Gamma=\frac{\xi(\Delta(l)-z\Delta_\lambda(l)+z^2/4)-\bar K(a)-p+qz}{z^2}>0,
 \qquad 4p\Gamma>q^2.
\]
The integral in Section 6 gives the lower quadratic \(p-qw+\Gamma w^2\) for \(0\le w=l-\lambda\le z\).

On any earlier segment use the tangent lower bound for \(\Delta\) at its left endpoint and the chord upper bound on \(\bar K\), now forming the majorant with a tangent there. Bisect as needed. A fallback slightly increases \(\xi\) and uses only these segment tests up to \(\max(4,4/\xi)\). Beyond that, \(K\le W_2\le\lambda\) and \(\Delta\ge H(H-s)>\lambda^2/4\). Indeed \(H>e^2\) by the high equation at \(s\ge5.99,\lambda\ge3\), hence \(H-s>\lambda/2\). Every accepted corner bound on \(F\) is positive.

### 7.2. Interpolation with a curvature allowance

Multiply (4) by \(rt\). The right side is bilinear on every rectangle between knots. For the left side take a fixed price and consider \(J=rt\max(0,F)\). It is convex in \(t\), because \(yK=(y-b)W_2+bW_{2+y}\) is convex. With \(t\) fixed, \(J\) is a nonnegative constant times \(x^2/\Delta\), so
\[
 J_{xx}\ge-(\Delta_{xx}/\Delta)J
\]
by completing a square. Let \(s_0\) be the lower endpoint in \(s\). Use \(z_0=1.1,1.4,1.8,2.3\) respectively when \(s_0\) first exceeds or equals \(5.99,10,20,50\), taking the largest applicable threshold. At each threshold [range.cpp](range.cpp) checks \(2(z_0s-1)-s\log(z_0s)<3\). It persists above it since \(2z_0-\log(z_0s)-5/s\) decreases there. Thus \(H/s>z_0\). By \(\log H<2H/s,\ u\log^2 u\le1,\ \Delta\ge H(H-s)\) we have
\[
 \frac{\Delta_{xx}}\Delta
 \le C_0=\frac{4/(2-1/z_0)+1/((s_0-2)z_0^2)}{s_0^2(1-1/z_0)}.
\]
If \(\varepsilon=C_0(\text{width in }x)^2/8<1\), the elementary chord estimate adds at most \(\varepsilon\sup J\) to bilinear interpolation from the corners. Therefore \(\sup J\le M/(1-\varepsilon)\) for any common upper bound \(M\) on corner values. This holds uniformly in price. **pass** checks that the minimum of the four multiplied corner margins exceeds the sum of \(\varepsilon M/(1-\varepsilon)\) for the two orientations.

The recursive grid covers the normalized square from a rounded-down \(4/X\) to 8192, starting with all interior knots. It checks the rounded lower edge still gives \(s>5.99\). It omits a rectangle only when contained in Section 6. All other rectangles must obtain strict positivity by **pass**, possibly after subdivision. Symmetry allows one triangle of the initial rectangles.

### 7.3. Infinite tails

For a first argument \(r\ge8192\), use \(a=.48\) for \(k<150\) and .55 otherwise. At \(s_{\min}=8192X+2\) the program checks \(\log s_{\min}>10\) and \(4ac\log(5s_{\min})>(2+ac)^2\). The high equation gives \(z=H/s>5\), and
\[
 F\le\frac{x\lambda}{c\Delta}
 \le\frac{2z-\log(5s)}{cz(z-1)}<a
\]
by the negative discriminant. When both arguments are in this tail the functions \(g,z(\cdot)\) are constant, so a single test suffices. For one tail argument and one finite argument, bound the finite orientation by \(x\lambda/(c\Delta)\). The test **smooth** certifies \(\lambda\le\xi\Delta\) globally using \(p=\xi\Delta(l)-l>0\) and \(\xi p>(\xi\Delta_\lambda(l)-1)^2\), again from \(\Delta_{\lambda\lambda}>1/2\). Bound \(g(r)(b/y-1)\) below by \(-g(r)\) when \(y\) is the tail coordinate. After multiplying by the finite \(r\), the remaining target is piecewise linear. The same one-dimensional curvature allowance proves strictness between nodes. This completes the proof of (4).


## 8. Arithmetic, replay and scope

The C++ programs use closed intervals. Default arithmetic encloses each binary64 operation with the adjacent numbers on either side under IEC 60559 round-to-nearest, with subnormals enabled. The replay script disables fast math and fused contraction. The second mode directs elementary interval arithmetic in MPFR. Both modes use MPFR with directed rounding for interval logarithms and exponentials. Native calculations may supply trial points, constants and subdivision boundaries. Acceptance uses the interval tests.

In **low** the equation is \(u=\exp(-(\lambda+2-2u)/s)\). On \([0,1]\) the derivative of the right side is at most \((2/s)e^{-3/s}\le2/(3e)<1/3\), since \(\lambda\ge3\). A rigorous bound on the residual times \(3/2\) therefore encloses the root error. The **invHi** routine bounds the error of a trial high by its residual because \(2-s/H\ge1\) on \(H\ge s\). This high increases in both variables, so endpoint solves enclose the box. In **range.cpp** the low prices need a different argument. Both endpoints there are certified directly by opposite signs of the low equation within \((0,1)\).

From this directory with C++17, pkg-config, MPFR and GMP installed, replay either mode. The script compiles into a fresh temporary directory and runs on one thread. Optional integer arguments select only those \(k\)'s after the high-range checks.

~~~sh
shasum -a 256 -c SHA256SUMS
./replay.sh > /tmp/relaxed-default.log
./replay.sh --mpfr > /tmp/relaxed-mpfr.log
./replay.sh --mpfr 1 7 422 423
~~~

Both [default](all.log) and [full MPFR](mpfr.log) replays passed every \(k=1,\ldots,423\) with Apple Clang 17.0.0 on arm64, MPFR 4.2.2 and GMP 6.3.0. Each run certified 548 closed high-range intervals, 1,190,074 finite rectangles outside the center and 19,175 one-sided tail intervals. The logs give lower and upper enclosures for \(E_k\) as integers in units of \(10^{-9}\), followed by the center radius and diagnostic counts. The last column is a diagnostic on the finite noncentral rectangles only. Equality at the center precludes any uniform positive margin on the full domain. In both runs,
\[
 69.809424359\le E_{422}\le69.809424360,\qquad
 69.947307099\le E_{423}\le69.947307100.
\]
The comparisons with \(B_{k+1}\) in Section 1 are checked directly before rounding for display.

This is a written proof with interval computations. It does not include a Lean verification of the numerical code, the variational argument or the full theorem. The result is exact for the relaxed finite optimization within the stated range. To infer an exact channel value at \(k+2\) symbols still requires a separate bound on the saturated \(k+1\)-column case.

