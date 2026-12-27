# Independent review of the derivative and transition logic

I found no normalization or orientation error in [small-formula.md](small-formula.md) or the mathematical expressions in [interior.cpp](interior.cpp). The derivative lemma in the concurrent [continuum.tex](continuum.tex) draft has the same positive factor as the independent derivation below. This review covers the chart mathematics conditional on the sign certificates and complete domain coverage. I did not audit the interval arithmetic or run the subdivision.

## 1. Direct differentiation at fixed capacity

Use \(\eta=\log(y/(1-y))\), \(Y=y(1-y)\), \(d_1=u-y>0,\ d_2=y-v>0\), \(p=d_2/(u-v)\), \(q=1-p\). The likelihood matrix is
\[
  \begin{pmatrix}H&L\\ B_0&A\end{pmatrix}
  =\begin{pmatrix}u/y&(1-u)/(1-y)\\v/y&(1-v)/(1-y)\end{pmatrix}.
\]
Thus \(H/B_0=e^r,\ A/L=e^z,\ H/L=e^\xi,\ A/B_0=e^\rho,\ A/H=e^{-\tau}\).
Write
\[
 E(s)=\frac{1-e^{-(1+t)s}}{(1+t)(1-e^{-s})},\qquad
 F(s)=tE(s)-\frac{1-e^{-ts}}s,\qquad
 b(s)=\tfrac12+\frac1{e^s-1}-\frac1s .
\]
These equal the functions of [small-formula.md](small-formula.md), including
\(F(s)=t(1-e^{-ts})[b(ts)+b(s)]/(1+t)\) by substitution.

Implicit differentiation gives \(u'=d_1/\xi,\ v'=d_2/\rho\), with primes in \(\eta\). Using \(Y/d_1=y+1/(e^\xi-1)\) and \(Y/d_2=1-y+1/(e^\rho-1)\),
\[
 d_1'/d_1=(1-2y)/2-b(\xi),\quad d_2'/d_2=(1-2y)/2+b(\rho),\quad
 p'=pq[b(\xi)+b(\rho)] .
\]
Let \(I_1=yH^{1+t}+(1-y)L^{1+t}\) and \(I_2=yB_0^{1+t}+(1-y)A^{1+t}\). For example
\[
 I_1'=(1+t)u'(H^t-L^t)-tY(H^{1+t}-L^{1+t})=-(1+t)d_1H^t F(\xi).
\]
Likewise \(I_2'=(1+t)d_2A^t F(\rho)\). The prior term uses
\(I_1-I_2=(1+t)(u-v)[H^t E(r)-A^t E(z)]\). Combining \(pI_1'+qI_2'+p'(I_1-I_2)\) gives the exact identity
\[
 \boxed{\partial_\eta M_{1+t}=(1+t)\frac{d_1d_2}{u-v} H^t\, f,}
\]
\[
 f=e^{-t\tau} F(\rho)-F(\xi)
       +[b(\rho)+b(\xi)]\,[E(r)-e^{-t\tau}E(z)].
\]
Every factor outside \(f\) is strictly positive in the interior. This is exactly the expression called \(f\) in the separated chart. In particular \(E\) is an average of a power, distinct from \(\mathcal E=e^C\).

I also differenced the original four-atom moment after independently solving both row-divergence constraints at \(\eta\pm10^{-23}\) with 85 decimal digits. The absolute discrepancy from the boxed formula was below \(1.3\cdot10^{-44}\) at \((r,z,t)=(.35,.17,1.75),(1.2,.96,2.3),(4,1.5,2.8),(6.25,5.9,3),(10,.04,2.48)\). This was a diagnostic only.

## 2. Regularized charts

In the centered routine pairs are evaluated at \(w\pm h\), with \(B=h^2\). The pair \(a\) therefore has odd part \(-\tau/(2h)\), so \(k=\tau/h\), the row pair is \((\rho,\xi)\) in plus/minus notation, the G pair is \(E(r),E(z)\), and the F pair is \(F(\rho),F(\xi)\). Further,
\(1+2H_e=b(\rho)+b(\xi)\) for the code's H pair, and \(c=\cosh(t\tau/2)\), \(s=\sinh(t\tau/2)/h\). Hence
\[
             \mathrm{val}= e^{t\tau/2} f/(2h).
\]
The capacity expression is \([g(r)+g(z)]/g(2w)\), as required.

In the small chart \(W=w^2,\ B=h^2\), the identities \(R(s^2)=s b(s)=a(s)-1+s/2\) and \(g(s)=(s/e)A(s^2)\) give
\[
 \delta=whd=h-\tau,\quad \rho=w+\delta,\quad \xi=w-\delta,\qquad
 \mathcal E=(A_e+B A_o)/A(4W).
\]
The outer pairs \(R,U,A\) use the odd divisor \(wh\). The inner pairs \(F,G\) use \(h\). These divisors are essential. Since
\(F(s)=t e^{-ts/2}s^2P(s^2)\), \(E(s)=e^{-ts/2}U(s^2)\),
the first two terms of \(e^{t(w+\tau)/2}f\) become
\[
 tW[e^{-th/2}F_+-e^{th/2}F_-].
\]
The remaining terms are \(2wG_e [e^{-t\delta/2}U_+-e^{t\delta/2}U_-]\). Dividing by \(2hW\) gives precisely \(D\) in the note. Thus
\[
        D=e^{t(w+\tau)/2}f/(2hW)=e^{tw/2}\mathrm{val}/W .
\]
As independent corner checks, the removable limits give
\(D(0,0,t)=t^2(5-3t)/72\) and
\(\mathcal E=1+(W-B)/8+O((W+B)^2)\).
The axes \(h=0\) and \(z=0\) require their own limiting interpretations. No conclusion about a positive-capacity interior zero uses division by zero.

## 3. Orientation

As in the [fourth-order coordinates](../uniform-fourth/fourth.tex), \(C_z>0\) when \(r\ge z>0\) and
\(d\eta/dr|_C<0\). For the first fact use the decrease of \(g(s)/s\) and of \(sT(s)\), \(T=(\log g)'\), in \(C_z=T(z)/(1+g(r)/g(z))-T(r+z)\). For the second, the numerator of \(d\eta/dr|_C\) is \((T(r)+T(z))T(r+z)-T(r)T(z)<0\) by strict superadditivity of \(1/T(s)=2(\cosh s-1)/s\). Thus a positive \(f_r\mathcal E_z-f_z\mathcal E_r\) at a zero means **strictly negative** second derivative in \(\eta\).

For any chart function \(J\), the determinant \(J_r\mathcal E_z-J_z\mathcal E_r\) equals
\[
 h(J_B\mathcal E_w-J_w\mathcal E_B)
 \quad\text{or}\quad
 2wh(J_B\mathcal E_W-J_W\mathcal E_B)
\]
in the centered or small chart, respectively. All changes of normalization are positive multipliers, whose derivative terms vanish from this test at zeros. The two determinant orders used in the code agree with these formulas.

## 4. Independent symmetric-end check

The variable denoted by \(r\) in [the phase proof](../uniform-third/phase-body.tex) is **\(R_*=w/2\) on this diagonal**, since \(u/v=(1+x)/(1-x)\) with \(x=\tanh R_*\). Writing \(T=(\log g)'\) as above, \(\eta=-2T(w)h+O(h^3)\) on a capacity level near the diagonal, because \(w\) only varies to second order. Thus \(m=1-2y=T(w)h+O(h^3)\). The original quadratic coefficient in \(m\) is
\[
 A_2=-\frac{(1+t)x(1+x)^t}{2T(w)}
           \lim_{h\to0}\frac{f}{2h}.
\]
This sign is reversed relative to the derivative in \(\eta\). For a direct check, with \(\kappa=-2a'(w)\), the limit from the separated formula is
\[
 (1-\kappa)F'(w)-t\kappa F(w)/2
               +2b(w)[E'(w)+t\kappa E(w)/2].
\]
Substitute \(n=1/(e^w-1),\ Q=1-e^{-tw},\ E=(1+nQ)/(1+t),\ F=tE-Q/w,\)
\(n'=-T(w)/w,\ \kappa=2(T(w)-n)\). Simplification gives
\[
 \lim_{h\to0}\frac f{2h}
 =-\frac{tT(w)Q}{2x}(S^2-1)\,\mathcal D(t,R_*),
\]
\[
 \mathcal D(t,R_*)=
 B_*(tR_*)-x+\frac{2(1-x/R_*)}{S^2-1}
             \frac{tB_*(tR_*)-B_*(R_*)}{1+t},\quad
 B_*(s)=\coth s-1/s,\quad S=\sinh(R_*)/R_*.
\]
Here \(1+2n=1/x\) and \(T(w)S^2=1/w\). This reproduces the symmetric quadratic formula independently of the four-atom Taylor expansion.

I checked the monotonicity argument in Section 1 of the phase proof. The odd coefficient ratios of its \(W\) increase strictly from 1. Those of \(Q_t/P_t\) increase strictly from \(t(3-t)/(t^2-1)\) to the limiting function ratio \(1/(t-1)\), by strict decrease of \(k/(((t+1)/(t-1))^{2k}-1)\) for \(k>0\). Thus for \(5/3\le t\le3\) the product test increases strictly from \((3-t)/(2(t-1))\) to infinity. The sign of \(A_2\) is negative at all positive capacities for \(t=5/3\), and changes from positive to negative just once for larger \(t\), at \(C_s(t)\). The strict order derivative of \(\mathcal D\) implies \(C_s\) increases. The quartic sign from the phase proof implies \(\partial_\eta M>0\) just to the left of symmetry also at equality, because \(m=-\tanh(\eta/2)\). The alternative continuity argument below gives the same optimum at equality without relying on the quartic test.

## 5. Global deduction and dependencies

The [edge proof](../uniform-edge/edge-body.tex) gives positive derivative just inside the Z endpoint if \(t<t_Z(C)\), negative if \(t\ge t_Z(C)\). In the equality case the first correction is \(-D_1/\rho\) with \(D_1>0\). This correction is essential. For \(t\le3\) all Z maxima occur at \(C\le C_+(3)<.515\). For \(t\ge\tau>9/4\) the symmetric transition is at \(C_s(t)>.56\) by the edge proof's last test. Therefore the two locally maximal endpoint regimes are disjoint. Here \(\tau\) denotes the minimum endpoint order parameter, distinct from the coordinate \(\tau=a(z)-a(r)\) above.

Conditional on positive determinant at **every** interior zero, the derivative can cross only from positive to negative as \(\eta\) increases. An interior zero is simple and two would require an intervening opposite crossing. Hence the endpoint signs determine the unique maximizer as follows.

| Condition | Signs at left and right | Maximizer |
| --- | --- | --- |
| \(t=5/3\), or \(t>5/3,\ C\ge C_s(t)\) | \(+,+\) | Symmetric |
| \(t\ge t_Z(C)\) | \(-,-\) | Z-channel |
| All other \(5/3<t\le3\) cases | \(+,-\) | Unique interior stationary point |

At \(t=\tau\) the Z regime is a single capacity. For \(\tau<t<t_c\) it is a closed interval with two positive boundaries. For \(t\ge t_c\) it runs from zero capacity up to \(C_+(t)\), with zero excluded here.

At symmetric equality one may alternatively take capacities decreasing to \(C_s(t)\) from above. The derivative is positive throughout the open interval there, so it is nonnegative at every interior point in the limit. Any interior zero would force a negative right-hand neighborhood by the determinant test. Hence the derivative is strictly positive there as well. This argument proves uniqueness at the transition independently of quartic strictness. The quartic sign or its equivalent diagonal determinant is still needed for a square-root expansion.

The fixed-prior two-node theorem through order four in [order.tex](../uniform-order/order.tex) upgrades this classification to all finite output alphabets, with the usual equivalences. The global statements in Section 2 of the phase proof are unnecessary inputs here. In this order range the classification itself proves the BSC is globally optimal exactly when \(t\le t_A(C)\). For smaller orders the independent upper-cutoff theorem in [sharp.tex](../uniform-moments/sharp.tex) applies. Thus there is no circular use of the cubic neighborhood. The claim of strict interior monotonicity when the maximizer is an endpoint should stay explicitly within item 2 of [continuum.tex](continuum.tex). A unique global maximum alone at lower orders does not imply strict monotonicity of the entire objective.

**Coverage caveat.** The finite charts in the reviewed version of [interior.cpp](interior.cpp) by themselves handle \(w\ge1,\ r\le14,\ z\le9\), using the overlap at \(r-z=1\). The proof also depends on the small-chart certificate for \(w\le1\) and separate large-\(r\) and large-\(z\) bounds as listed in the main manuscript. The endpoint limits alone do not automatically supply a uniform sign on these omitted regions. This is a dependency of the global deduction.

**Two editorial details.** In the main manuscript's proof, “positive then negative is impossible” refers to increasing \(r\), which is the reverse of the table's increasing \(\eta\). Spell out “in increasing \(r\)” to avoid confusion. For the minimum order use \(t_m\simeq2.473362321196\), or truncate as \(2.47336232119\ldots\). The displayed final 6 is a rounded digit rather than a certified decimal prefix.
