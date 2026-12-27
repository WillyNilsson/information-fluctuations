# Fourth moment at the zero-entry transition

Independent derivation and certificate review, 27 December 2026. **No blocking issue found.** I verified the two leading equivalents in the manuscript. This note gives certified numerical prefactors, an exponentially smaller error estimate, an analytic proof that the diagonal transition candidate is unique, and the details of my certificate audit. The global count of interior critical points still uses fourth.cpp.

## Leading law

Use the notation of fourth.tex. Let \(h=C-C_0>0\) in this section only. Write \(U=1-e^{-z}\), \(y_0=1-e^{-C}\) on \(1+g(z)=e^C\). In the \(t=1/r\) chart set
\[
 D_Z(C)=\mathcal D(0,z),\qquad H_Z(C)=-\mathcal D_t(0,z),\qquad
 X_Z(C)=\frac{U-y_0}{y_0(1-y_0)}.
\]
Subscript \(*\) on any of these functions or their derivatives means evaluation at \(C=C_0\). Define the dimensionless constants
\[
 p=\frac{H_{Z,*}}{D'_{Z,*}},\qquad
 q=\frac{H'_{Z,*}}{D'_{Z,*}}-\frac{H_{Z,*}D''_{Z,*}}{2(D'_{Z,*})^2},\qquad
 V=(e^{C_0}-1)e^{-q},\qquad G=X_{Z,*}D'_{Z,*} V.
\]
Here \(p,q\) denote two coefficients of an expansion, distinct from the manuscript's input and output probability laws. Then
\[
 \boxed{v_C\sim V e^{-p/h},\qquad
 J_C(y_C)-J_C(y_0)\sim G\,h e^{-p/h}.}
\]
The second-order information in \(q\) is essential for the prefactors. Just replacing \(t\) by its tangent at the transition would change them.

| Quantity | Certified lower endpoint | Certified upper endpoint |
|---|---:|---:|
| \(D'_{Z,*}\) | 7.44095896633131673 | 7.44095896633131674 |
| \(D''_{Z,*}\) | 13.89184018194249399 | 13.89184018194249400 |
| \(H_{Z,*}\) | 6.55244696009572439 | 6.55244696009572440 |
| \(H'_{Z,*}\) | 4.76072047502783885 | 4.76072047502783886 |
| \(X_{Z,*}\) | 2.01828547710194200 | 2.01828547710194201 |
| \(p\) | .88059173417621150 | .88059173417621151 |
| \(q\) | −.18220760918916643 | −.18220760918916642 |
| \(V\) | .80635849631747217 | .80635849631747218 |
| \(G\) | 12.10987530078815929 | 12.10987530078815930 |

### Derivation through the original moment

The parameter \(v\) increases strictly with \(y\) on the interior of a capacity level, since \(\partial_\eta v=(y-v)/\rho\) and \(\eta=\log(y/(1-y))\). In particular
\[
 \frac{dJ_C}{dv}= X\rho\,\mathcal D.
\]
For an independent calculation, define a row's fourth moment and the mixture
\[
 L(s,y)=s^4/y^3+(1-s)^4/(1-y)^3,\quad
 \mathcal J(\eta,v;C)=\pi L(u,y)+(1-\pi)L(v,y),\quad
 \pi=\frac{y-v}{u-v}.
\]
Here \(u=u(y;C)\) is the upper KL root. The two variables \(\eta,v\) in \(\mathcal J\) can be varied independently. Write \(S=(L(u,y)-L(v,y))/(u-v)\), let \(L_s\) and \(L_y\) denote its row function's partial derivatives and put \(Y=y(1-y)\). Then
\[
 \begin{aligned}
 \mathcal J_\eta
 &= Y[S+\pi L_y(u,y)+(1-\pi)L_y(v,y)]
       +\pi\frac{u-y}{\xi}[L_s(u,y)-S],\\
 \mathcal J_v&=(1-\pi)[L_s(v,y)-S].
 \end{aligned}
\]
Along a capacity level \(dJ_C/dv=\mathcal J_\eta \rho/(y-v)+\mathcal J_v\). At the edge these give
\[
 D_Z=\frac{\mathcal J_\eta|_Z}{X_Z y_0},\qquad
 H_Z=-\frac{\mathcal J_v|_Z}{X_Z}
 =y_0(1-y_0)\left[
    \frac{U^2}{y_0^3}+\frac{6-4U+U^2}{(1-y_0)^3}\right]>0.
\]
Indeed the first identity is the limit of \(\partial_\eta J_C=YXZ\,\mathcal D\) since \(v_\eta\to0\). For the second, \(6-4U+U^2=(U-2)^2+2\). Substituting \(U=y_0+Y_0X_Z\) and \(Z=1/(1-y_0)\) recovers the coefficient of \(b(\rho)\) in \(\mathcal D\). This proves the sign of the edge \(t\)-derivative directly, throughout the open Z branch.

### The error after subtracting the first exponential term

Put \(\ell=\log((e^C-1)/v)\) and restrict \(C\) to a compact neighborhood of \(C_0\) inside \((0,\log 2)\). The KL equation at the lower row gives
\[
 D(v\Vert y_0)-C=-v(\ell+1)+O(v^2),\qquad
 y-y_0=(1-y_0)v(\ell+1)+O(v^2\ell^2).
\]
The second identity follows by expanding in \(y\) with derivative \((y-v)/Y\), bounded away from zero there for small \(v\). The upper root is analytic in \(y,C\), with \(u_y=X/\xi\). Therefore \(\rho=\ell+O(v\ell)\). The two partial derivatives of the raw mixture above are smooth functions of \(y,v,C\) near the edge. Expanding them proves uniformly
\[
 \frac{dJ_C}{dv}= X_Z(D_Z\ell-H_Z)+O(v\ell^2).
\]
One can now derive the asymptotic without first invoking flatness. The smooth branch gives \(v_C\to0\). At the stationary point, \(\ell_C=\log((e^C-1)/v_C)\) satisfies
\[
 D_Z\ell_C-H_Z=O(v_C\ell_C^2)=o(1).
\]
Since \(D_Z\sim D'_{Z,*}h\) and \(H_{Z,*}>0\), this gives \(\ell_C\sim p/h\), hence \(v_C\) is smaller than every power of \(h\). A second use of the equation gives
\[
 \ell_C=H_Z/D_Z+O(v_C h^{-3}).
\]
With \(V(C)=(e^C-1)\exp(-H_Z/D_Z)\) we conclude
\[
 v_C=V(C)\,[1+O(V(C)h^{-3})].
\]
In the gain, the constant terms in the derivative nearly cancel. The integral is
\[
 J_C(y_C)-J_C(y_0)=X_Z v_C[D_Z(\ell_C+1)-H_Z]+O(v_C^2\ell_C^2)
 =X_ZD_Z V(C)[1+O(V(C)h^{-3})].
\]
Here \(\int_0^v\ell^2\,dv=v(\ell^2+2\ell+2)\), and stationarity bounds \(v_C(D_Z\ell_C-H_Z)\) by the same integrated error. This gives the extra factor \(h\) in the gain.

The quotient \(H_Z/D_Z=p/h+q+O(h)\) is meromorphic with a simple pole. Hence after extracting \(e^{-p/h}\) from \(v_C\), and \(h e^{-p/h}\) from the gain, the two expressions have explicit analytic prefactors with errors smaller than every algebraic order. The displayed constants are their values at zero. Two related equivalents are
\[
 y_C-y_0\sim e^{-C_0}pV h^{-1}e^{-p/h},\qquad
 u_C-U(C)\sim \frac{X_{Z,*}}{z_0+a(z_0)}e^{-C_0}pV h^{-1}e^{-p/h}.
\]
Their prefactors are approximately \(0.424673921014804\) and \(0.348593591517654\). Finally
\[
 r_C=\ell_C+a(z(C))+O(v_C\ell_C),\qquad
 t_C=\frac hp-\frac{q+a(z_0)}{p^2}h^2+O(h^3)
\]
where \(z(C)\) throughout this display solves \(1+g(z)=e^C\). The first two coefficients of \(t_C\) are approximately \(1.135600030285878\) and \(-0.123047707899134\).

## Analytic uniqueness of the diagonal transition

This is an independent way to prove the diagonal root is unique and simple. The determinant at fixed capacity and off-diagonal signs are still needed.

Use \(h=(r-z)/2\) in this section and set \(t=w/2,\ S=\sinh t,\ U=\cosh t,\ x=S/U\). Along the diagonal \(C_h=0\), \(\eta_h=-2T(w)\), \(m_h=T(w)\), \(X=Z=2x\), and \((X-Z)_h/2=4xb(w)T(w)\). Moreover \((\rho-\xi)_h/2=1+2a'(w)=1/x-2T(w)\). Substituting in the fourth-moment derivative gives
\[
 \mathcal F(w,0)=(12+4x^2)b'(w)(1/x-2T(w))
                 -T(w)[32xb(w)+4x^2+16x^2b(w)^2].
\]
Since \(b(w)=(tU-S)/(2tS)\) and \(T(w)=t/(2S^2)\), this equals \(R/(t^2S^4U^2)\), where
\[
 R=(3U^2+S^2)(S^2-t^2)(SU-t)
       -2tS^2[5t^2U^2-6tUS+(1+t^2)S^2].
\]
The hyperbolic addition formulas give
\[
 \begin{aligned}
 8R={}&\sinh(6t)-\sinh(4t)-\sinh(2t)\\
 &-6t(\cosh(4t)-2\cosh(2t)+1)\\
 &+8t^2\sinh(4t)-28t^2\sinh(2t)\\
 &+12t^3(1+2\cosh(2t)-\cosh(4t)).
 \end{aligned}
\]
The odd factorial coefficients \(A_n=n![t^n]8R\) vanish at \(n=1,3,5\). For \(n=7,9,11,13,15\) they are
\[
 -161280,\quad -8515584,\quad -253845504,\quad
 -4638965760,\quad 8296464384 .
\]
They are positive at every odd \(n\ge17\). In fact
\[
 6^n>4^{n-3}(64+96n+12n(n-1)(n-2))
\]
at \(n=17\), and the right side increases by a factor at most \(4(n+1)/(n-2)<6\) per step. The remaining terms are \(8n(n-1)4^{n-2}\) and
\[
 2^{n-3}[-8+48n-56n(n-1)+24n(n-1)(n-2)],
\]
both positive for \(n\ge17\). Consequently \(8R/t^{13}\) increases with strictly positive derivative from negative infinity to positive infinity. Its unique zero is simple and has positive derivative, as does \(\mathcal F(w,0)\).

## Audit of the derivative and computational certificate

* For \(Y=y(1-y)\), \(m=1-2y\), \(K=1-3Y\), write \(a_0=X-Z\), \(R_0=a_0^2+XZ\), \(T_0=XB_0+ZA\) as in the draft. The product representation of \(R-1\) gives the coefficients \(6,4m,K\) in the value. At fixed capacity, \((YXZ)_\eta=YXZ(A-B_0)\), \((a_0)_\eta=-ma_0/2-T_0\), \((R_0)_\eta=-mR_0-2a_0 T_0+XZ(A-B_0)\), and \(K_\eta-mK=-m\). Thus the coefficient multiplying \(A-B_0\) in the derivative uses \(X^2+Z^2\) because \(R_0+XZ=X^2+Z^2\). This verifies fourth.cpp lines 40–43. The script also compares this expression to the original row moment differentiated before expansion at twelve interior pairs.
* I checked the order-four specialization of the companion's posterior reduction. For the centered coordinates of uniform-order/four.tex, the residual uses \(F(s)=s^4+2ns^3\). The weighted covariance bound gives \(Q\ge2n\mathcal B(s^3)>2n^3\) for \(n>0\), using \(3j^2+3l^2/5-v^2/2=(5j-l)^2/10\) and \(v>\sqrt2 n\). The latter follows from the companion's integral estimate with positive numerator \(.044-.708m^2+4m^4\). Since \(F'(-x)=6nx^2-4x^3\le2n^3\), the residual is decreasing on the negative side and strictly convex on the positive side. This gives the two sign changes needed for strict majorization. For \(n=0\) the quartic is strictly convex, and endpoint nodes have their own rigidity argument. No higher-order claim is needed.
* Near zero the cubic coordinate estimates give \(X+Z\le2.05(1.01)^3w<2.2w\). The positive terms in \(\mathcal D/(wh)\) are then at most \([6+(4.4+2.2^2)/16]/18<.56\), and the term \(-2a_0/(wh)\) alone dominates. In the large region \(r>z\ge9\), the negative coefficient is at most \(4.2+.52(4.1)^2+(4\cdot.52+4.2)2.05<26\). Thus \(5.82>26\cdot.12\) gives strict positivity, including at the zero-entry edge by passage to the limit. The limit at \(w=9\) on the diagonal can be taken from \(z=9\), \(r\downarrow9\).
* In the centered chart the pairs are \(X,Z=U\pm hV\) and \(A,B_0=L\pm hN\), with \(m=h\mu\). In particular \(T_0=2(UL-BVN)\) and \(R_0=U^2+3BV^2\), matching lines 93–96. The determinant converting the centered test back to the original one at a zero is multiplied by \(h^2\). Boxes touching \(B=0\) with possible roots also require \(\mathcal F_w>0\).
* On the tail, \(E_0'=E_2\), \(E_1'=E_3-E_2\), and \(E_k'(t)=t^{-k-2}e^{-1/t}(1-kt)\) is positive for \(0<t\le1/14,\ k\le3\), including the slight upward enclosure of the right endpoint. The expressions for \(a(r+z)\) and \(A\) in the draft agree with fourth.cpp lines 139–148. In particular \(\mathcal E=f\exp(a(r+z))\), and the only nonflat \(t\)-dependence in the derivative comes from \(-t/[1+t(a(r)-a(z))]\). At \(t=0\) its derivative is \(-1\), giving \(\mathcal D_t=-H_Z\) and \(\mathcal E_t=0\). The original determinant is \(-t^2\) times the tail determinant, so the negative test is correct. At edge zeros the additional \(\mathcal D_z>0\) and the negative determinant imply \(\mathcal D_t<0\) since \(\mathcal E_z>0\).
* The finite and tail regions overlap on all cutoffs. The linear exclusions for separated arguments use upper bounds and strict inequalities. In the centered chart the code checks \(B\in[0,1/64]\) and initially \(w\in[1/4,9.25]\), excluding only boxes entirely above \(9.125\). The two Taylor derivative tails are bounded by \(42(5/8)^{20}/22!\) and \(26(1/2)^{12}/26!\), also sufficient for values. Nonpositive denominator enclosures cause subdivision or failure. Resetting the pair variable during the midpoint test does not alter the cached derivative values. All tests are covered by the same directed primitives as the cubic proof.
* Positive crossing of every finite root as \(r\) increases along a level and strict decrease of \(\eta\) give the asserted orientation of the maximum. At \(C=C_0\), \(\mathcal E_t=0\) leaves the strictly negative \(\mathcal D_t\) unchanged at fixed capacity. At \(C=C_s\), the fixed-capacity derivative is \((\mathcal F_B\mathcal E_w-\mathcal F_w\mathcal E_B)/\mathcal E_w>0\). The smooth extension for \(t\le0\) leaves \(u,v,y\) at the Z-channel formulas. The resulting value is smooth at the first transition and differs from the analytic Z value immediately to its right. At the second transition the gain coefficient is strictly positive by the same centered integral as in the cubic proof.

## Reproduction and scope

From the review root run the following command.

~~~sh
python3 -B uniform-fourth/edge.py
~~~

The script uses signed integer endpoints at scale \(10^{84}\). The exponential is evaluated by dividing the argument by 64, summing through degree 100 with error at most \(2/101!\), and squaring six times with outward rounding. It uses second derivatives of the row moment formulas with respect to \(z\) and the conversion \(C_z=\mathcal E_z/\mathcal E\), \(C_{zz}=\mathcal E_{zz}/\mathcal E-C_z^2\). Thus \(D'_Z=(D_Z)_z/C_z\) and \(D''_Z=((D_Z)_{zz}-D'_Z C_{zz})/C_z^2\). The two endpoint signs and capacity brackets are checked independently by comparing exponentials. The narrow certified capacity intervals are
\[
 \begin{aligned}
 .51404562607559947914841489788321&<C_0<.51404562607559947914841489788322,\\
 .65501369286776998528896130201151&<C_s<.65501369286776998528896130201152 .
 \end{aligned}
\]
All endpoint and derivative checks passed. I inspected the implementation and the recorded FULL_MPFR log. I did not repeat the full directed run. Its independent replay command is
~~~sh
sh uniform-fourth/replay.sh
~~~

| Chart | Direct sign | Midpoint sign | Determinant |
|---|---:|---:|---:|
| Diagonal | 22 | 16,119 | 4 |
| Separated | 80 | 5,666 | 1,137 |
| Tail | 21 | 34 | 104 |

Four determinant boxes met \(t=0\). These counts reproduce the draft. The separate interval script checks the recorded counts. The subdivision itself is certified by fourth.cpp. Neither this review nor the endpoint calculation is a Lean proof.

Reviewed SHA-256 digests follow.

~~~text
c098894116f457cad2788548b72e246d06eb0fc0e22adb978e9f770f4b9188a7  fourth.tex
4695662c07c83e1dde32f9c59668cf7e55bf3a9ab18e797f8b80904752fa419a  fourth.cpp
bfee658735fc0fab6fdd19dffc436451f399f751e53aa5937a40a179f459f873  mpfr.log
69f75ac98ae5eca4b7fbf16dba0c59cc97956c31181776631d7938427ac2cd5f  ../uniform-binary/directed.hpp
6af200257a5cd25b1d2afc2f4556d799aef1fb91f40d4741fc52b466e25c1c5d  ../uniform-order/nodes.tex
e5b690f4c648ce18775ce9a0a700a5a2f5c18484d68cfbfdd8337de6e14fe452  ../uniform-order/four.tex
~~~
