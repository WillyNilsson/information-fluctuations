# Exclusion after removing the all-low row and the smallest-price high

**Theorem.** Let \(7\le k=d-2\le69\) be an integer. In the saturated \(k+1\)-column problem at order two, a reduced maximizing law with a supported all-low row of multiplier \(1.4\le s_0<2\) cannot reach the gain \(b=E_k-2\) of the equal-scale relaxed witness on \(k\) columns. Thus this class cannot maximize the full problem in \(d\) symbols.

The proof uses the compatible price, contact and scale relations in [the endpoint proof](../low/endpoint.tex) and [the support argument](../support-audit.md). In particular all prices are positive, the all-low row is accompanied by one high per column with \(s_i>2\), and the smallest-price column satisfies \(\lambda_a\le s_a-2\). The [strict charge bound](strict-charge.md) and [compression argument](compression.md) then apply. The witness exists by Section 4 of [the relaxed comparison](../uniform-small/relaxation.md). The argument below uses the value of that witness only. It embeds in \(d=k+2\) symbols by splitting the slack row with opposite signs in the remaining quadratic coordinate.

## 1. Compressed pair inequality

Retain the notation of [compression.md](compression.md). Write \(B=b+R,\ c_R=B/k\) and \(c=b/k\). The retained rows are indexed by \(i\in M\), with multipliers \(2+x_i\), prices \(m_i\), and weights \(\pi_i\propto p_i(x_i+C_{x_i})\). In a directed pair let \(x=x_i,\ m=m_i,\ y=x_j\). Write \(J,D,D_y\) for the function, high denominator and low secant associated with the first price. Each of the following bounds uses
\[
 X^+(x,m,R)\ge x+C_x,\qquad
 K^+(x,y,m,R)\ge J_2+RL-BD_y.
\]
Define
\[
 F_R(x,y;m)=2-2\alpha(x)+
 \alpha(x)^2\frac{X^+(x,m,R)[K^+(x,y,m,R)]_+}{c_R D},
 \qquad
 \alpha(x)=\begin{cases}.9&x\le2,\\1&x>2.\end{cases}
\]
The symbol \(F_R\) is a pair function, distinct from the scalar \(F\) used to define \(R\). Section 1 of the compression argument shows that a competing law would require \(\mathbb E_{\pi\otimes\pi} F_R\ge1\).

We check the endpoints of two intervals in \(R\), using three stages numbered \(0,1,2\) at
\[
 R_0=0,\qquad R_1=23/320,\qquad R_2=.15.
\]
For \(x>0\) put \(a(x)=.23/(x+.6)\) and
\[
 P(x)=\min\left\{\frac b{x+a(x)},\frac{b+.15}{x+.15+a(x)}\right\}.
\]
This choice works simultaneously for the actual \(R\) and all stages. Indeed \(C_x\le R+a(x)\) gives \(P(x)\le B/(x+C_x)\) by minimizing a linear fractional function at an endpoint. Consequently
\(\mathbb E_\pi P\le B\sum_M p_i/(B+e)\le1\).
The function \(P\) decreases, and \(xP(x)\) is concave. For the last point write \(v=x+t+a(x)\), \(t=0,.15\). Then \(v'>0,\ v''>0,\ v-xv'>0\), so \( (x/v)''=-[xv''v+2v'(v-xv')]/v^3<0\). The pointwise minimum preserves concavity.

At each stage let \(g_R\ge0\) and \(z\) be the corrections in Section 3. For all allowed first and second rows we check
\[
 \boxed{
 F_R(x,y;m)+F_R(y,x;m')
 \le2+g_R(x)(P(y)-1)+g_R(y)(P(x)-1)-2z(x)z(y).
 }\tag{1}
\]
The comparison is strict at stages 1 and 2. At stage 0 the exact center can give equality. The expectation of the right side is at most 2 at every stage, since it is
\(2+2\mathbb E_\pi g_R(\mathbb E_\pi P-1)-2(\mathbb E_\pi z)^2\),
using the **same actual** distribution \(\pi\) throughout. The bounds below ensure that \(B F_R\) is convex on each of the two shift intervals for each fixed pair. Thus interpolation of \(B\mathbb E F_R\) proves \(\mathbb E F_R<1\) for the true shift \(0<R\le.15\). This contradicts the preceding count.

## 2. Row bounds and interpolation in the shift

Take \(J=q\) for \(0<m\le1\), \(J=W+q\) for \(1<m\le2.5\), and \(J=W\) for \(m>2.5\), as in the compression proof. Endpoints of the subintervals below can use either adjacent bounds with the corresponding \(J,D\). All formulas use positive parts only after the indicated subtractions.

**Regular rows** have \(x\ge4\). By [the price floors](compression.md), \(m>3\). Use
\[
 X^+=x+R+\min(3.2R,.23)/x,\quad
 K^+=W_2+\ell R-BD_y,
 \qquad
 \ell=\begin{cases}1.62&4\le x<5,\\1.43&5\le x<6,\\1.32&6\le x.\end{cases}
\]
Here \(3.2R_1=.23\). Since \(0\le D_y\le1\), both \(X^+\) and \(K^+\) are nondecreasing affine functions on each shift interval, so \(X^+[K^+]_+\) is convex there.

**Weak rows** have \(0<x<4\). Write \(a_m=\min(.23,.08+.5m)/(x+.6)\). For \(m<.08\) put
\[
 r_c=\begin{cases}1.2m&m<.003,\\ .72m&m\ge.003,\end{cases}
 \quad
 X^+=x+r_c+\min(3.2r_c/x,a_m),\qquad
 K^+=q_2+\delta-b D_y.
\]
Here \(\delta=.85\sqrt m\) for \(m<.025\) and \(.38\sqrt m\) for \(.025\le m<.08\). The tiny-price case uses the additional \(R\le1.2\lambda_a\), with \(\lambda_a\le m\). These upper bounds are independent of \(R\).

For \(m\ge.08\) set
\[
 X^+=x+a_m+
 \begin{cases}
 \min(.72m,.125+.028m)&m<.25,\\
 R&m\ge.25,
 \end{cases}
 \qquad K^+=J_2+\delta-B D_y
\]
where the successive values of \(\delta\) are
\[
\begin{array}{c|l}
m&\delta\\\hline
[.08,.2]&.05+.65R\\
[.2,.25]&(.05+.65R+.062/\sqrt m)/2\\
[.25,.35]&.04+.58R\\
[.35,.6]&.03+.52R\\
[.6,1]&.03+.35R\\
[1,2.5]&1.84R\\
[2.5,10]&1.70R\\
[10,16]&1.32R .
\end{array}
\]
These all follow from (3)–(5) of the compression proof. In particular the second line averages two valid bounds. For \(m<.25\), \(X^+\) is constant in \(R\). Otherwise the slope of \(\delta\) is at least \(D_y\). Indeed \(D_y\le-J'_2\) by convexity on \(t\ge2\), and \(-W'_2\le1,\ -q'_2\le.5\). For \(m\ge.6\), \(U(m,2)<.45\) gives \(-q'_2<.35\). These last comparisons are checked by **check_constants**. The resulting product with the positive part is again convex. This proves the claimed convexity of \(B F_R\).

## 3. Corrections and the regular comparison

Use the witness multiplier offset \(X\) computed by **root** in [retained.cpp](retained.cpp), which repeats the verified existence argument from [Section 4 of the relaxed comparison](../uniform-small/relaxation.md). Define \(r=x/X,\ t=y/X\). At every stage use \(z(x)\) from Section 5 of that comparison with argument \(r\) and scaling 1. At stage 0 use its \(g\) with argument \(r\) and scaling .7. At stages 1 and 2, put \(g_R(x)=0\) on weak rows. On regular rows put
\[
 g_R(x)=\gamma G(r)+\eta R/B,\qquad
 \eta=\begin{cases}.40&\text{stage 1},\\ .51&\text{stage 2}.\end{cases}
\]
The coefficient \(\gamma\) equals \(.09,.15,.17,.18,.16\) respectively for \(k=7\)–9, 10–19, 20–29, 30–59, 60–69. The function \(G\) vanishes through \(1.0625\), takes values \((1-1/r)^2\) at
\[
 1.125,\ 1.1875,\ 1.25,\ 1.375,\ 1.5,\ 1.625,\ 1.875,\
 2.5,\ 3.75,\ 6.25,\ 8.75,\ 12,\ 16
\]
and is constant thereafter. Interpolate \(rG(r)\) linearly between successive knots. Thus \(g_R\) is nonnegative, vanishes on all weak rows even at stage 0 since \(X>4\), and the products \(rg_R(rX)\), \(rz(rX)\) are piecewise affine in the regular region. The code **Fn** is used for regular corrections and **lowcorr** for the weak \(z\). The latter uses both endpoints since \(z\) is increasing in the weak region, with a constant initial segment.

### 3.1. Center and price range

On two regular rows at stage 0, the small square around \(r=t=1\) uses the centered Hessian proof of [Section 6 of the relaxed comparison](../uniform-small/relaxation.md). The functions **root**, **Hess** and **central** repeat this calculation with the same radius search and centered coefficients. On this square \(g_0=0\) on both sides, so replacing \(b/y\) in its correction by \(P(y)\) has no effect. The individual directed targets there are positive by **central**, so taking a positive part is harmless.

The remaining regular comparisons use **Peak**. Here both \(x\) and the upper bound \(\ell\) are fixed at a corner. The partner \(y>0\) can be weak or regular. For any price \(m\ge3\),
\[
 K^+=\ell R+(1-B/y)W_2+(B/y)W_{2+y}.
\]
Thus Section 7.1 of the relaxed comparison applies with \(B\) replacing \(b\) and with the constant \(\ell R\) added to \(K\). To recall the argument, replace \(W_2\) by its tangent in price at a trial \(l\) if its coefficient is negative. The majorant has positive decreasing second derivative. For a trial \(\xi>0\), the program certifies \(\xi\Delta\ge K^+\) on the full price ray. To the right of \(l\) use \(\Delta_{mm}>1/2\) and compare the resulting quadratic lower bound to zero. To the left use an upper quadratic for the majorant matching value and derivative at \(l\) and value at a lower endpoint. This follows by integrating the decreasing curvature twice. On any preceding pieces, use tangent lower bounds on \(\Delta\) and chord upper bounds on the majorant. The fallback **direct** uses these last tests through \(\max(4,4/\xi)\), then uses \(K^+\le m,\ \Delta>m^2/4\). Indeed \(U(m,2)<.2\) by **check_constants**, so \((1-U(m,2))^2>.64>\ell R\). The bound on \(\Delta\) follows as in the relaxed comparison from \(s\ge5.99,\ H>e^2\) and \(H-s>m/2\), with \(s=x+2\). All tests return a positive upper bound \(X^+\xi/c_R\) on \(F_R\).

### 3.2. Interpolation and tails

For a fixed price on each side, multiply (1) by \(rt\). On a regular rectangle between knots the right side is separately concave because \(xP(x)\) is concave and the coefficients of these terms are nonnegative. It therefore dominates the bilinear interpolation of its corner values. The same argument applies after multiplication by the single regular variable for a mixed pair, holding \(x\) on the weak side fixed.

In the partner coordinate \(t\), the product \(rt F_R\) is convex because \(y K^+\) is convex by convexity of \(J_{2+y}\), and taking the maximum with zero preserves convexity. For the regular first coordinate the relevant numerator is now \(N=x X^+=x^2+Rx+\zeta\), \(\zeta=\min(3.2R,.23)\). We have \(2NN''-(N')^2=4\zeta-R^2\ge0\). Hence for \(V=N/\Delta\),
\[
 V''+\frac{\Delta_{xx}}\Delta V
 =V\left(\frac{N''}{N}-\frac{(N')^2}{2N^2}
       +2\left(\frac{N'}{2N}-\frac{\Delta_x}{\Delta}\right)^2\right)\ge0.
\]
Use a common permissible \(\ell\) on each regular first interval. To allow for rounding, the splits at \(5/X,6/X\) are rounded upward. **press** uses the smaller value only beyond \(5.01,6.01\) respectively in \(x\). The checks on the two rounded splits guarantee that each rectangle has a common valid \(\ell\) no larger than the one used at either endpoint. At stage 0 the term vanishes anyway.

Exactly as in Section 7.2 of the relaxed comparison, if \(s_{\min}\) is the lowest \(x+2\) on the interval, choose \(\rho=1.1,1.4,1.8,2.3\) at the largest applicable threshold \(5.99,10,20,50\). The program verifies the thresholds for \(H>\rho s\) in **check_constants** and bounds
\[
 \Delta_{xx}/\Delta\le
 \frac{4/(2-1/\rho)+1/((s_{\min}-2)\rho^2)}
 {s_{\min}^2(1-1/\rho)}=:C_0.
\]
With \(\varepsilon=C_0(\text{width in }x)^2/8<1\), the chord error of the multiplied kernel is at most \(\varepsilon\) times its supremum. This follows by adding a quadratic of second derivative \(C_0\sup(rt F_R)\) and using convexity. The supremum is at most \(M/(1-\varepsilon)\) for any common upper bound \(M\) on multiplied corner values, using convexity in the other coordinate first. The **pass** test pays \(\varepsilon M/(1-\varepsilon)\) for each direction from the minimum multiplied corner margin. If necessary **grid** subdivides the rectangle. Its only skipped boxes are inside the verified stage-0 center.

For \(r\ge8192\), **tails** verifies \(x m/(c\Delta)<.48\) by the negative discriminant in Section 7.3 of the relaxed comparison at \(s_{\min}=8192X+2\). Since \(X^+/x\) decreases, the check \(.48 X^+<.481 x\) there proves \(F_R<.481\) on the entire tail. For two tails the correction values are constant and one uses \(P\ge0\). If the other coordinate is finite and regular, **smooth** certifies a majorant of \(m/\Delta\) for the finite orientation by the same curvature bound \(\Delta_{mm}>1/2\). **ray** then checks the inequality by one-dimensional interpolation, paying the preceding curvature allowance with multiplier \(r\). It drops the \(P\) of the tail coordinate, a lower bound since \(g_R\ge0\).

## 4. Weak rows

Here write \(H=1+h\) for the actual high at \(s=2+x\). We have \(m\le h^2/3\), and \(m\le h-1\) if \(H\ge e\), by the equal-cost switch and common contact argument of [Section 3 of the endpoint proof](../low/endpoint.tex). In the latter case \(s\ge H/\log H\), so \(s\le6\) gives \(H<18\) and \(m<16\). The check of \((18-1/18)/\log18>6\) suffices. Excluding this column's own high from the pressure ratio as in [strict-charge.md](strict-charge.md) gives
\[
 h-x-m/h\le W(m,1.4)/q_{1.4}=m/q_{1.4}+.6-q_{1.4}.
\]
The right side increases in price, as is also seen from the positive formula \(mp(z)+z(2p(z)-1)\) there with \(z=q_{1.4}\). Finally
\[
 \varphi(H)\ge\varphi(U(m,1.4))
 \quad\Longrightarrow\quad
 h^2-mh-1.4\varphi(H)-W(m,1.4)\ge0.
\]
Indeed at the common contact multiplier \(s_0\) the low row achieves its low maxima everywhere. The other entries of the high row cannot exceed their low maxima, so the high-column difference must be nonnegative there. From 1.4 to \(s_0\) this difference is nonincreasing by the displayed hypothesis.

### 4.1. Close to the axis

For \(x\le.011\), one has \(.6h\le x\le h\) and \(h<.019\). For the upper bound use \(\log(1+h)\ge2h/(2+h)\). For \(h\le.1\), insert \(m\le h^2/3\) and \(\log(1+h)\le h-h^2/2+h^3/3\) to obtain the lower bound. On \([.1,e-1]\) the function \(2h-h^2/3-2.011\log(1+h)\) is positive, since it is positive at .1 and its derivative times \(1+h\) is \(-.011+4h/3-2h^2/3>0\). For \(H\ge e\) use \(s\ge H/\log H\ge e\). These exclude the other cases.

In particular \(m<.003,\ r_c\le.4h^2,\ X^+\le h+.4h^2+1.28h/.6<3.2h\), while \(D=H-U(m,s)\ge h\), \(K^+\le1.85\sqrt m\). Since \(c>.209\) by **weaktest**,
\[
 F_R\le .2+.81\cdot3.2\cdot1.85\cdot.019/(\sqrt3\cdot.209)<.6 .
\]
This covers the first program interval through the binary64 representation of .01.

### 4.2. Directed row checks

The remaining intervals of \(x\) lie on one side of 2. At \(x=2\) take the bound from the closed lower interval. For each trial upper bound on \(F_R\), **weakrow** first removes \(2-2\alpha\) and divides by \(\alpha^2/c_R\), requiring a positive result. **panels** covers prices by the closed intervals from Section 2, using outward rounded ends. **PriceTest** can split any such price interval by bisection. The fixed panel formula needs to hold only on its intersection with the intended exact price range.

* **Cell** bounds the increasing high root at the lower and upper \((x,m)\) corners. It rejects a box only by the necessary conditions above. For instance the last comparison uses the upper \(h^2\), lower \(mh\), lower \(\varphi(H)\), lower \(W(m,1.4)\) and requires the cost hypothesis throughout.
* All three denominators \(D\) increase in \(x,m\). For \(Y=H-U\) this follows from opposite price derivatives and \(H_s=\log H/(2-s/H)\ge1/2,\ U_s=-U\log U/(s-2U)\le1/2\) at \(s\ge2\). For \(\Delta\), the price derivative is \(Y>0\), and the \(s\)-derivative is \(\varphi(H)-\varphi(U)\ge0\). In fact \(m\le 2(H-1-\log H)\le2\varphi(H)\) and \(m\ge2(U-1-\log U)\ge2\varphi(U)\) by the logarithmic mean inequality. The zero-price boundary uses continuity.
* Divide the upper bound for \(X^+\) by this lower denominator. Each price cap uses the higher \(m\), every occurrence of \(x\) in a positive denominator uses the lower \(x\), and the additive \(x\) uses the upper endpoint. For \(J_2+\delta\) use the higher \(m\) throughout except for the reciprocal square root. In **costsec**, the secant of \(W\) increases in price since its derivative is \((q_2-q_{2+y})/y\ge0\). The secant of \(q\) attains its minimum at a price endpoint by the derivative argument at the end of [compression.md](compression.md). Take both lower bounds when \(J=W+q\). If the resulting upper price numerator is nonpositive the positive trial target is automatic. Otherwise multiplication by the preceding positive ratio gives a valid upper bound.
* For fixed first parameters \(F_R\) increases weakly in \(y\) by convexity of \(J\). On a bounded partner interval these checks use the upper \(y\). With a tail partner one may replace \(D_y\) by zero, indicated by an argument above \(10^6\) in **costsec**.

### 4.3. Completing the comparison

For two weak intervals use **twoweak**. The first target is a trial split of \(2-2z(x)z(y)\) and the other target is bounded down from the remaining amount. Both directions must pass **weakrow** on the full box. Otherwise the program subdivides a multiplier interval.

For weak \(x\) and regular \(y=tX\), **mix** tests each endpoint of \(t\), bounding the entire weak interval in \(x\). The reverse direction \(F_R(y,x;m')\) uses **Peak** with the upper \(x\) by monotonicity. Multiply (1) by \(t\). Now \(tF_R(x,tX;m)\) is convex in \(t\), and the reverse direction incurs the single curvature allowance of Section 3.2. Thus at each endpoint subtract from the right side the upper reverse bound and the allowance divided by that endpoint, using \(P\) at the upper \(x\) and both endpoints for \(z(x)\). The resulting target must pass **weakrow**. If the partner is in the tail, use the .481 bound and the constant tail corrections without interpolation. Subdivide on failure. This completes the proof of (1).

## 5. Arithmetic and reproduction

The arithmetic is that of [interval.hpp](../uniform-small/interval.hpp), described in Section 8 of [the relaxed comparison](../uniform-small/relaxation.md). The regular root procedures are the same as there. For weak prices native iterations propose high and low brackets, followed by directed residual signs. For the high, both endpoints are above one, with negative and positive residuals of the high entry equation respectively. For the low, the residual \(\exp(-(m+2-2u)/s)-u\) is positive and negative respectively. At \(m=0,s\ge2\) take \(U=1\). At \(m=0,s=1.4\) use the smaller root as the continuous limit. Every split covers the original interval. Reuse of price cells across dimensions is possible since the stored bounds on \(X^+/D\) and \(J_2+\delta\), and all pruning conditions, are independent of \(k\). The secant subtraction and target comparison are made separately at each visit.

With MPFR, GMP and pkg-config installed, run in this directory.

~~~sh
set -eu
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check"; rmdir "$tmp"' EXIT
for src in strict-charge compression retained; do
    c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
        "$src.cpp" $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
    "$tmp/check"
done
~~~

Optional integer arguments to **retained** select specific \(k\)'s. The [recorded pair run](retained.log) covers all 63 integers and all three stages. It certified 569,694 regular rectangles outside the center, 8,919 regular one-sided tail intervals, 408,850 mixed boxes including the mixed tails, and 23,481 boxes with two weak rows. The last column is a diagnostic margin on the finite noncentral regular rectangles only. This is a written proof with directed interval arithmetic. The computations have not been formalized in a proof assistant.
