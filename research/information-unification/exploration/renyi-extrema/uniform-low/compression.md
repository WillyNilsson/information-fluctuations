# Exact removal of the all-low row and a minimum-price high

This section treats \(7/5\le s_0<2\) in the saturated all-low problem. The identity itself holds in any dimension. The estimates here reduce the problem to pair inequalities with one parameter \(R\in(0,.15]\). The [pair comparison](retained.md) proves the necessary inequalities for every integer \(7\le k\le69\).

## 1. Notation and compressed count

Use [strict-charge.md](strict-charge.md) and its notation \(r=H_a-1,\lambda=\lambda_a,\ d,\ h_0=2-s_0,\ F\), for the least-price column \(a\). Write \(x_a=s_a-2>0\), \(z_y=1-U(\lambda,2+y)\) and \(T_y=W(\lambda,2+y)+d z_y\). Use subscripts \(*\) for the all-low row, so \(z_*=z_{-h_0}\), \(T_*=h_0-F\). Let \(M\) contain all rows except \(0,a\). In \(k+1\) columns there are exactly \(k\) rows in \(M\). Write \(p_i\) for the masses, \(x_i=s_i-2>0\) on the high rows, \(b=E_k-2>0\) for the equal-scale relaxed witness gain and \(b+e=\sum_i p_i(s_i-2)\) for the saturated gain. A competing law has \(e\ge0\). Define
\[
 R=\frac{F}{1+z_*/r},\qquad C_y=R(1+z_y/r)+T_y .
\]
This use of \(R\) is local to the compression argument. The relaxed optimum in \(k\) columns is denoted by \(R(k)\) elsewhere.

The two exact identities from balance and scale stationarity on \(a\) are
\[
 \sum_M p_i(1+z_{x_i}/r)=1-p_0(1+z_*/r),
 \qquad
 p_a x_a=p_0T_*+\sum_M p_i T_{x_i}.
\]
It follows that
\[
 \boxed{\quad v:=\sum_M p_i(x_i+C_{x_i})=b+R+e .\quad} \tag{1}
\]
In Sections 2–4 we establish \(R>0,\ C_y\ge0,\ T_*>0\) for all \(y>0\). Use \(\pi_i=p_i(x_i+C_{x_i})/v\) on \(M\).

At the price \(m=\lambda_i\ge\lambda\) of a retained high, consider one of the following three partner functions \(J\), writing \(U_t=U(m,t)\), \(W_t=W(m,t)\), \(q_t=1-U_t\) and \(Y=H_i-U_{s_i}\), \(\Delta=Y(H_i+U_{s_i}-s_i)\).

| Range | \(J_t\) | \(D\) in \(\mathbb E J=p_iD\) |
|---|---|---|
| \(0<m\le1\) | \(q_t\) | \(Y\) |
| \(1\le m\le 5/2\) | \(W_t+q_t\) | \(\Delta+Y\) |
| \(m\ge5/2\) | \(W_t\) | \(\Delta\) |

The equality in the last heading uses the original law and follows by the two pressure identities in [the endpoint proof](../low/endpoint.tex). Either choice is allowed at a common endpoint. Define
\[
 D_y=\frac{J_2-J_{2+y}}{y},\qquad D_*=\frac{J_{s_0}-J_2}{h_0},
 \quad D_a=D_{x_a},\qquad
 L=D_a+\frac{h_0}{F}(D_*-D_a).
\]
Here \(D\) with no subscript still denotes the high denominator from the table. All these secants are nonnegative, and \(D_*\ge D_y\) for \(y>0\) by Section 4. In particular \(L\ge D_*\). The exact substitution in (1) gives
\[
 \mathbb E J
 =J_2+RL-\sum_M p_i\{x_iD_{x_i}+C_{x_i}D_a+
 R(1+z_{x_i}/r)(L-D_a)\}.
\]
Indeed \(F L=h_0D_*-T_*D_a\). The expression in braces is at least \((x_i+C_{x_i})D_{x_i}\). This follows immediately if \(D_a\ge D_{x_i}\). Otherwise use
\[
 \frac{T_y}{1+z_y/r}\le\frac{T_*}{1+z_*/r},
 \qquad C_y\le\frac{h_0(1+z_y/r)}{1+z_*/r}.
\]
The first inequality holds because \(z_y\le z_*\), \(W/z\) increases with \(z\), and \(T_*>0\). This proves the pressure bound
\[
 \boxed{\quad \mathbb E J\le
 J_2+RL-(b+R)\mathbb E_\pi D_y .\quad} \tag{2}
\]
The choice of partner function is fixed across all partners for a given first row.

For the ensuing pair test put \(X_i=x_i+C_{x_i}\), \(c_R=(b+R)/k\), and let \(\alpha_i\ge0\) depend only on the first row. Then
\[
 b+R=\sum_M p_i\,\frac{c_RD_i}{\mathbb E J_i}
 \ge 2v-v\,\mathbb E_{\pi\otimes\pi}
 \left[2-2\alpha_i+
 \alpha_i^2\frac{X_i(J_{i,2}+RL_i-(b+R)D_{i,y})}{c_R D_i}\right].
\]
Here \(D_i\) means the first-row denominator and \(D_{i,y}\) its partner secant. This is the tangent inequality at \(\alpha_i X_i\), summed using (2). Therefore a strict upper bound of one on the expectation in brackets suffices for exclusion.

## 2. Scalar estimates

The following bounds hold with the notation of Section 1. All finite decimals in the inequalities are exact.
\[
 \begin{split}
 &0<R\le\min\{.15,\ .125+.028\lambda,\ .72\max(\lambda,.003),\ 1.2\lambda\},
 \quad 0<x_a\le1.5,\quad 0<T_*,
 \quad T_*(h_0+x_a)\le5.6F,\\
 &0\le C_y\le R+\min\{3.2R/y,\ .23/(y+.6),\
                         (.08+.5\lambda)/(y+.6)\}\qquad(y>0).
 \end{split} \tag{3}
\]
The price estimates are
\[
 \begin{array}{c|c}
 \text{range} &\text{upper bound}\\ \hline
 0<m<.025 &RL\le .85\sqrt m\\
 .025\le m<.08 &RL\le\min(.38\sqrt m,.062/\sqrt m)\\
 .08\le m\le1 &RL\le\min(.27\sqrt m,.062/\sqrt m)\\
 1\le m\le 2.5 &L\le1.84\\
 2.5\le m\le10 &L\le1.70\\
 3\le m\le10 &L\le1.62\\
 7\le m\le10 &L\le1.43\\
 10\le m &L\le1.32
 \end{array} \tag{4}
\]
Use the appropriate function \(J\) at shared endpoints. For \(J=q\) we also have
\[
 RL\le
 \begin{cases}
 .05+.65R&.08\le m\le.25,\\
 .04+.58R&.25\le m\le.35,\\
 .03+.52R&.35\le m\le.6,\\
 .03+.35R&.6\le m\le1.
 \end{cases}\tag{5}
\]

The price floors we need are \(m>3,7,10\), respectively for \(x_i\ge4,5,6\). To see this, \(A=H_i+U(m,s_i)-s_i\) equals the ratio of the two pressures, hence \(A\le m+.6\). On a high partner the low quotient is at most \(m\) and on row zero it is at most \(m+h_0\), by \(W_{s_0}\le W_2+h_0\varphi(U_{s_0})\), \(\varphi(U_{s_0})\le q_{s_0}\). For \(s\ge6\) the high root exceeds \(s\), by testing there. Thus \(A-m\) decreases with \(m\) and increases with \(s\), since \(H_m=1/(2-s/H)<1\), \(H_s=\log H/(2-s/H)>1\), and the low root decreases in price and increases in \(s\). The derivative inequality follows by splitting \(6<H<e^2\) and \(H\ge e^2\). The directed code checks \(A-m>.6\) at \((s,m)=(6,3),(7,5),(8,7)\). To improve the last two floors, bound every low quotient by the one at \(1.4\), using monotonicity from [strict-charge.md](strict-charge.md). Thus with \(u=U(m,1.4)\) we have
\[
 A-m\le m u/(1-u)+.6-(1-u).
\]
For \(5\le m\le7\) one has \(u<.008\), giving \(A-m<-.33\). This contradicts \(A-m>-.25\) at \((7,7)\) and monotonicity if \(s\ge7\). For \(7\le m\le10\) the bound \(u<.002\) gives \(A-m<-.37\), contradicting \(A-m>-.35\) at \((8,10)\) if \(s\ge8\). The root inequalities and the lower bounds at these points are checked by **main**.

## 3. Proof of (3)

For \(s_0\ge1.4\) one has \(H_a<18\) by the unsigned argument in [the low-support review](../low-support-review.md). In addition to the constraints in the strict charge calculation, the reverse switch on the low row gives \(\varphi(1+z_*+\lambda)\ge\varphi(1-z_*)\), and therefore \(z_*^2\le3\lambda\). For completeness, if the equal-cost high is \(1+w\), comparison gives \(w\le\lambda+z_*\). Also \(w-z_*\ge z_*^2/3\), since \(\varphi(1+z+z^2/3)\le\varphi(1-z)\). Indeed the derivative of the cost difference, low minus high, is
\(-\log(1-z)-(1+2z/3)\log(1+z+z^2/3)\). Its derivative is positive by using \(\log(1+z+z^2/3)\le z\), which follows by the exponential series, and multiplying by \((1-z)(1+z+z^2/3)\).

For \(r\le1/16\) put \(w=z_*/r\). From [the strict charge proof](strict-charge.md), \(1\ge w\ge1-.685r>.957\), \(F>.17r^2\). The upper bound \(z_*\le r\) follows from the cost comparison with the high. Write \(\tau=\lambda/r^2\), so \(w^2/3\le\tau\le1/3\). Use that proof's functions \(B,L(\cdot)\) and scalar \(C=r-x_a-\lambda/r\), distinct from the partner quantities \(C_y\). The series bounds there imply
\[
 \frac{x_a}r=1-2r L(-r)-\tau r/\log(1+r)\le1-\tau,
 \quad C\le r^2/3,\quad B(z_*)\le .36r^2,\quad d>0.
\]
The lower bound on \(d=x_a/r-C\) uses \(r/\log(1+r)\le1+r\). Thus \(0<T_*/r\le w(1-w^2/3)+.36r^2<.669\), \(h_0/r=w+B(z_*)/r-\tau/w\le .690\) and \(x_a/r<.696\). These suffice for the bound involving \(5.6F\). Moreover
\[
 F=(1+w)[C+(\lambda/r)(1-1/w)]+(1-z_*)[B(z_*)-C]
 \le (2/3+.36)r^2,
\]
giving \(R<.0021\). Also \(R\le\max(C,B(z_*))\le .36r^2\le1.2\lambda\), since the coefficient of \(\lambda/r\) is nonpositive and \(\tau\ge.957^2/3>.30\). For the partner, \(T_y>0\), \(yT_y\le1.5F\), \(yz_y\le\lambda\), so \(y(C_y-R)\le3.2R\). Also \(z_y\le\sqrt\lambda\), \(T_y\le(1+\lambda)z_y\) and \(R/r\le .034\), which give both remaining estimates for \((y+.6)(C_y-R)\).

For \(1/16\le r\le17\) the program [compression.cpp](compression.cpp) covers \(r,\tau\) by closed boxes with \(\tau\in[0,1/3]\). As in the strict charge proof, it first applies the three price ceilings, obtains \(C\) via \(L(-r)\), bounds \(d\) at the opposite diagonal corners and uses \(x_a=r(C+d)\). The upper endpoint for \(z_*\) is certified by at least one of the following alternatives at the proposed \(z\), with the upper \(r,\lambda\):
\[
 \varphi(1-z)>\varphi(1+r),\qquad
 \varphi(1+z+\lambda)<\varphi(1-z),\qquad
 (\lambda+2z)/[-\log(1-z)]<1.4.
\]
The middle comparison persists at larger \(z\), since the cost difference, high minus low, starts nonnegative and has derivative \(\log((1+z+\lambda)(1-z))\) changing sign only from positive to negative. For the lower endpoint the two tests are \(B(z)<C\) and failure of the common low contact as in [strict-charge.md](strict-charge.md). The same tests at the upper endpoint can reject a box.

The interval in \(z\) may itself be subdivided. Write \(h(z)=z+B(z)-\lambda/z\), with \(h_0=h(z_*)\). This function increases in \(z\) and decreases in price. For \(F(z)=h(z)-z(B(z)+d)\) use the monotonicity check in **tail**. In the notation of the strict charge proof, \(g(v)=(1+v)(\lambda+2\varphi(e^{-v}))/v^2\) is at least one for \(v\le1\) and decreasing for \(v\ge1\). Whenever the upper \(v\) exceeds one the code verifies \(g(v)\ge d\) at that endpoint with the lower price and upper \(d\). Thus \(F\) increases throughout the tested interval and decreases in the two scalar inputs \(\lambda,d\). This encloses \(F\), and hence \(R,T_*\). On these boxes the program verifies \(R\le.72\lambda\), implying both proportional bounds in (3). Besides the explicit comparisons in (3), it checks
\[
 d+\lambda/2+R(1+1/r)\ge0,
\]
which gives \(C_y\ge R(1-z_y)\) because \(W/z_y\ge\lambda/2\). The partner check uses the slab formulas of [the original charge proof](../low/charge.md) with \(d+R/r\) in place of \(d\). Thus \(C_y-R=z_y(B+d+R/r)\) and \(y(C_y-R)=G(B+d+R/r)\). Use the left endpoint of each deficit slab for \(G\) and the right for \(B\) and for the extra \(.6 z_y\). Nonpositive upper bounds on \(G\) or the second factor need no test.

## 4. Proof of the secant property and (4)–(5)

Put \(u=U(m,t)\), \(v=-\log u\), \(d_t=t-2u>0\). Differentiation gives
\[
 W_t''=\frac{u v^2}{d_t},\qquad q_t''=\frac{u v(2d_t-tv)}{d_t^3}
\]
where the derivatives here are in \(t\).

For the last two functions \(J=W+jq\) in the table (\(j=1,0\)), the code **curve_piece** verifies convexity on \([1.4,8]\) when \(j=1\). Above 8 the second term is nonnegative since \(v\le4.5/8\) and \(d_t\ge t-2\). The \(j=0\) case is immediate. Convexity yields \(D_*\ge D_y\) and
\[
 L=D_*+\frac{T_*}{F}(D_*-D_a)
 \le \frac{J_{1.4}-J_2}{.6}+2.8\sup_{1.4\le t\le3.5}J_t''.
\]
Indeed \(D_*-D_a\) is the difference of two integral averages of \(-J'\) and is at most \((h_0+x_a)\sup J''/2\). The code bounds \(J_{1.4}\) at the larger price and \(J_2\) at the smaller price since both are increasing in \(m\). It verifies the displayed upper bound against (4) on \(1\le m\le36\). For \(m\ge36\), \(j=0\), \(v\ge36/3.5>10\), \(u\le e^{-10}\), and \(u v^2\le100e^{-10}\). Thus the first term is at most 1 and the second is below .02.

Now take \(J=q\), \(0<m\le1\). The factor \(v(2d_t-tv)=(2-v)(m+2-2u)-4uv\) decreases strictly in \(v\) since its derivative is \(-m-2\varphi(u)\). Hence the sign of \(q_t''\) can only change from negative to positive as \(t\) increases. At \(t=2\) it is positive since \(v<1.2\) by the entry equation and \(2-2e^{-v}>v\) there by concavity. We therefore have \(D_y\le-q'_2\) on positive arguments. Also \(D_*\ge-q'_2\) if the tangent at two lies below \(q_{1.4}\) at \(1.4\). Indeed \(q\) minus the tangent is nonnegative on the convex part and its minimum on the concave part is attained at one of the endpoints.

For \(m<.025\), \(q_{1.4}>.5\) by testing the entry equation there and \(q_2\le\sqrt m\). Thus \((q_{1.4}-q_2)/.6>.5\ge -q'_2\). For larger prices **secant_walk** checks
\[
 (q_{1.4}-q_2)/.6\ge -q'_2=-U_2\log U_2/(2-2U_2)
\]
using the upper price on the left and the lower on the right. For these monotonicities the right side increases in \(U_2\). Also
\(\partial_t(u/d_t)=u(tv-d_t)/d_t^3\ge0\) for \(t\le2\), since \(v\ge1-u\). As \(\partial_m q_t=u/d_t\), the difference \(q_t-q_2\) decreases with price when \(t<2\).

It remains to check the first three bounds of (4) and all of (5). In this case
\[
 RL=\frac{q_{s_0}-q_2-T_*D_a}{1+z_*/r}.
\]
For \(m<.025\), the reverse switch gives \(q_{s_0}\le\sqrt{3m}\), and \(q_2\ge .9\sqrt m\) follows from \(m=2[-\log(1-q_2)-q_2]\le q_2^2/(1-q_2)\). These prove the first line. If \(r\le1/16\) and \(m\ge .025\), then \(RL\le h_0/(1+z_*/r)<.023\) using \(|q'_t|=uv/d_t\le1\) for \(t\ge1.4\) on this price range. In fact this last bound holds for every positive price and multiplier because \(tv=m+2-2u\), so \(v d_t=m+2\varphi(u)\ge u v^2\), the latter inequality following from \(2e^v\ge2+2v+v^2\).

On the remaining domain **fill_panel** tabulates directed bounds over price intervals \([a,b]\subset(0,1]\) covering \([.025,1]\). For \(q_{s_0}-q_2\) use the lower price and round \(h_0\) upward in multiples of \(1/512\). For the lower bound on \(D_a\) first round \(x_a\) upward in multiples of \(1/256\), valid by convexity for \(t\ge2\). Then take the smaller of the two secants at the price endpoints. To justify this, for \(t>2\) the sign of \(\partial_m(q_2-q_t)\) is the sign of \(tU_2-2U_t\), which can change only from positive to negative. Indeed \(U_t/U_2\) increases with \(m\) because \(d_t\) increases in \(t\ge2\), as \(d_t'=1-2uv/d_t\ge0\) by \(u(1+v)\le1\). These bounds enclose \(RL\) from above. The target uses the lower price in the square-root term and the higher price in the reciprocal term. For (5), take the smallest affine bound in force on any part of the price interval, including endpoints. On \(r\le1/16\) all these bounds follow from the preceding estimate of .023. Every interval intersecting \(m\ge\lambda\) is included. This completes the proof.

## 5. Arithmetic and reproduction

[compression.cpp](compression.cpp) uses the interval arithmetic from [the relaxed certificate](../uniform-small/interval.hpp), including the optional MPFR mode. The normal mode requires round-to-nearest IEEE binary64 with gradual underflow and no contraction. Logarithms and exponentials are directed by MPFR in both modes. Candidate low roots and square roots are used only after residual tests. For the former, \(\exp(-(m+2-2u)/t)-u\) is positive at zero and negative at one, with a unique root in between. All splits use shared dyadic endpoints.

~~~sh
set -eu
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check"; rmdir "$tmp"' EXIT
c++ -std=c++17 -O2 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math \
   compression.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$tmp/check"
"$tmp/check"
~~~

The [recorded run](compression.log) used 43,014 closed boxes in the high parameters. The diagnostic totals for the subsidiary tests include checks made on boxes that were subsequently subdivided. All acceptance tests use interval endpoints before printing.
