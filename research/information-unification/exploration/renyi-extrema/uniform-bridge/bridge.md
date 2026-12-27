# A centered exclusion of the supported all-low case

**Result.** For \(220\le k=d-2\le422\), assume the signed mass bounds (1) below. A reduced saturated optimizer in \(n=k+1\) columns cannot have a supported all-low row. This is a finite computer-assisted argument. It uses the centered comparison for the relaxed optimum and the least-price deletion method. Its signed input and the exclusion of saturated laws without an all-low row are separate questions.

## 1. Inputs and prices

Write \(b=R(k),\ c=b/k\), and \(X\) for the value of \(s-2\) at the symmetric high in [the relaxed proof](../uniform-small/relaxation.md), Sections 1 and 4. The balanced law with slack there gives \(K_1(d)\ge2+b\) by splitting its slack row in one quadratic coordinate. The proof below actually needs just this witness and feasibility for the relaxation after deletion.

Use the notation and dimension-independent reductions of [the support audit](../support-audit.md), [the endpoint theorem](../low/endpoint.tex), Sections 1–3, and [the short-band proof](../uniform-low/short.md). Row zero has mass \(p_0>0\) and multiplier \(\sigma=s_0<2\). Each other row has positive mass \(p_i\), multiplier \(s_i>2\), and a unique high in its own column. Write \(x_i=s_i-2,\ \gamma_i=p_ix_i,\ E=p_0(2-\sigma)\). The required signed inputs are
\[
 E\le .32,\qquad
 p_0\le\begin{cases}
 (.72+1.30\sigma)/(6.15+.16\sigma)&\sigma>0,\\
 (.72-.10w)/(6.15+1.04w)&\sigma=-w\le0 .
 \end{cases} \tag{1}
\]
The bound on \(E\) is a separate hypothesis. For instance the short-band signed argument with intercept .65, slopes .30 and .90, common coefficient \(\alpha\in[.13,.16]\), and \(.65+\alpha B_*\ge6.30\), implies all of (1). Indeed its mass bound is
\((.65+1.30\sigma)/(6.30+.14\sigma)\) or \((.65-.10w)/(6.30+1.03w)\) at worst. Compare denominators on \(0\le\sigma<2,\ 0\le w<6.5\), and test the two quadratic discriminants after multiplying by \(2-\sigma\).

At each column price \(\lambda>0\) let \(U_t=U(\lambda,t)\) be the low root, defined as zero at \(t\le0\), \(z_t=1-U_t,\ W_t=\lambda-(t-2)z_t-z_t^2\). Suppress the high index and write \(H=1+r,\ u=U_s,\ A=H+u-s,\ X_H=H-u,\ \Delta=X_H A\). We have
\[
 2r-s\log H=\lambda,\quad
 P=\sum_jp_j W_{s_j}=p_i\Delta,\qquad
 P'=\sum_jp_j z_{s_j}=p_iX_H,\qquad A=P/P'.
\]
Here \(x<r,\ \lambda\le r^2/3,\ \lambda\le H-2\) for the last bound when \(H\ge e\). If \(\sigma\le0\) then \(H\ge e,\ \lambda\ge e-2>.718\) in all columns. At a least price \(a\), \(\lambda_a\le x_a\). The Jensen bound and the witness give \(2+b\le\bar s=\sum p_i s_i\le n^2/\varphi(n+1)\le423^2/\varphi(424)<84\). Also \(\gamma_i<2/3\), since \(p_iH_i\le1\) and \((H+3)\log H>3(H-1)\) for \(H>1\) by minimizing the derivative at 3.

For \(J=A-\lambda\) use the quotient bounds in [the price range proof](../low/range.md). If \(\sigma\ge0\), \(J\le1\). Otherwise
\[
 J\le\frac{(1+w)p_0}{p_0+.778\lambda/(84.32+\lambda)}
\]
by Jensen applied to \(z_t\ge\lambda/(\lambda+t)\) for positive \(t\), using \((1-p_0)^2>.778\) and \(\bar s+p_0w\le84.32\). Each pair \((l,j)\) below guarantees \(J<j\) for \(\lambda\ge l\) in this latter case.
\[
 \begin{array}{c|rrrrrrrrr}
 l&.718&.78&1&1.5&3&5&6&7.5&34\\ \hline
 j&4.50&4.40&4.10&3.57&2.70&2.10&1.91&1.70&1
 \end{array}
\]
[closure.py](closure.py) tests negativity of the discriminant of
\((1+w-j)(.72-.10w)-.778jl(6.15+1.04w)/(84.32+l)\).
If \(1+w\le j\) the bound already holds.

At \(s\ge6\), the high has \(H>s\), and \(J\) increases with \(s\) and decreases with price. Indeed \(H_s=\log H/(2-s/H)>1\), by separating \(H\ge e^2\) and \(6<H<e^2\), while \(H_\lambda<1,\ U_s\) increases with multiplier and decreases with price. The test \(J(6,.7)>1\) therefore gives \(\lambda>.7\) for such a high. The code **high_low** supplies directed lower bounds on both roots by residual signs. For each of the first seven intervals it checks \(J(9.5,l_{\rm next})>j\), also sufficient at smaller prices if \(\sigma\ge0\). If \(s_a\ge9.5,\lambda_a\ge7.5\), then \(H_a>18\), and \(\lambda_a\le x_a\) implies \(s_a\ge 2H_a/(1+\log H_a)\) and \(u_a>1/e\). Thus
\[
 J\ge H_a(\log H_a-3)/(\log H_a+1)+2+u_a>1.70.
\]
We conclude \(s_a<9.5\).

For \(s\ge20\), \(H-s(\log H-1)=u+2-J>-2.50\) gives \(H>2.95s\) by testing at \(s=20\) on the increasing branch in \(H\). Thus \(\lambda>34\), improving \(J\le1\) and \(\lambda>37\). For \(s\ge30\), testing \(H=3.74s\) at 30 now gives \(H>3.74s,\lambda>81\), and
\[
 x^2/(c\Delta)<1/(.16\cdot3.5\cdot2.5)<.72
\]
since \(\Delta=H(H-s)+u(s-u)\), \(c>.16\). The ratio tests persist for larger \(s\) since \(s(z+1-\log(zs))\) decreases there for each fixed ratio \(z\).

## 2. A centered pair inequality with losses

Write \(D_t=(W_2-W_t)/(t-2)\) with the continuous value at two. For \(x,y\ge4,\ \lambda\ge.7\) set
\[
 F(x,y;\lambda)=\frac{x}{c\Delta(x+2,\lambda)}
  \left[W_2-bD_{y+2}+.32\,\mathbf1_{x\le28}\right].
\]
Here \(r=x/X,\ t=y/X\) are normalized variables unrelated to the high displacement in Section 1. Set \(z(r)\) equal to the correction in [the relaxed proof](../uniform-small/relaxation.md), Section 5, multiplied by .80 for \(k<280\) and .74 otherwise. Thus the unscaled values at
\[
 .125,\ .25,\ .375,\ .5,\ .625,\ .75,\ 1,\ 1.25,\ 1.875,\ 2.5,\ 3.75,\ 6.25,\ 8.75
\]
are respectively \((-450,-380,-315,-226,-154,-85,0,50,118,145,160,170,170)/1000\). Define \(g(r)=0\) up to \(17/16\), \(g(r)=.16\) from 16 onward, with intermediate knot values \(.16(1-1/r)^2\) at
\[
 1.125,\ 1.1875,\ 1.25,\ 1.375,\ 1.5,\ 1.625,\ 1.875,\ 2.5,\ 3.75,\ 6.25,\ 8.75 .
\]
Interpolate both functions linearly in \(1/r\), holding end values constant outside the knots. Put
\[
 \eta=.006,\quad f(r)=\frac{(1-1/r)^2}{\max(1,1/r)},\quad \ell=\eta f,\quad \kappa=.068.
\]
Let \(J_*\) indicate \(x\le18,\ .625\le t\le1.625\) or the reverse. The comparison for independent prices \(\lambda,\mu\ge.7\) is
\[
 \begin{split}
 F(x,y;\lambda)+F(y,x;\mu)
 \le{}&2+g(r)(b/y-1)+g(t)(b/x-1)\\
 &-2z(r)z(t)-\ell(r)-\ell(t)-\kappa J_* . \tag{2}
 \end{split}
\]

[bridge.cpp](bridge.cpp) uses the centered witness, Hessian, price and interpolation tests in Sections 4, 6 and 7 of the relaxed proof with the following changes.

* At the center \(p=r-1,\ q=t-1\), subtract \(.0061(p^2+q^2)/2\) from the polynomial \(T\) in each orientation. This covers \(\ell(r)+\ell(t)\) because \(f(r)\le p^2/(1-.005)\) on that square. The factor \(w\) for the frozen product of central slopes is scaled in both orientations. Neither change alters the vanishing constant and linear terms. Here \(g=0\) and neither indicator applies. The left price endpoint is lowered to the binary64 constant representing .7, slightly below \(7/10\).
* Outside the center the extra .32 is constant on a charged slab. It leaves price derivatives and the convexity of \(y[W_2-bD_{y+2}+.32]\) in \(y\) unchanged. On the full ray \(W_2+.32\le\lambda\) since \(U_2<.4\) already at .69. The direct price fallback uses \(H>e^2\) only for \(\lambda\ge4\), where \(s\ge5.99\) suffices. The high threshold tests used in interpolation hold already at .69 by [closure.py](closure.py). In [interval.hpp](interval.hpp) the low fixed point has Lipschitz bound \(\sup_{s\ge2}(2/s)e^{-.69/s}<.75\), so four times the residual suffices. At prices at least three, the previous \(3/2\) factor still works.
* The grid includes all knots and upper roundings of \(28/X\) and \(18/X\). Each charged slab pays the extra amount on its entire closure, which also handles shared boundaries. After multiplying by \(rt\), the right side is separately concave because \(r\ell(r)\) is convex. Thus the same bilinear chord estimate works with the two losses subtracted at the corners. The finite tail proof uses \(F\le x\lambda/(c\Delta)\) and bounds the loss of each infinite argument by \(\eta\). Crossing is impossible there. The code **smooth** certifies the price bound for the other orientation globally by the unchanged curvature test.

## 3. Removing the least price and bounding extra small highs

Let
\[
 M=\{i\ne0,a:s_i\ge6\},\quad J_0=\{i\ne0,a:s_i<6\},\quad N=|J_0|,
 \quad q=1-\sum_M p_i,\quad I=\sum_M p_i/x_i,
\]
\[
 e_0=\bar s-2-b\ge0,\quad\delta=\gamma_a+\sum_{J_0}\gamma_i-E,\quad
 v=\sum_M\gamma_i=b+e_0-\delta,\quad \pi_i=\gamma_i/v.
\]
We have \(\delta\le7.5(q-p_0),\ v\ge b-7.5>0\). Put \(G=\mathbb E_\pi g(x/X)\).
At price \(\lambda_a\) write \(T(t)=W_t+d z_t\) with
\(d=(x_aH_a+\lambda_a-r_a^2)/r_a\) and \(r_a=H_a-1\). The [charge lemma](../low/charge.md) and support audit give \(T(s_i)\le\min(.235,.16/x_i)\) and
\[
 \delta\le\sum_{J_0}p_i(x_i+T(s_i))+\mathcal L,\qquad
 \mathcal L=\begin{cases}
 .16I&H_a\ge15/8,\\
 .125I+.02p_0&H_a<15/8.
 \end{cases} \tag{3}
\]
In the second case \(p_a>p_0/3\) by the dimension-independent argument under “An improvement in the small-high case” of [the short-band proof](../uniform-low/short.md).

The extra high estimate is
\[
 p_i[x_i+T(s_i)-G(b-x_i)]<C\qquad (i\in J_0). \tag{4}
\]
The following strict lower bounds on \(b,b/X,X\) are checked for every integer \(k\) by [closure.py](closure.py) against the root enclosures.
\[
 \begin{array}{c|rrrr}
 k&b_0&\beta&X_0&C\\ \hline
 220\text{–}249&38.8&.792&48.9&.166\\
 250\text{–}299&43.2&.805&53.6&.161\\
 300\text{–}422&50.5&.824&61.2&.155
 \end{array}
\]

To prove (4), set \(R=17X/16\) and \(d_0=\sum_{\rm high}p_i\min(1,x_i/R)\). Since omitted highs all have \(x_i<R\) and the total high weight in \(\gamma\) units is at least \(b\),
\[
 d_0\ge(b/X)\mathbb E_\pi\min(16/17,X/x).
\]
For each positive slope \(j\) in **audit** of [weak.cpp](weak.cpp) take the lower intercept \(L=\inf_{r>0}\{\min(16/17,1/r)+jg(r)\}\). It suffices to use the \(g\) knots and infinity by affinity in \(1/r\). Thus \(d_0\ge\beta L-\beta j(bG)/b_0\), trivially if the right side is negative.

At each price use the chords in Section 3 of the endpoint theorem. With \(U^*=W,\ F^*=\lambda^2/(2R),\ B=\Delta\), or \(U^*=z,\ F^*=\lambda/R,\ B=X_H\) for \(\lambda\le1.5\), they give
\[
 p_i B\le(1-d_0)U^*_2+d_0 F^*+p_0(U^*_\sigma-U^*_2).
\]
Subtract the unused part of the chord at row \(i\) by adding \([(1-x_i/R)U^*_2-U^*_{s_i}]_+\) to \(B\). For any common upper bound \(Z\) on deficits, balance also gives
\[
 p_i[r_i+Z(1-x_i/R)]\le(1-d_0)Z+\lambda/R.
\]
Indeed \(z_t\le Z(1-\min(1,(t-2)_+/R))+\lambda/R\) for every row. For \(0<t-2<R\) this follows by combining \(z_t\le Z,\ z_t\le\lambda/(t-2)\), or by separating \(Z\le\lambda/(t-2)\) and its reverse.

Use \(Z=1\) or a directed test \(\varphi(1-Z)>\varphi(1+Z+\lambda)\). To justify this test, let \(\varphi(1+\delta(z))=\varphi(1-z)\). Then \(\delta(z)-z\) increases since \(1+\delta(z)<1/(1-z)\) by \(\varphi(1/q)>\varphi(q)\) for \(0<q<1\). Switching the low to the high mate forces \(\lambda\ge\delta(z)-z\). At prices below .718 one also has
\[
 A\le W_\sigma/z_\sigma\le\lambda/Z+2-Z-(\lambda+2Z)/[-\log(1-Z)]
\]
with value \(1+\lambda\) at one, by monotonicity of the low quotient in price and deficit (support audit).

The remaining tests follow the short-band argument. For \(r\le1/32\) use \(p_i\le1/2,\ x_i<r\). At \(r\ge1/32,\lambda\le2^{-18}\) the bound \(z_t\le\sqrt{3\lambda}\) gives \(p_i(x_i+.235)\le\sqrt{3\lambda}(1+.235/r)<.029\). For \(H\ge e\) we have \(H\le s\log H\), hence \(H<32\) at \(s<6\). Cover \([1/32,31]\times[2^{-18},32]\) in displacement and price by closed boxes. In **envelope**, split \([-8,0]\) in steps of \(1/64\) and \([0,2]\) in steps of \(1/128\), applying (1). Discard negative multipliers when the price is below .718 and boxes below \((\lambda_{\rm lo}+2Z)/[-\log(1-Z)]\) when \(Z<1\). The difference \(W_\sigma-W_2\) increases in price by its derivative \(z_\sigma-z_2\). For deficits use opposite endpoints. At prices above five the coarse bounds .32 and one suffice. Low roots use residual signs.

For each line, when its substitution gives an upper bound, the product in (4) is at most a concave quadratic in \(bG\) divided by a positive lower bound on the denominator, provided its bracket is positive. Here \(x+\min(.235,.16/x)\) increases and \(1-x/b\ge1-x/b_0\). At \(bG\ge5\) the bracket is nonpositive. Otherwise maximize on subintervals of \([0,5]\) by endpoints and the vertex. The directed tests accepted 1,715, 1,405 and 904 leaves.

## 4. Counting and moments

Write \(\bar D=\mathbb E_\pi D_{s_i}\) at each retained price. Exactly
\[
 P-W_2+b\bar D=-e_0\bar D+E(D_\sigma-\bar D)
  +\sum_{j\in J_0\cup\{a\}}\gamma_j(\bar D-D_{s_j}).
\]
The secant \(D\) decreases in \([0,1]\), so the \(J_0\) terms are nonpositive. If \(x_a>4\), \(D_{s_a}\ge(4/x_a)\bar D\) by monotonicity of \(W_2-W_t\). Thus the error is at most \(.32(1-\bar D)+(14/45)\bar D\le.32\).

For \(s\ge30\), write \(\rho_t=1-D_t,\ \bar\rho=1-\bar D\). From \(U_{9.5}\le e^{-81/9.5}\) and the formula for \(W\),
\(\rho_{9.5}\le(19/15)e^{-81/9.5}\). If \(\bar\rho\le\rho_{9.5}\), the two potentially positive contributions total at most \(E\bar\rho+\gamma_a(\rho_{9.5}-\bar\rho)\le(2/3)\rho_{9.5}\). Otherwise bound all removed terms together by \(E\rho_{9.5}+\delta(\rho_{9.5}-\bar\rho)\). Thus throughout this range the error is at most
\[
 (2/3)\rho_{9.5}+(-\delta)_+.
\]
After summing with coefficients \(p_i x_i^2/(c\Delta_i)\) on that set, it costs at most \(.00013+.72(-\delta)_+\).

Set
\[
 S_2=\sum_M c(1-\gamma_i/c)^2,\quad D_1=v\mathbb E_\pi\ell(x/X),\quad
 D_*=\kappa v\pi(x\le18)\pi(.625\le x/X\le1.625),
\]
\[
 U_*=S_2+D_1+D_*+v(\mathbb E_\pi z(x/X))^2 .
\]
Since \(|M|=k-N\), the exact square identity gives
\[
 b-Nc=2v-v\mathbb E_\pi[xP/(c\Delta)]+S_2.
\]
Average (2) over two independent draws from \(\pi\) using their own prices. Substitution gives
\[
 U_*+e_0+Nc+G(bq+e_0-\delta)
 \le\delta+.00013+.72(-\delta)_+ .
\]
The coefficient of \(G\) dominates \(\sum_{J_0}p_i(b-x_i)\). If \(\delta\ge0\), use (3) and (4). Otherwise simply drop the \(G\) term. In both cases
\[
 U_*+e_0+N(c-C)+.28(-\delta)_+\le.00013+\mathcal L . \tag{5}
\]

Here is the quantitative use of the centered product in (2). Write \(w=1/r,\ \sigma_c=.20\) for \(k<280\) and .185 otherwise. On every knot interval
\[
 |w-1+z(r)/\sigma_c|\le .001+f(r).
\]
This follows from two quadratic inequalities in \(w\) after multiplication by \(\max(1,w)\). The script tests both endpoints and the minimum when interior, including the two unbounded ends of the original domain. Suppose the left side of (5) is at most \(U\). With \(V_0=b-7.5\), \(V_0\le v\le b+U/.28\), Young's inequality gives
\[
 |\mathbb E_\pi w-1|\le d_0'=.001+\frac{\eta}{4\sigma_c^2}+\frac{U}{\eta V_0}.
\]
Indeed \(|\mathbb E_\pi z|/\sigma_c\le\eta/(4\sigma_c^2)+(\mathbb E_\pi z)^2/\eta\). As \(\mathbb E_\pi w=X(1-q)/v\),
\[
 q\ge q_0=\max(0,1-(b+U/.28)(1+d_0')/X),\qquad
 q\le 1-(b/X)(1-d_0')+7.5(q-p_0)/X.
\]
When \(H_a<15/8\), use \(q-p_0\ge p_a>p_0/3\), giving
\[
 p_0\le P_0=\frac{1-(b/X)(1-d_0')}{1+(1-7.5/X)/3}.
\]
Also \(D_1\ge\eta X\sum_M p_i(1-x_i/X)_+^2\). For \(x_i\ge m\) this gives
\[
 I\le I_0=(1-q_0)/X+\frac1X\sqrt{(1-q_0)U/(\eta X)}+\frac{U}{m\eta X}
\]
by expanding \(1/x=1/X+(1-x/X)/X+(1-x/X)^2/x\) below \(X\) and bounding \(1/x\le1/X\) elsewhere.

From \(I\le1/4,\ p_0<1\), start at \(U=.055\). Iterate \(U\gets .00013+\max(.16I_0,.125I_0+.02P_0)\) sixteen times with \(m=4\), rounding roots and outputs up to units of \(10^{-9}\). The script tests \(c-C-U>.00025\), so \(N=0\). A row with \(x_i\le18\) now forces
\[
 D_1+D_*\ge\min(.147\eta V_0,\kappa\gamma_i)
\]
by averaging over the central interval and its complement, where \(f\ge.147\). With its own square this costs at least \(\min(.147\eta V_0,c\kappa(1-\kappa/4))>U\), impossible. Thus every retained \(x_i>18\). Iterate sixteen more times with \(m=18\). The checks give \(q>4.3I,\ \gamma_i>.11\), the latter by the square remainder.

## 5. Scale and deletion

Write \(a_i\) for the column scales and \(S=\sum_M a_i\). For \(s\ge20\),
\[
 x/\varphi(H)\le .061+.064(1-x/X)_+,\qquad x/\varphi(H)\le .108 .
\]
Use \(H/s>3.2,3.6,4\) starting at \(s=20,28,38\) respectively by the same ratio test as in Section 1 with \(J\le1\). On each interval the upper bound \((1-2/s)/[z(\log(zs)-1)]\) decreases for the corresponding ratio \(z\), since \(2\log(zs)<s\). Compare at the lower endpoints with the target at the opposite endpoints, using \(X>48.9\). Then \(a_i\le1/\varphi(H_i)\) and
\[
 1/\varphi(H_i)=\left(\frac{p_i}c+\frac{c-\gamma_i}{c x_i}\right)\frac{x_i}{\varphi(H_i)} .
\]
Apply Cauchy–Schwarz to both corrections, using \(\sum_M 1/x_i^2\le I/.11\). The script verifies
\[
 S\le\frac{.061(1-q_0)+.064\sqrt{(1-q_0)U/(\eta X)}+
            .108\sqrt{UcI_0/.11}}{c}<.39.
\]

We can now apply exactly the deletion estimates at the end of [the short-band proof](../uniform-low/short.md), since \(S<.46,\ s_a<12\), and every retained price exceeds 37. In brief, compare the costs of rows \(a,0\) to obtain \(H_a<3,\ s_a<4\). The absolute derivative of each retained low cost on \(0<t\le4\) is at most .0021, and below zero that cost is constant. This gives
\[
 0<r_a<1.73,\quad 0<z=1-U(\lambda_a,\sigma)\le\min(1,r_a),\quad
 \varphi(1+r_a)-\varphi(1-z)\le .009r_a^3.
\]
Balance implies \(p_ar_a\le p_0z+\lambda_a I\), hence
\(4.3I<q=p_a+p_0\le2p_0+r_a I/3\), which yields \(I/p_0<.54\). The [scalar deletion inequality](../low/deletion.md) now gives negative gain in column \(a\). Removing it leaves a balanced law feasible for \(R(k)\) with gain strictly above \(b\), a contradiction.

## 6. Replay and scope

Use C++17, pkg-config, MPFR, GMP and Python 3. Keep the adjacent [support checker](../support-check.cpp) and [rational logarithm bounds](../all-d/crossover.py) in place. The interval arithmetic model is that of [the relaxed proof](../uniform-small/relaxation.md), Section 8. The weak-row checker always uses directed MPFR operations. The pair checker uses adjacent binary64 endpoints for basic arithmetic and directed MPFR transcendental functions by default. Its optional full MPFR mode also directs basic operations in MPFR.

~~~sh
shasum -a 256 -c SHA256SUMS
./replay.sh > /tmp/bridge-replay.log
# Optional alternate arithmetic
./replay.sh --mpfr > /tmp/bridge-mpfr.log
~~~

The [default replay](replay.log) covered all 203 integers, 645,927 finite noncentral rectangles and 10,396 one-sided tail intervals. The smallest certified additional-high margin exceeds .00030. The numerical summaries are rounded diagnostics. The proof uses the enclosing endpoints, including the six integer entries per PARAM line giving lower and upper bounds on \(X,b,c\) in units of \(10^{-6}\). This directory supplies a written argument and code certificates, without a Lean verification of the full implication or a proof of (1).

