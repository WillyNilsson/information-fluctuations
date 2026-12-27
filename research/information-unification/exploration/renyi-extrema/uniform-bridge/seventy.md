# Centered exclusion from 70 through 99

**Claim.** For \(70\le k=d-2\le99\), a reduced saturated optimizer in \(k+1\) columns has no supported all-low row. This continues [the bridge](bridge.md) and its [first](small.md) and [second](hundred.md) extensions with the same notation. This range uses a finer secant estimate, a stronger use of least-price balance, and a direct quadratic bound for the inverse moment.

## Price ranges and secant errors

Use the [finite mass bounds](../uniform-mass/bounds.md) in the form
\[
 E\le.401,\qquad
 p_0\le \begin{cases}
 (.395+\sigma)/(3.742-.201\sigma)&\sigma>0,\\
 (.395-.10w)/(3.742+w)&\sigma=-w\le0 .
 \end{cases}
\]
The Jensen upper bound for \(\bar s\) is \(100^2/\varphi(101)<28\). For \(\sigma\le0\), use \(J\le(1+w)p_0/(p_0+.79\lambda/(29+\lambda))\). The discriminant test now gives \(J<2\) from price .718 and \(J<1\) from price 3. For \(\sigma\ge0\), \(J\le1\) as before. Use the same monotonicity arguments from \(s=5.34\), testing \(H=s\) and separating \(H\ge e^2\) from \(H<e^2<7.4\). Then \(J(5.34,.7)>1\) gives \(\lambda>.7\) for \(s\ge5.34\). Testing \(J(8,3)>2,\ J(8,6)>1\) and using the argument of [the second extension](hundred.md) at larger prices gives \(x_a<6\). Hence \(\lambda_a<6,\ H_a<15\) by testing \(H=15,\ s=8\).

Now take the retained set \(M\) to have \(x_i\ge3.34\) and \(i\ne0,a\). Let \(J_0\) be the remaining highs except \(a\). As in Section 4 of the bridge proof the secant error is at most \(.401(1-\bar D)+(2/3)(1-3.34/6)\bar D\le.401\). At \(s\ge16\), first test \(H=2.65s\) using \(J\le2\). This gives \(\lambda>3,\ J\le1\), hence the following lower bounds by retesting.
\[
\begin{array}{c|rrrrr}
 s\ge&16&17&19&22&24\\ \hline
 H/s>&2.88&2.95&3.10&3.30&3.45\\
 \lambda>&29.08&32&38.9&49.6&57.8
\end{array}
\]
As \(c>.198\), testing \((1-2/s)^2/[.198 z(z-1)]\) with the indicated lower bounds \(z\) for \(H/s\) on \([16,19],[19,24],[24,\infty)\) gives \(x^2/(c\Delta)<.76\).

The secant error is at most \((8/9)e^{-\lambda/8}+(-\delta)_+\) from \(s=16\), by the proof with \(\rho_8\) in place of \(\rho_{9.5}\). In \(F\) of (2) add the following amount \(Q(x)\) instead of the flat .32.
\[
\begin{array}{c|rrrrr}
 x&[3.34,14]&(14,17]&(17,20]&(20,22]&(22,\infty)\\ \hline
 Q(x)&.401&.030&.010&.003&0
\end{array}
\]
This covers the exponential term up to 22. Beyond that point \(.76(8/9)e^{-57.8/8}<.0005\). Consequently (H) of the second extension holds with .76 in place of .72.

## Pair certificate

Use (2) with \(\eta=.005,\ \kappa=.006\) and the crossing of \(x\le15\) with \(t\in[.75,1.5]\), or its reverse. Interpolate in \(1/r\) with constant ends as before. These are the knots and values in millionths.

* For \(z\) the knots are \(.125,.25,.375,.5,.625,.75,1,1.25,1.875,2.5,3.75,6.25,8.75\), with values \((-558000,-499200,-358275,-243172,-151917,-71400,0,42000,80362,126514,172545,162042,128445)\). At \(k\ge80\) replace the third through fifth by \((-353000,-240000,-149000)\).
* For \(g\) use \(1.0625,1.125,1.1875,1.25,1.375,1.5,1.625,1.875,2.25,2.5,3.75,6.25,8.75,16\), with values \((0,1728,3490,5600,14802,23209,30825,46518,62621,72746,102178,134064,149053,215332)\). At \(k\ge85\) multiply all of these by .96.

In [seventy-pair.cpp](seventy-pair.cpp) the Taylor test uses .0051 and the central slopes are the original ones scaled by .84. At \(\lambda\ge.69\), \(W_2+.401\le\lambda+.03\) by \(U_2<.383\). Use this affine upper bound in **smooth** for a bounded first coordinate paired with an unbounded second coordinate. The changed inequality \(\xi\Delta-\lambda-.03>0\) follows by the same curvature test. When the first coordinate tends to infinity its charge vanishes. The direct price fallback uses \(W_2+.401\le\lambda\) only at \(\lambda\ge4\), where \(U_2<.3\) and \(H>e^2\) already for \(s\ge5.33\). Each slab pays its own charge on its closure, using grid cuts rounded outward. All other interpolation and price tests are those of Section 2 of the bridge.

## Two refinements for extra highs

At every price we have \(p_a\ge.05p_0\). Indeed, write \(z_0=1-U(\lambda_a,\sigma)\), \(r_a=H_a-1<14\). If \(z_0<1\), use the [small-high comparison](../uniform-low/short.md)
\[
 \frac{r_a^2}{3(2+r_a)}\le\frac{2z_0^2}{3(1-z_0)}.
\]
Thus \(z_0/r_a\ge1/(2+r_a)\), and balance suffices. The case \(z_0=1\) is immediate.

When \(\lambda_a\le.718\), the stronger estimates \(x_a<4,\ p_a\ge.17p_0\) hold. Indeed \(\sigma>0\), and \(J(6,.718)>1\) gives the former. Put \(r=r_a,\ \lambda=\lambda_a,\ x=x_a,\ Z_a=\log(1+r)\). Use \(B,C,L\) from the [strict charge inequality](../uniform-low/strict-charge.md). We have \(C=r-x-\lambda/r\le B(z_0)\le1+\lambda\). This forces \(r<5.3\). For \(r\ge5.3\), \(C-1-\lambda\) decreases with \(\lambda\) and increases with \(r\), since \(x_r=2/Z_a-(2r-\lambda)/[(1+r)Z_a^2]<1\) on both \([5.3,7]\) and \([7,\infty)\). The value at \(5.3,.718\) is positive. Now \(A=\lambda/r\le\sqrt{\lambda/3}<.5\), and
\[
 (C-\lambda/2)/r^2=(2-A)L(-r)\ge1.5L(-5.3)>
 .17(.34+.5)L(.901)\ge (B(.17r)-\lambda/2)/r^2 .
\]
This proves \(z_0\ge.17r\), as needed.

For each extra high \(i\in J_0\) set \((r_*,u_*)=(.17,4)\) if its price is at most the binary64 constant .718, and \((.05,6)\) otherwise. Then \(p_a\ge r_*p_0,\ x_a<u_*\). With \(Y,\theta\) from (S), \(Z=bG\), replace (S) by
\[
 p_i\left[x_i+T(s_i)-F_0\theta-
 Z\big(1-x_i/b+\theta[1+r_*(1-u_*/b)]\big)\right]
 <\min(C_p,C+.009Z).
\]
The allocation is valid because \(bq+e_0-\delta\) also includes at least \(p_a(b-x_a)\) in addition to the terms used in (S). Each choice of \(r_*,u_*\) charges at most the available total per unit of \(p_i/Y\).

For each supporting line use its own \(R\) as in the second extension. Set \(h=1+r_*(1-u_*/R)\). Then
\[
 h p_0+(1-3.34/R)Y\le1-d_0,\qquad
 h p_0+(1-x_i/R)p_i\le1-d_0.
\]
Use the first to improve the bound on \(\theta\), and the second to replace \(\tau\) by \(\tau/h\) in the main chord and denominator, keeping \(\tau\) unchanged in the envelope of the low-row term. For lower bounds on \(h\) use the lower endpoint of \(R\). Since \(b<20,\ g\le.216\), it suffices to cover \(0\le Z\le5\). The [checker](seventy-extra.cpp) uses the left endpoint of each subdivided interval for the increasing ceiling, with the remaining steps as in the first two extensions. The five constants per band are
\[
\begin{array}{c|rrrrr}
 k&b_0&\beta&X_0&C_p&C\\ \hline
 70\text{–}74&14.6&.642&22.8&.2075&.2025\\
 75\text{–}79&15.5&.652&23.8&.2055&.2005\\
 80\text{–}84&16.4&.662&24.8&.2036&.1989\\
 85\text{–}89&17.2&.670&25.7&.2018&.1973\\
 90\text{–}94&18.1&.678&26.7&.2002&.1957\\
 95\text{–}99&19.0&.686&27.6&.1986&.1942
\end{array}
\]

## Direct second moment estimate

Let \(A_{\rm loss}=U_*+e_0+.24(-\delta)_+\), \(\epsilon=.0005\) and \(C'=\min(C_p,C+.009Z)\). Combining the modified (H) with the shared charge gives
\[
 A_{\rm loss}+N(c-C')\le\epsilon+.16I .
\]
Here \(c>C_p\) throughout. Write \(w=X/x,\ \sigma_c=.21\). The [rational checks](seventy.py) verify on all reciprocal knot intervals that
\[
 w-1+z(r)/\sigma_c\le.001+f(r),\qquad g(r)\le.25 f(r).
\]
Split \(D_1\) as \(D_-+D_+\), using \(x\le X\) and \(x>X\) respectively. With \(a=.16/X^2,\ \rho=.55,\ D=a(1.002+a/(\rho\sigma_c^2))\), use
\[
 .16I=a v\,\mathbb E_\pi w^2,\qquad w^2=1+2(w-1)+(w-1)^2 .
\]
Bound the linear term using the knot inequality and
\(-2a\mathbb E_\pi z/\sigma_c\le \rho(\mathbb E_\pi z)^2+a^2/(\rho\sigma_c^2)\).
The quadratic term is at most \((X/3.34)f\) for \(x\le X\), and equals \(f\) otherwise. The tests give \(a(2+X/3.34)\le\rho\eta,\ 3a\le.19\eta,\ D\le.24\rho\). Since \(v=b+e_0-\delta\), this proves
\[
 .16 I\le Db+\rho(A_{\rm loss}-D_+)+.19D_+.
\]
Write \(U_0=\epsilon+Db\). Then \(A_{\rm loss}\le U_0/(1-\rho)\). If \(N>0\),
\[
 U_0\ge.81 D_++c-C'\ge c-C,
\]
because \(D_+\ge\eta (b-6)Z/(.25b)\) and \(.81\eta(b-6)/(.25b)>.009\). This contradicts the checked \(c-C>U_0\). Therefore \(N=0\).

For \(U\ge A_{\rm loss}\) we have
\[
 q\ge 1-\frac{(b+U/.24)(1.001+\eta/(4\sigma_c^2))+U/\eta}{X},
 \qquad I\le(Db+\rho U)/.16.
\]
The former is the one-sided moment estimate of Section 4 of the bridge, multiplying by \(v\) before bounding it above. At \(U=U_0/(1-\rho)\) these imply \(q>3.5 I\). As in the second extension \(z_0\le r_a\). Also \(\lambda_a/r_a\le1/2\) since
\(\lambda_a\le2(r_a-\log(1+r_a))/(1+\log(1+r_a))\) and \((r+4)\log(1+r)\ge3r\) by the derivative test in the bridge. Hence \(q\le2p_0+I/2\), giving \(p_0>1.5I\). By strict charge \(\delta<0\), so \(A_{\rm loss}\le\epsilon\).

Now \(\min(\eta(b-6)/12,c\kappa(1-\kappa/4))>\epsilon\) excludes every retained \(x\le15\). With \(U=\epsilon\) we get \(q>4.3 I,\ \gamma_i>.11\). Use \(H/s>2.95,3.2,3.35\) starting at \(s=17,21,23\) to obtain
\[
 x/\varphi(H)\le.088+.110(1-x/X)_+,\qquad x/\varphi(H)\le.108
\]
by Section 5 with \(X>22.8\). The resulting scale sum is below .46. The deletion argument at prices above 32 from [the first extension](small.md) now applies unchanged.

## Replay

~~~sh
shasum -a 256 -c SHA256SUMS
./replay-seventy.sh > /tmp/bridge-seventy.log
# Optional alternate arithmetic
./replay-seventy.sh --mpfr > /tmp/bridge-seventy-mpfr.log
~~~

The [default replay](seventy-replay.log) covered all 30 integers, 133,489 finite noncentral rectangles, 1,615 one-sided tail intervals and 101,664 extra-high leaves. The minimum checked difference \(c-C-U_0\) exceeds .000049. Arithmetic and scope are as in the first two extensions.

