# Centered exclusion from 50 through 69 at low multiplier at least one

**Claim.** For \(50\le k=d-2\le69\), a reduced saturated optimizer in \(k+1\) columns has no supported all-low row with \(1\le\sigma<2\). This is the continuation of [the 70–99 proof](seventy.md) and uses the same notation. This note treats the full interval \([1,2)\). The case \(\sigma\le1\) has a separate proof.

## Mass and the lower price

Apply the [finite mass proof](../uniform-mass/bounds.md) with the following constants. The order of rows is the same in all tables below.
\[
 \begin{array}{c|rr}
 k &\eta_{\rm mass}&C_{\rm mass}\\ \hline
 50\text{–}54&.293&.375\\
 55\text{–}59&.270&.295\\
 60\text{–}64&.245&.280\\
 65\text{–}69&.230&.280
 \end{array}
\]
The [mass program](fifty-mass.cpp) changes only the range and constants of that proof. With its downward witness \(K\), set \(D_0=C_{\rm mass}+\eta_{\rm mass} K\). The [rational checks](fifty.py) give \(D_0>3.9\) and a negative discriminant for
\[
 (2-\sigma)(C_{\rm mass}+\sigma)-.36(D_0-\eta_{\rm mass}\sigma)
\]
in each band. Consequently
\[
 p_0\le\frac{.375+\sigma}{3.9-.293\sigma},\qquad E\le.36 .
\]

All row multipliers are at least one. At any price, write \(u_1=U(\lambda,1)\). By monotonicity of the low quotient,
\[
 J\le W_1/(1-u_1)-\lambda=u_1\left(1+\frac{\lambda}{1-u_1}\right).
\]
Testing the low equation gives \(u_1<.21\) at zero, hence \(u_1<.21e^{-\lambda}\) by the same equation at positive price. Thus \(J\le .21(1+\lambda/.79)e^{-\lambda}<.31\), and \(J<.16\) if \(\lambda\ge1.2\).

At \(s\ge4.8\) we claim \(\lambda>2\). The high branch at zero has \(H>4.72\) at \(s=4.8\), and \(H\) is increasing in multiplier and price. As before \(H_s>1\), now using \(2-4.8/7.4<\log4\) for \(H<e^2\). So \(J\) increases with \(s\). For \(s=4.8\) and a price interval \([l,m]\), the minimum of \(H-\lambda\) occurs at an endpoint by concavity. We can bound \(U\) below by its value at \(m\). The following strict lower bounds from residual signs contradict the preceding upper bounds on \(J\).
\[
 \begin{array}{c|rrrr}
 [l,m]&H(l)&H(m)&U(m)&J\\ \hline
 [0,1.2]&4.72&5.83&.68&.31\\
 [1.2,2]&5.83&6.48&.54&.16
 \end{array}
\]

## Pair inequality

Use \(M=\{i\ne0,a:x_i\ge2.8\}\). The bound \(x_a<6\) and the minimum-price mass ratios hold as before. In particular the secant error is at most \(.36(1-\bar D)+(2/3)(1-2.8/6)\bar D\le.36\). The ratio tests using \(J\le1\) give
\[
\begin{array}{c|rrrr}
 s\ge&13&15&17&19\\ \hline
 H/s>&2.56&2.78&2.95&3.10\\
 \lambda>&19.28&25.70&32.15&38.90
\end{array}
\]
and \(x^2/(c\Delta)<.90\) from \(s=13\), since \(c>.209\). Hence for the bound \((8/9)e^{-\lambda/8}+(-\delta)_+\) from \(s=13\), use this correction in (2).
\[
 \begin{array}{c|rrrrr}
 x &[2.8,11]&(11,13]&(13,15]&(15,17]&(17,\infty)\\ \hline
 Q(x,\lambda)&.36&.080&.036&.016&.007\,\mathbf1_{\lambda\le60}
 \end{array}
\]
For \(x>17,\lambda>60\), we have \(.90(8/9)e^{-60/8}<.0005\). This gives (H) of [the second extension](hundred.md) with .90 instead of .72.

Use \(\eta=.005,\ \kappa=.004\) and the crossing of \(x\le13.8\) with \(t\in[.75,1.5]\), or its reverse. The [knot table](fifty-knots.hpp) gives \(z,g\) in millionths with the same knots as in [the previous extension](seventy.md). The first entry in each \(z\) row repeats the value at .125 for use at zero. The central slopes are unchanged. The [pair checker](fifty-pair.cpp) uses the following changes.

1. Restrict prices to \([2,\infty)\). The interpolation ratio tests hold from \(s=4.79\) because the prices start at two. The direct fallback above price four still has \(H>e^2\) by testing \(H=e^2\) at \(s=4.79\). Use \(W_2+.36\le\lambda\) on the whole price ray, by \(U_2<.4\).
2. In the last slab, **get0** bounds the uncharged expression as usual. **get** then certifies the same or a larger upper bound with an additional .007 throughout \([2,60]\) by the tangent and chord test **left**. Both bounds are retained by taking their maximum. For each fixed price the addition is constant across the slab. The same bilinear interpolation therefore applies, charging each slab on its closure.
3. At the center use the same Taylor polynomial with .0051 and the uncharged proof at all prices. The lower price face is above 60. The low-price extrapolation to two has an extra .007 at the endpoint in **test**, which strengthens the required test for the uncharged expression. To check the actual .007 on \([2,60]\), repeat the quadratic argument of [the relaxed proof](../uniform-small/relaxation.md), Section 6, using 60 as the upper endpoint. The corrected residual there is positive (**p1**), its price derivative is negative (**d1**), and the quadratic lower bound at two is positive (**test60**). This proves the claimed correction throughout that interval.

## Additional highs and moments

The [additional-high checker](fifty-extra.cpp) uses the previous extension with three changes. It uses \(2.8\) as the upper endpoint on \(x_i\) for the extra highs, the new low-mass bounds on \(1\le\sigma<2\), and the following constants for the ceiling \(\min(C_p,C+t_*Z)\) where \(Z=bG\).
\[
 \begin{array}{c|rrrrrr}
 k & b_0&\beta&X_0&C_p&C&t_*\\\hline
 50\text{–}54&11&.591&18.6&.2175&.2120&.0068\\
 55\text{–}59&11.9&.606&19.6&.2147&.2093&.0077\\
 60\text{–}64&12.8&.619&20.7&.2121&.2069&.0086\\
 65\text{–}69&13.7&.631&21.7&.2097&.2046&.0094
 \end{array}
\]

Put \(A_{\rm loss}=U_*+e_0+.10(-\delta)_+\), \(\epsilon=.0005\). Set \(\theta=.75\) in the following moment argument only. The reciprocal knot tests give
\[
 w-1+z(r)/\sigma_c\le.001+\theta f(r),\qquad g(r)\le.235 f(r),
 \qquad 0\le w=X/x\le8.1,\quad \sigma_c=.21 .
\]
Let \(X_-,X_+\) be the lower and upper enclosures from the pair log in units of \(10^{-6}\). Use
\[
 a=.16/X_-^2,\quad \rho=\frac{a}{\eta}(2\theta+X_+/2.8),\quad
 \rho_1=\frac{a}{\eta}(2\theta+1),\quad
 D=a(1.002+a/(\rho\sigma_c^2)).
\]
The checks give \(0<\rho_1<\rho<1,\ D\le.1\rho\). The direct second moment estimate of the previous extension, now using \(.16I\le av\mathbb E_\pi w^2\), gives
\[
 .16 I\le Db+\rho(A_{\rm loss}-D_+)+\rho_1D_+.
\]
We have \(c>C_p,\ c-C>U_0=\epsilon+Db\) and
\((1-\rho_1)\eta(b-6)/(.235 b)>t_*\), so the same argument gives \(N=0\) and \(A_{\rm loss}\le U_0/(1-\rho)\).

For \(U\ge A_{\rm loss}\) the estimates now read
\[
 q\ge q_0=1-\frac{(b+10U)(1.001+\eta/(4\theta\sigma_c^2))+\theta U/\eta}{X},
 \qquad I\le I_0=(Db+\rho U)/.16.
\]
For the former use \( |\mathbb E_\pi z|/\sigma_c\le\eta/(4\theta\sigma_c^2)+\theta(\mathbb E_\pi z)^2/\eta\).
As \(N=0\), \(q\le2p_0+I/2\) by minimum-price balance. From [strict charge](../uniform-low/strict-charge.md) we obtain
\[
 \delta\le\min(.16,1.5F_0)I-F_0p_0
 \le .16(I-2p_0/3)_+
 \le .16(7I/6-q/3)_+.
\]
Indeed the middle bound maximizes the expression over \(F_0\ge0\). The modified (H) gives \(A_{\rm loss}\le\epsilon+\delta_+\). Starting at \(U_0/(1-\rho)\), replace \(U\) by the smaller of itself and \(\epsilon+.16(7I_0/6-q_0/3)_+\), rounding the latter upward to units of \(10^{-9}\). The checks reach \(U=\epsilon\) within 24 updates for all 20 integers.

## Deletion

At \(U=\epsilon\), the checks give \(q>4.3I,\ \gamma_i>.11\). As \(\min(\eta(b-6)/12,\kappa c(1-\kappa/4))>\epsilon\), every retained row has \(x>13.8\). The tests with \(H/s>2.86,2.95,3.10\) from \(s=15.8,17,19\) respectively give \(\lambda>28.3\) and
\[
 x/\varphi(H)\le.095+.10(1-x/X)_+,\qquad x/\varphi(H)\le.110
\]
by Section 5 of [the bridge](bridge.md) with \(X>18.6\). Thus the scale sum is \(S<.43\).

For the cost difference \(D_a\) of [the short-band proof](../uniform-low/short.md), use \(s_a<8\) in
\[
 0\le a_a D_a\le S(1+28.3/8)e^{-28.3/8}<.14S,\qquad
 a_a\varphi(1-z_0)\ge1-S>.57 .
\]
This gives \(H_a<3,\ s_a<4/\log3<3.65\). Repeating the same estimate with 3.65 gives \(a_a D_a<.004 S\), hence \(H_a<2.73\). The low cost derivative at multiplier at most 3.65 is bounded by
\((28.3/3.65)^3 e^{-28.3/3.65}/28.3<.0071\). As \(1/a_a\le r_a^2/1.14\), the same argument gives
\(D_a\le3(.0071)(.43)r_a^3/1.14<.009r_a^3\).
The final balance and [deletion](../low/deletion.md) contradiction now apply unchanged.

## Replay

~~~sh
shasum -a 256 -c SHA256SUMS
./replay-fifty.sh > /tmp/bridge-fifty.log
# Optional alternate arithmetic
./replay-fifty.sh --mpfr > /tmp/bridge-fifty-mpfr.log
~~~

The [default replay](fifty-replay.log) covered all 20 integers, 110,889 finite noncentral rectangles, 1,115 one-sided tail intervals and 54,221 extra-high leaves. The minimum checked difference \(c-C-U_0\) exceeds .000042. This is a written numerical proof with the arithmetic model of the previous extension. It also requires the coefficient generator and input nodes in the adjacent [finite proof](../uniform-high/finite.md).

