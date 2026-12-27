# Centered exclusion from 130 through 219

**Claim.** For \(130\le k=d-2\le219\), a reduced saturated optimizer in \(k+1\) columns has no supported all-low row. This extends [the bridge proof](bridge.md) and uses the [finite mass bounds](../uniform-mass/bounds.md) and [strict charge inequality](../uniform-low/strict-charge.md). The argument below states the changes to that proof in its notation.

## Prices and the centered inequality

It suffices to assume
\[
  E=p_0(2-\sigma)\le.38,\qquad
  p_0\le \frac{.75-.10w}{5+w}\quad\text{if }\sigma=-w\le0 .
\]
These follow from the finite mass bounds. In the nonpositive case their table gives \(w<3.7\) and \(p_0\le(.37-.10w)/(4.764+w)\), which suffices by cross multiplication. There is no separate positive-part hypothesis. The Jensen upper bound on \(\bar s\) is now \(220^2/\varphi(221)<50\). Thus in the origin case
\[
 J\le\frac{(1+w)p_0}{p_0+.722\lambda/(51+\lambda)}.
\]
Use the same price table as in Section 1 of the bridge proof with the final threshold 34 lowered to 20. The quadratic tested by [small.py](small.py) is
\((1+w-j)(.75-.10w)-.722jl(5+w)/(51+l)\).
This gives \(\lambda>.7\) for \(s\ge6\) and \(s_a<9.5\) as before. For \(s\ge17\), testing \(H=2.65s\) gives \(H>2.65s,\lambda>20\), hence \(J\le1\). Retesting with 2.95 gives \(\lambda>32\). At \(s\ge26\) we have \(H>3.55s,\lambda>65\), so \(x^2/(c\Delta)<.72\) as before.

Keep (2) of the bridge proof with the following changes.

* Replace the price addition by \(.38\mathbf1_{x\le24}\). Here \(W_2+.38\le\lambda\) on the whole ray since \(U_2<.383\) already at .69.
* Multiply the unscaled \(z(r)\) by .835 below \(k=185\) and .820 thereafter. Use \(\eta=.005\) in \(\ell=\eta f\), and .0051 for the central Taylor polynomial. Put \(\kappa=.040\) and use the crossing of \(x\le15\) with \(.75\le t\le1.5\), or its reverse.
* In the definition of \(g\) use the coefficient .165 for \(k\ge185\). For \(k<185\) use .172 except for the three intermediate knots 3.75, 6.25 and 8.75, where the coefficient is .195. In particular the value from 16 onward is .172 in this case. Interpolate in \(1/r\) as before. The function everywhere dominates its version with coefficient .165.

[small-pair.cpp](small-pair.cpp) checks these changes with exactly the centered proof of Section 2. For the upper tail bound it uses .48 for \(k<150\) and .55 otherwise as in Section 7 of the [relaxation argument](../uniform-small/relaxation.md).

## Sharing the negative low-row term

Use \(M,\ J_0,\ N,\ \delta,\ \pi,\ G,\ I\) from Section 3 of the bridge proof. Set \(F_0=2-\sigma-T(\sigma)\). The strict charge inequality gives \(F_0>0,\ xT(2+x)\le1.5F_0\) for \(x>0\). The charge identity therefore gives
\[
 \delta\le\sum_{J_0}p_i(x_i+T(s_i))+.16I-F_0p_0 .
\]
When \(N>0\), set \(Y=\sum_{J_0}p_i,\ \theta=p_0/Y\). We use the new estimate
\[
 p_i\left[x_i+T(s_i)-F_0\theta-
     G(b-x_i+b\theta)\right]<C \qquad (i\in J_0). \tag{S}
\]
This shares both available terms \(F_0p_0\) and \(Gbp_0\) across the extra high rows. For its proof, put \(T_{\max}(x)=\min(.235,.16/x)\). Then
\[
 T(s_i)-F_0\theta\le T_{\max}(x_i)(1-2\theta x_i/3)_+.
\]
This follows immediately for nonpositive \(T\), and otherwise by \(F_0\ge2x_iT(s_i)/3\).

Use these strict lower bounds for \(b,b/X,X\) and ceilings for (S).
\[
 \begin{array}{c|rrrr}
 k&b_0&\beta&X_0&C\\ \hline
 130\text{–}134&24.8&.729&34.0&.183\\
 135\text{–}139&25.5&.733&34.9&.182\\
 140\text{–}149&26.3&.738&35.7&.180\\
 150\text{–}164&28.0&.747&37.4&.178\\
 165\text{–}184&30.3&.759&40.0&.175\\
 185\text{–}219&33.4&.772&43.3&.170
 \end{array}
\]

The [additional-high checker](small-extra.cpp) uses the chords, cost mate, price and root tests from Section 3 with three refinements.

1. Split \(p_0\) at \(0,.04,.08,.14,.20,.25,.30,.36,.45,1\). In **envelope**, intersect each such interval with the upper bounds just stated for the all-low multiplier, including the .38 bound. Use the actual grid of multipliers on all price boxes. The case \(\sigma=0\) is covered even if the nonnegative grid only uses the bound on \(E\).
2. As before, \(R=17X/16\) and \(d_0=\sum_{\rm high}p_i\min(1,x_i/R)\). For every supporting line \(d_0\ge i'-j'bG\) from **audit**, valid using the .165 version of \(g\), and any interval \(bG\in[l,u]\), set \(d_*=\max(0,i'-j'u)\). If \(p_0\ge p_-\), then
\[
 (1-4/R)Y\le1-p_0-d_0,\qquad
 \frac23\theta\ \ge\ h_*=\frac{2p_-(1-4/R)}{3(1-p_--d_*)}.
\]
A nonpositive denominator excludes this case. Use the lower endpoint \(17X_0/16\) for \(R\). On \(x_i\in[m_0,m_1]\), the bracket in (S) is at most
\[
 m_1+T_{\max}(m_1)(1-h_*m_0)_+
 -[1-m_1/b_0+3h_*/2]bG.
\]
Indeed \(x+c'T_{\max}(x)\) increases for fixed \(0\le c'\le1\). At \(bG\ge5\) the bracket is nonpositive.
3. For either chord \(U^*=W,z\) and \(\tau\) in \(0,.375,.5,.75,1\), bound \(p_0(U^*_\sigma-U^*_2-\tau)\) above by its nonnegative envelope. Use also \(p_0\le1-d_0-p_i(1-x_i/R)\). This adds \(\tau\) to \(U^*_2\) in the main chord, and \(\tau(1-x_i/R)\) to the denominator after accounting separately for the unused part of the original chord at row \(i\). With this modification the same concave quadratic test on \(bG\) gives (S). The coarse \(Z\) chord remains available.

## Closing the comparison

Use Section 4 with the new constants. The secant error is at most .38. When \(s\ge26\) its aggregate contribution is bounded by
\[
 .00065+.72(-\delta)_+,
 \qquad .72\,(2/3)(19/15)\exp(-65/9.5)<.00065 .
\]
If \(\delta\ge0\), sum (S) and use \(bq+e_0-\delta\ge bp_0+\sum_{J_0}p_i(b-x_i)\). If \(N=0\), simply omit the extra-high terms, and when \(\delta<0\) discard the nonnegative \(G\) term. Thus
\[
 U_*+e_0+N(c-C)+.28(-\delta)_+\le .00065+.16I .
\]
In the moment argument take \(\sigma_c\) equal to one fourth of the scaling factor of \(z\). Iterate as in Section 4 with \(m=4\), using \(.00065+.16I_0\). The script checks \(U<c-C\), hence \(N=0\). Off the new central interval \(f\ge1/12\). Consequently a retained row with \(x_i\le15\) would pay at least \(\min(\eta V_0/12,c\kappa(1-\kappa/4))>U\), impossible. After the second iteration with \(m=15\) we have \(q>4.3I,\ \gamma_i>.11\).

For \(s\ge17\) use \(H/s>2.95,3.35,3.74\) starting at \(s=17,23,30\) respectively, verified by \(J\le1\). Thus
\[
 x/\varphi(H)\le .076+.090(1-x/X)_+,\qquad x/\varphi(H)\le .108
\]
by the tests in Section 5 with \(X>34\). Substituting these coefficients yields \(S<.46\). For deletion, each retained price exceeds 32. We have \(s_a<10\), hence \(a_aD_a\le S(1+32/10)\exp(-32/10)<.18S\) in the notation of [the short-band argument](../uniform-low/short.md), giving \(H_a<3,\ s_a<4/\log3<3.65\). The low cost derivative on \(0<t\le3.65\) is bounded by \((32/3.65)^3\exp(-32/3.65)/32<.0034\). Hence \(D_a\le3.65(.0034)S/(1-S)\), giving \(H_a<2.73\), and finally \(D_a\le3(.0034)(.46)r_a^3/1.08<.009r_a^3\). The same balance and [deletion argument](../low/deletion.md) give the contradiction.

## Replay

The arithmetic conventions and dependencies are the same as in Section 6 of the bridge proof. Both C++ programs here use [interval.hpp](interval.hpp). The independent low-root sign test from the support checker is included directly in the additional-high source.

~~~sh
shasum -a 256 -c SHA256SUMS
./replay-small.sh > /tmp/bridge-small.log
# Optional alternate arithmetic
./replay-small.sh --mpfr > /tmp/bridge-small-mpfr.log
~~~

The [default replay](small-replay.log) covered all 90 integers, 329,778 finite noncentral rectangles, 4,638 one-sided tail intervals and 70,699 extra-high leaves. The minimum checked difference between the additional-high allowance and the first budget exceeds .00023. The logs use the same integer output conventions as the bridge proof.
