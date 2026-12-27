# Near-two exclusion in the signed quadratic case

**Result.** In the notation of [the cone note](quadratic.md), suppose
\(k=d-2\in[7,72]\) is integral, \(1.9\le \sigma<2\), and the quadratic
null case of (2) holds. Suppose each ordinary index admits a positive-price
contact with its high there. Then the dual value \(V=\sum p_i s_i\), if
at most \(17.3\), satisfies \(V<E_k\).

The upper bound \(17.3\) suffices for any maximizing law using at most
\(d-1\) nontrivial rare columns and the active quadratic direction. Dropping
the latter gives \(V\le 2+R(d-1)=E_{d-1}\le E_{73}<17.3\) by [the relaxed
comparison](../uniform-small/relaxation.md). Contacts used in this argument
need to satisfy (1) with equality. They need no specified positive scales.
The case with a missing positive-price high, and other ranges of \(\sigma\),
are separate questions.

## One exceptional small multiplier

Choose a minimum \(x=x_a\) among the ordinary indices. Continue with the
notation \(q=p_0/p_a,\ L=\sum_{i\ne0,a}(p_i/x_i)/p_a,\ a_*=h/x\),
where \(h=2-\sigma\). Thus \(q=a_*+hL\),
\(x\le 2h/\sigma\le 2/19\) and \(a_*\ge.95\).

For any ordinary index \(j\), with \(Q=p_0/p_j\), the two-input test
in (1) gives
\[
  g(1+r)-x_j\varphi(1+r)
   +Q\{g(1-r/Q)+h\varphi(1-r/Q)\}\le0,\qquad 0<r<Q.
\]
At fixed \(r\) its minimum over \(Q\ge Q_*\) occurs at \(Q_*\) or at
infinity. Indeed the derivative divided by \(z^2\), \(z=r/Q\), is
\(-1+\sigma(-\log(1-z)-z)/z^2\), decreasing in \(Q\).
Test \(Q_*=1.15,\ r=.21\) with \(x_j=2h/(2-h)\). Both endpoint
values are positive at \(h=0,.1\) by **binary** in [scalar.cpp](scalar.cpp),
hence positive throughout by concavity in \(h\). This proves \(q<1.15\).
Similarly test \(Q_*=2.25,\ r=1.3,\ x_j=.4,\ h=0\). Thus
\(p_0/p_j<2.25\) whenever \(x_j\le.4\).

Equation (4) of the cone note gives \(D<.71h\), by substitution and
monotonicity of the difference from that point onward. Also
\(\eta_a=a_*/q>.826\). Any additional index \(j\) with \(x_j\le.4\)
would have
\[
 \eta_j<.174,\quad
 \eta_j>h/(2.25x_j),\qquad
 A_j/A_*< (2.4/1.9)(2.25\cdot .174)^2<.194 .
\]
Then \(D\ge \eta_j(.806)^2>.71h\), impossible.
Thus every remaining \(x_j>.4\).

## A quantitative deficit after removal

Let \(I=p_aL,\ m=p_a+p_0,\ e=p_0 h-p_a x\). We prove
\[
 L>.595,\qquad .115 p_a h^2<e\le 2Ih^2. \tag{1}
\]
First sharpen the two-coordinate estimate of the cone note for
\(0<r\le12.5,\ 0\le z\le1\) to
\[
 g(1+r)+g(1-z)\le .84(r-z)^2. \tag{2}
\]
For \(r\le2\), the Bregman remainder
\(\varphi(1+r)-(1+r)z+e^z-1\) is at least
\((1+r-e^z)^2/6\) since the second derivative of \(\varphi\) is
at least \(1/3\) on the segment. Also
\(\varphi(1-z)-(e^z-1-z)\ge(e^z-1-z)^2/6\) by the power series.
For \(n\ge4\) the needed coefficient inequality is
\(6((n-2)!-1)\ge2^n-2-2n\), by induction from 4 and 5.
Adding gives at least \((r-z)^2/12\), sufficient.
For \(2\le r\le12.5\), let \(w=.84r+.08\). The tangent bound
\(\varphi(1-z)\ge wz-w+1-e^{-w}\) gives
\[
 \varphi(1+r)+\varphi(1-z)-rz-.08(r-z)^2
 \ge f(r):=\varphi(1+r)-.08r^2-w+1-e^{-w}
\]
using \(.08z(1-z)\ge0\). The endpoint values and \(f'(2)\)
are positive by **scalar.cpp**. The third derivative is negative
since \(.84^3(1+r)^2e^{-w}<1\) at 2 and decreases thereafter.
Thus the minimum occurs at an endpoint, proving (2).

If \(a_*>1\) then \(L>1\) as in the cone note. Otherwise suppose
\(L\le.595\). We have \(q\le1+.1L\). Cauchy gives
\[
  (1-m)^2\le I\sum_{j\ne0,a}p_jx_j
       \le p_aL(15.3+p_a qh).
\]
Expanding yields \(1/p_a\le 2(1+q)+15.3L<13.5\).
Hence the high \(1+r\) on row \(a\) is at most \(13.5\). For \(a_*\le1\)
equation (2) applies with \(a_* z\) in place of \(z\), as in (6) of
the cone note. The same contact calculation there now requires
\(.84(2+x)\ge x+1/L\) unless \(r=a_*z\). The latter is impossible by
the strict version of (6). Thus \(L\ge 1/1.68>.595\), as claimed.

Set \(G=(x-h^2/x)/h^2\) and
\(\rho=I^{-1}\sum_{j\ne0,a}(p_j/x_j)A_j/A_*\).
Then \(\rho\le (.01/1.9)\cdot 2.4/.4^2<.08\).
The second identity in (2) of the cone note rearranges to
\[
  \sigma(1-\rho)L=a_*(1+a_*)-2a_*^2G,
  \qquad e=p_a h^2(L-G).
\]
For \(a_*>1\), \(G<0\) and \(-G<L\) immediately.
For \(.95\le a_*\le1\), \(G\ge0\), and
\[
  G\le\frac{a_*(1+a_*)-1.9\cdot .92\cdot .595}{2a_*^2}
  \le 1-1.9\cdot.92\cdot.595/2 < .480
\]
by differentiation. This proves (1).

## Pressure inputs

Take one indicated contact for each retained index \(i\ne0,a\). Let
\(\lambda>0\) be its common derivative, \(H>1\) its high and
\(U_t=U(\lambda,t)\) the subunit root of
\(2(U-1)-t\log U=\lambda\), writing \(z_t=1-U_t\) and
\(W_t=\lambda+(2-t)z_t-z_t^2\). The formula for \(W_t\) is the
priced value after subtracting \(t\varphi\). With \(s=2+x_i,\ u=U_s\),
\(Y=H-u,\ A=H+u-s\), balance and (1) of the cone note at equality give
\[
 p_iY=\sum p_j z_{s_j},\qquad p_i YA=\sum p_j W_{s_j}.
\]
Both sums include all input indices. Use \(J=z,W+z,W\) respectively
on \((0,1],(1,2.5],(2.5,\infty)\), with corresponding denominator
\(D=Y,Y(A+1),YA\). Thus \(\sum p_j J_{s_j}=p_i D\).
The ratio \(A\) is at most \(W_{1.9}/z_{1.9}\) by the monotone
quotient in [strict-charge.md](../uniform-low/strict-charge.md).
Excluding the high index from the identities also gives
\[
 H-1-x_i-\lambda/(H-1)\le W_{1.9}/z_{1.9}. \tag{3}
\]

All retained prices exceed \(.25\), and exceed \(6.6\) for \(x_i\ge4\).
The interval test **floorcheck** contradicts (3) on
\([.4,4]\times[0,.25]\) and \(\{4\}\times[0,6.6]\) in \(x_i,\lambda\).
The right side increases in price as in the quoted monotone quotient.
Use the high at the lower corner and the upper bounds on price and
\(x_i\) for the left side. For \(s\ge6\), \(H>6\) by testing at 6,
and \(H_s=\log H/(2-s/H)>1\), separating \(H\ge e^2\) and
\(6<H<e^2\). Thus the left side increases in \(x_i\) there.
For \(x_i\le4\), \(W_t\ge\lambda+1-t\) by testing the low maximum
at zero, while \(p_i YA\le H\) since \(p_iH\le1,\ Y\le H,\ A\le H\).
Thus \(\lambda\le H+16.3\). The high equation with \(s\le6\)
implies \(H-6\log H\le18.3\), so \(H<42,\lambda<64\).

## A shift chosen from the deficit

Put \(b=E_k-2,\ R=\min(.15,5e/m),\ B=b+R\), and for retained indices
\[
  C_i=R+\frac{Rm-e}{I x_i},\qquad X_i=x_i+C_i .
\]
Here \(R>0\). Since \(e/m\le h\), we have \(Rm\ge e\). Also
\[
 0\le (Rm-e)/I\le\min(4e/I,.8Rm/I)
    \le\min(.08,3.2R)
\]
by (1) and \(m/I=(1+q)/L<2.15/.595\). In particular
\(C_i\le R+.23/(x_i+.6)\) since \(x_i>.4\).
Now
\[
 v=\sum_{\rm retained}p_iX_i=V-2+R.
\]
Assume \(V\ge E_k\), so that \(v\ge B\), and set \(\pi_i=p_iX_i/v\).

For each first price write \(d_2=-J'_2\) and
\(D_y=(J_2-J_{2+y})/y\) for \(y>0\). By [the secant proof](../uniform-low/compression.md),
\(0\le D_y\le d_2\). Let \(M\ge0\) bound \(J''\) from above on
\([1.9,2.106]\), containing \(\sigma\) and \(2+x\).
Taylor's inequality applied to the two removed rows gives
\[
 \sum p_j J_{s_j}
 \le J_2+e d_2+\tfrac M2(p_0h^2+p_ax^2)
      -\sum_{\rm retained}p_j x_jD_{x_j}.
\]
Adding and subtracting the \(C_jD_{x_j}\) terms and using
\(\sum p_j C_j=R-e\) on retained rows shows
\[
  p_iD\le J_2+R d_2+\tfrac M2(p_0h^2+p_ax^2)-B E_\pi D_{x_j}.
\]

In particular \((p_0h^2+p_ax^2)/(2R)<1.97\), since for \(R<.15\)
the ratio is at most \((1.15+(2/1.9)^2)/(10\cdot .115)\), and
for \(R=.15\) the bound is immediate.
The usable additive bounds above \(J_2-B E_\pi D_{x_j}\) are
\[
\begin{array}{c|c|c|c}
\lambda & d_2\ \text{at most}& M &\text{additive bound}\\\hline
[.25,1]&.5&.70&.004+.5R\\
[1,2.5]&1&.42&1.84R\\
[2.5,6.6]&1&.34&1.70R\\
[6.6,\infty)&1&.16&1.32R
\end{array}
\]
The first line uses \(p_0h^2+p_ax^2\le.01(2/1.9)^2\).
Use the corresponding formula for \(J\) on each closed interval.
The bound **curvature** in [scalar.cpp](scalar.cpp) uses \(v_0=-\log U_t\),
\(u=U_t,\ d=t-2u\), so
\[
  W''=u v_0^2/d,\qquad z''=u v_0(2d-tv_0)/d^3 .
\]
On the first two intervals \(v_0\in[.47,1.58]\) and
\([1.1,2.4]\), respectively, by testing
\(t v_0-2+2e^{-v_0}=\lambda\) on its increasing branch.
The program covers these ranges and the multiplier range in closed
intervals of width .01. It uses \(-z'_2\le.5\) by
\(u(1-\log u)\le1\) and checks \(-W'_2-z'_2\le1\) using
\(-W'_2=\varphi(U_2)\). On the last two intervals \(v_0\ge2\)
and \(v_0\ge4\), respectively. The numerator \(e^{-v_0}v_0^2\)
decreases there and the lower bound \(1.9-2e^{-v_0}\) on \(d\) increases.

## Retained comparison

Apply the proof of [retained.md](../uniform-low/retained.md), Section 1.
The data now meet its finite conditions. There are exactly \(k\)
retained indices. For \(c_R=B/k\) and \(\alpha_i\) as in that proof,
the tangents at \(\alpha_i X_i\) give
\[
 2v\le B+v E_{\pi\otimes\pi}
 \left[2-2\alpha_i+\alpha_i^2\frac{X_i K(i,j)}{c_R D_i}\right],
\]
where \(K(i,j)\) is \(J_2-BD_{x_j}\) plus the applicable additive bound.
Here \(D_i\) is the high denominator. This follows by averaging
\(2\alpha_i p_i X_i\le c_R+\alpha_i^2 p_i^2 X_i^2/c_R\)
and using \(p_i D_i\le E_\pi K(i,j)\) in the second term.
Thus the bracket has expectation at least one, in contradiction with
the following strict test.

Use the same stage comparisons, \(g_R,z,P\) and regular-row upper
bounds as [retained.md](../uniform-low/retained.md), extending the
coefficient .16 through \(k=72\). For \(7\le k\le69\) the original
two-regular tests apply unchanged. For \(70\le k\le72\) they are
repeated in [weak.cpp](weak.cpp). All regular prices exceed 6.6 and so
allow every one of the original regular additive bounds.
For weak first rows use
\[
  X^+=x_i+R+.08/x_i,
\]
and the displayed table for \(K^+\), allowing the larger \(1.70R\)
through price 10. The envelopes \(X^+\) and \(K^+\) are nondecreasing
affine in the shift on each stage interval, so the interpolation
argument after taking positive parts applies unchanged. The actual
\(C_i\) satisfies the separate bound required for \(P\).
The weak interval starts at the binary64 value nearest .399, strictly
below .4. The only weak pruning test uses (3), with no equal-cost
switch or shared row-contact hypothesis. The code **weak.cpp** rechecks
all weak or mixed comparisons in the stated dimensions and all ray
tests. A printed zero for the regular margin marks a finite regular
comparison inherited from the earlier certificate. The resulting
strict inequality gives \(V<E_k\).

The arithmetic uses the same [interval header](../uniform-small/interval.hpp)
and residual sign tests as the retained proof. Run [replay.sh](replay.sh)
here with C++17, pkg-config, MPFR and GMP. The auxiliary scalars use
directed MPFR throughout. The pair checker uses the original
outward-binary64 mode and MPFR elementary functions. The logs are
[scalar.log](scalar.log) and [weak.log](weak.log).

