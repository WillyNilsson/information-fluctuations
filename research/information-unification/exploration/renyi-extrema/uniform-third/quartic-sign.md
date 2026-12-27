# Strict quartic coefficient at every two-output transition

Use [transition.md](transition.md). Write \(T=1+t\) and expand the two-output objective at fixed \(r\) as
\[
 M_T(m)=b_t(C)+A m^2+K m^4+O(m^6).
\]
**Claim.** For every \(r>0\), at the unique order \(t=t_A(C)\) with \(A=0\) one has \(K<0\).

Thus the BSC remains a strict local maximum in the two-output family at the critical order. On the asymmetric side of this transition a unique nearby local maximum up to relabeling emerges with \(m^2\sim-A/(2K_*)\) and gain \(\sim-A^2/(4K_*)\), where \(K_*\) is the quartic coefficient at the transition. Indeed the objective is analytic and strictly concave in \(m^2\) near each such point, and the quadratic coefficient crosses transversally. These are local assertions.

## Exact coefficients

Write \(x=x(0)\), \(U=1-x^2,\ g=x/r,\ d=1-g\) as before. The next terms in the implicit expansion
\(x(m)=x-gm+h m^2+j m^3+k m^4+O(m^5)\)
are
\[
 \begin{split}
 h&=-[g^2/(2U)-g+1/2]/r,\\
 j&=[gh/U+xg^3/(3U^2)-h-x/3]/r,\\
 k&=-[(h^2-2gj)/(2U)+xg^2h/U^2+(1+3x^2)g^4/(12U^3)+j-g/3+1/4]/r.
 \end{split}
\]
They follow by matching powers in the fixed-divergence equation. The prior has expansion \(2p(m)=1+p_1m+p_3m^3+O(m^5)\), where \(p_1=-d/x,\ p_3=(-j-p_1h)/x\). For \(\sigma=\pm1\), let \(P_i^\sigma\) be the coefficient of \(m^i\) in
\[
 (1+\sigma p_1m+\sigma p_3m^3)(1-m)^{-t}
 \left(1+\frac{-gm+\sigma h m^2+j m^3+\sigma k m^4}{1+\sigma x}\right)^T .
\]
Then
\[
 2K/(1+x)^T=P_4^++e^{-2rT}P_4^-,
 \quad 2A/(1+x)^T=P_2^++e^{-2rT}P_2^-.
\]
Indeed pair the two high likelihoods and the two low ones in the product law, changing \(m\) to \(-m\) where necessary. Also \(P_i^-(r)=P_i^+(-r)\), by the parities of the displayed formulas.

## A short series test for \(0<r\le3/4\)

Here \(13/8<t_A<7/4\) by [transition.md](transition.md) and a single directed check at \(r=3/4\). Test the sign of \(K-A\) for the *whole* order box. After multiplication by \(\cosh^T r\) this difference is the even part of
\[
 E(r)=e^{Tr}\left(P_4^+(r)-P_2^+(r)\right).
\]
Its even part vanishes to order at least six. Indeed the analytic coordinates from Section 4 of [global-transition.md](global-transition.md) give \(M=1+C\Phi(t,C,v)\), \(v=8C m^2/(1-m^2)\). The construction of \(\Phi\) is analytic near \(C=v=0\) for every fixed positive \(t\), and gives \(K-A=32C^3\Phi_{vv}(t,C,0)\), with \(C=O(r^2)\).

To bound the tail, the apparent singularities of \(g,h,j,k,p_1,p_3\) at zero are removable. This follows by series substitution, starting with \(g=1-r^2/3+O(r^4)\), \(h=-r/2+O(r^3)\), \(j=O(r^2)\) and \(k=O(r)\). There are no other singularities for \(|r|\le1\). On the boundary,
\[
 |\cosh r|\le\cosh 1<1.544,\quad |\cosh r|\ge2-\cosh 1,\quad
 2-\sinh 1\le|\sinh r|\le\sinh 1<1.176 .
\]
Hence \(|x|,|g|<2.6,\ |1/x|<2,\ |1/U|<2.4,\ |1/(1+x)|<4.22\). Substitution gives
\[
 |h|<12,\quad |j|<200,\quad |k|<4000,\quad |p_1|<7.2,\quad |p_3|<600 .
\]
On \(|m|\le1/32\) the perturbation added to 1 inside the last power defining \(P_i^+\) has modulus below .44. Thus the product there has modulus below \(1.25\cdot1.1\cdot3\), and Cauchy's bound in \(m\) gives \(|E(r)|<16\cdot1.25\cdot1.1\cdot3(32^4+32^2)<10^8\). Cauchy's bound in \(r\) now controls the even tail after degree 144, divided by \(r^6\), by
\[
 10^8(3/4)^{140}/[1-(3/4)^2]<2^{-28}.
\]

The [verifier](local4.cpp) computes coefficient enclosures by convolution and power-series division through degree 152. Eight extra positions cover the divisions by \(r\), which consume at most five terms along any dependency path. The expression \(P_4^+-P_2^+\) is polynomial in \(t\) of degree at most four, so interpolating at \(t=7/4+i\), \(i=-2,-1,0,1,2\), gives its exact polynomial basis before interval evaluation. The program multiplies by the exponential series, removes powers below six, and uses Horner evaluation for the remaining even series in \(r^2\). The upper endpoint must be less than \(-2^{-28}\). This succeeded on 32 closed slabs in \(t\).

## The bounded range \(3/4\le r\le8\)

For every interval in \(r\), the program brackets the critical orders at its two endpoints by strict directed signs of \(D(t,r)\) from [transition.md](transition.md), starting at \(13/8,4096\). Bisection stops after 28 steps or on an undecided test. Monotonicity then supplies an interval covering all intermediate critical orders. Using \(s=e^{-2r}\) gives \(x=(1-s)/(1+s)\), \(1/U=(1+s)^2/(4s)\). Direct interval evaluation of \(P_4^++e^{-2rT}P_4^-\) proves strict negativity. The accepted cover consisted of 4,329 closed intervals. Unresolved boxes trigger failure in both tests.

For replay, run `sh local4.sh` in this directory with C++17, pkg-config, MPFR and GMP. The [interval operations](../uniform-binary/directed.hpp) use the full MPFR path with outward rounding. All initial endpoints and stencil positions are dyadic. [Recorded output](local4.log).

## The unbounded range \(r\ge8\)

Put \(q=r^3U\), \(\theta=Tq\). Here \(x>.99,\ U\le4e^{-2r},\ q<.0003\). We have \(t>1000,\ \theta<1\). To see this, write the critical equation as
\[
 \frac1{tr}=1-x+\frac{2}{e^{2tr}-1}
 +\frac{2d}{S^2-1}\frac{t B(tr)-B(r)}{t+1},\qquad S^2=g^2/U.
\]
The first two terms are each at most \(U\), since \(t>5/3\), and \(2d/(S^2-1)\) lies between \(1.75r^2U\) and \(2.1r^2U\). Thus \(1/(tr)\le2.2r^2U\), implying \(t>1000\). The final fraction then exceeds .98, yielding \(tq<.59\) and hence \(\theta<1\).

The exact coefficient recurrences give
\[
 |h|q<.51,\qquad |j|q^2/r^2<.41,\qquad .19<-k q^3/r^4<.5 .
\]
For \(h\) use \(1/2+r^2U/2\), and for \(j\) use \(.51/r+1/3+.51U+qU/3\). For the third estimate the main term is \((1+3x^2)x^4/12>.315\), at most \(1/3\), and the combined remainder has magnitude below \(.51^2/(2r^2)+.41/r+.51/r+.001\).

Rescale \(m=qz\) in the high branch. The power with exponent \(T\) becomes \((1+q\sum_{i=1}^4 a_i z^i)^T\), where
\[
 |a_1|\le.07,\quad |a_2|\le.26,\quad |a_3|\le.21r^2,\quad
 -.26r^4<a_4<-.095r^4 .
\]
Write its coefficients as \(Y_i\). Expansion using \(\theta\le1\) gives
\[
 |Y_1|/\theta\le.07,\quad |Y_2|/\theta\le.27,\quad
 |Y_3|/\theta\le.22r^2,\quad |Y_4/\theta-a_4|\le.02r^2 .
\]
For the last bound sum \(.07(.21r^2)+.26^2/2+.07^2(.26)/2+.07^4/24\). The coefficients of \((1-qz)^{-t}\) of degrees one to four are bounded by \(\theta\), by the consecutive coefficient ratio. After multiplying by this factor, the degree-four coefficient divided by \(\theta\) differs from \(a_4\) by at most \(.24r^2+1.34\), and the degree-three and degree-one coefficients divided by \(\theta\) have magnitudes at most \(.25r^2,1.07\). Since \(|p_1 q|\le2q,\ |p_3 q^3|\le .5r^2q\), it follows that
\[
       P_4^+q^4/\theta<-.09r^4 .
\]
The sum of absolute contributions is at most \(.27r^4\) after the same scaling. On the other branch, changing \(1+x\) to \(1-x\) in the power coefficients costs at most \(e^{8r}\), since each monomial uses at most four factors of the reciprocal. The weight \(e^{-2rT}\) absorbs this with room to spare. Hence \(K<0\) also on the unbounded range.
