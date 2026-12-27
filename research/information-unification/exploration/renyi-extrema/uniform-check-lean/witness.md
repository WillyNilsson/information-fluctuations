# An independent integer-interval test of the witnesses

The earlier witness proof in [relaxation.md](../uniform-small/relaxation.md) solves two equations for a high ratio and a small price correction. I checked the results independently by solving a five-variable system for all three entry types and their common row and column multipliers. This comparison checks the candidate parameters used by the local proofs. Optimality among arbitrary profiles still depends on the other parts of the main proof.

## Equations and derivatives

Use \(k\) rare columns and the unknowns \(H,s,\lambda,v,w\). Put
\[
 u=e^{-v},\quad \ell=e^{-w},\quad
 \varphi(t)=t\log t-t+1,\quad h(t)=(t-1)^2-2\varphi(t),
\]
\[
 D=\varphi(H)+(k-1)\varphi(u),\qquad
 A=(H-1)^2+(k-1)(u-1)^2,\qquad
 d=H+(k-1)u-k.
\]
The three entries are stationary at the common price exactly when
\[
  2(H-1)-s\log H-\lambda=0,\quad
  2(u-1)+sv-\lambda=0,\quad
  2(\ell-1)+2w-\lambda=0 .
\]
Equate the two priced row gains and impose the column-scale equation after clearing the mass denominator. This gives
\[
 A-2D-\lambda d-k[h(\ell)-\lambda(\ell-1)]=0,
 \qquad
 (1-\ell)(A-sD)+d\,h(\ell)=0 .
\]
Indeed the scale is \(a=1/D\), and the mass per high and the remaining mass are
\[
 p=\frac{1-\ell}{d+k(1-\ell)},\qquad \rho=1-kp=\frac d{d+k(1-\ell)}.
\]
The second equation divided by the common denominator is \(p(A-sD)+\rho h(\ell)=0\). By the first equation and balance it is equivalent to
\(h(\ell)-\lambda(\ell-1)=p(s-2)D\). The high stationarity identity gives
\(\epsilon=H-2\log H-\lambda\) and \(s-2=(H-2+\epsilon)/\log H\). Subtracting the priced value of \(\ell\) from that of \(H\) gives \(H\epsilon-\ell(2-\ell)\). The off-diagonal difference is the negative of \(W_2-W_s-(s-2)\varphi(u)\). This proves equivalence to the two witness conditions in the original coordinates.

For differentiation write dots for directional changes. The implementation uses
\[
 \dot u=-u\dot v,\quad \dot\ell=-\ell\dot w,\quad
 \dot D=\log H\,\dot H-(k-1)v\dot u,\quad
 \dot d=\dot H+(k-1)\dot u,\quad
 \dot A=2(H-1)\dot H+2(k-1)(u-1)\dot u,
\]
and \(\dot h(\ell)=2(\ell-1+w)\dot\ell\). The product rule then supplies the five columns of the Jacobian.

## Rigorous enclosures

In [witness.py](witness.py), native floating-point operations only produce proposals. The center \(z\) and square preconditioner \(B\) are rounded to multiples of \(2^{-180}\). Every subsequent operation in the acceptance tests uses integer endpoints in these units. Products take the extreme cross-products, and divisions test strict positivity of the denominator and round both endpoint quotients outwards. No native logarithm, exponential or matrix inverse is trusted in the acceptance tests.

For the logarithm of \(x\ge1\), divide by \(2^m\) to reach \(1\le y<2\), then take \(t=(y-1)/(y+1)\). The logarithm of two uses \(t=1/3\). Truncating \(2\operatorname{atanh}(t)\) after \(N=64\) terms misses at most
\[
  \frac{2(1/3)^{2N+1}}{(2N+1)(1-1/9)}<2^{-180}.
\]
The exponential of \(-v\) or \(-w\) uses the interval \(0\le v,w\le512\). Divide the exponent by 4096, take the alternating Taylor polynomial through degree 36 and widen by one unit. The next term is at most \((1/8)^{37}/37!<2^{-180}\). Square twelve times and intersect with the unit interval. In particular very small \(\ell\) is allowed an enclosure touching zero. All expressions use \(\log\ell=-w\) rather than taking an interval logarithm at zero.

For the five-dimensional residual \(F\), the program encloses the Jacobian \(J\) throughout \(\|x-z\|_\infty\le 2^{-20}\). The acceptance requirements are
\[
  \|I-BJ\|_\infty<1/1000,\qquad
  \|BF(z)\|_\infty<2^{-117},
\]
using maximum absolute row sum for matrices. Therefore \(x\mapsto x-BF(x)\) is a contraction into both concentric closed boxes of radii \(2^{-20}\) and \(2^{-116}\). The matrix norm bound makes \(BJ(z)\) invertible, hence \(B\) invertible. This proves existence of a zero in the smaller box and uniqueness throughout the larger one. No global root count is needed.

[The optional C++ comparison](hull.cpp) exports native intervals for \(H,s,\lambda,v,w\) in hexadecimal binary64, using \(v=(\lambda+2-2u)/s\) and \(w=(\lambda+2-2\ell)/2\). The Python script imports these values as exact fractions and checks containment in the larger uniqueness box. Thus the original witness roots in the two directed-arithmetic modes agree with the independently certified ones. This step uses the original proved enclosures only to identify the roots.

## Consequences and limits

The tests use the smaller box to bound the actual candidate \(E_k=2+kp(s-2)\), both witness gaps, both coefficients of [the curvature estimate](../uniform-finite/curvature.tex) and the two determinants from [the analytic proof](../uniform-finite/analytic.tex). For the mean block the second off-diagonal formula \(L+kgv_0-[H-u+k(u-\ell)]/(s-2)\) is used instead of the formula in [blocks.cpp](../uniform-finite/blocks.cpp). These agree by stationarity and balance.

The resulting enclosures meet the recorded lower and upper bounds in [all.log](../uniform-small/all.log), [curvature.log](../uniform-finite/curvature.log) and [blocks.log](../uniform-finite/blocks.log). Positivity at \(k=423\) in this check concerns the losing witness there. It does not identify the curvature of the actual optimum at \(d=425\).

| Comparison | Certified range |
| --- | --- |
| \(E_{422}-B_{423}\) | \(0.00011759968709823519\) to \(0.00011759968709823520\) |
| \(B_{424}-E_{423}\) | \(0.00003918737074684010\) to \(0.00003918737074684011\) |
| \(E_{71}-B_{73}\) | \(0.00071987967773092631\) to \(0.00071987967773092632\) |
| \(B_{74}-E_{72}\) | \(0.00073048298194896531\) to \(0.00073048298194896532\) |

From the package root run

~~~sh
python3 -B uniform-check-lean/witness.py
sh uniform-check-lean/crosscheck.sh
~~~

The second command includes the first acceptance checks and also runs the native comparisons using C++17, MPFR and GMP. [The transcript](crosscheck.log) prints certified floors in units of \(10^{-20}\) for seven selected values, while testing the two orderings on all 423 dimensions. This is a separate computational proof of witness properties. The global inequalities over arbitrary competing profiles and their numerical engines require the component arguments in the full package.
