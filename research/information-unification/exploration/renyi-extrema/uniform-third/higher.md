# Three outputs suffice at every higher order

Fix an interior capacity \(C\) and a feasible Shannon-optimal prior \((p,q)\) as in [quadrature.md](quadrature.md). Use the same functions \(h,g\), posterior \(Z\), and constraint moments. Outputs with identical posteriors are merged.

**Theorem.** For every real \(\alpha>4\), the maximizing posterior law at these fixed data is unique and has at most three points. For each such order some data require three points, even at the uniform prior. Together with [order4.md](order4.md), this gives the exact worst-case number of outputs needed at a fixed prior and capacity. The bound of three also suffices when the prior is optimized. The example addresses sharpness only when the prior is fixed.

## Why a fourth contact is impossible

Take \(t=\alpha-1>3\), and \(T(z)=p^{-t}z^{1+t}+q^{-t}(1-z)^{1+t}\). The convex hull of \((z,h(z),g(z),T(z))\) for \(0\le z\le1\) is compact by finite-dimensional convexity. Its points are exactly the means under finite posterior laws. The maximum in the last coordinate exists at the prescribed first three coordinates.

Write \(a,b\) for the two-node representation of the constraints. If either is an endpoint, the entire law is already determined by Section 1 of [quadrature.md](quadrature.md). Otherwise the first three prescribed coordinates are interior to the projected convex hull. If there were a supporting plane, a nonzero combination of \(1,z,h,g\) of constant sign would vanish at both \(a,b\). Each zero would be double, impossible since the second derivative multiplied by \(z(1-z)\) is affine. The hull is full dimensional in the projection by the same independence.

A supporting hyperplane at the upper value therefore gives a majorant
\[
 R_0(z)=A+Bz+Dh(z)+Eg(z)-T(z)\ge0
\]
whose zeros include the support of every maximizer. For example, separate the points directly above the maximum from the hull and take a limit of unit normals. The last coordinate of the limiting normal is nonnegative, and interiority of the projection excludes zero.

Let \(W=z(1-z)R_0''\). Then \(W\) is affine minus \(t(1+t)[p^{-t}z^t(1-z)+q^{-t}(1-z)^t z]\). Put \(c=2/(t+1)\), \(d=(t-1)/(t+1)\), so \(0<c<d<1\). The sign of \(W''\) is that of
\[
 p^{-t}z^{t-2}(z-d)+q^{-t}(1-z)^{t-2}(c-z).
\]
It is negative on \([c,d]\). On \((0,c)\) its only zero solves
\[
 \left(\frac z{1-z}\right)^{t-2}\frac{d-z}{c-z}=(p/q)^t .
\]
The left side increases strictly from zero to infinity. Reflection deals with \((d,1)\). Hence the signs of \(W''\) are \(+,-,+\).

If \(R_0\) had four distinct zeros, its second derivative would take the signs \(-,+,-,+,-\) at five successive interior points. Indeed, each interval between zeros contains a point with negative second derivative, since a convex function with zero endpoint values cannot be positive there. There is no interval of zeros by the formula for \(W''\). Near either of the two inner zeros the second derivative must be positive somewhere, since a nonnegative concave function with an interior zero would vanish locally. Thus \(W\) has the same five alternating signs. Two applications of the mean value theorem force \(W''\) to take signs \(-,+,-\) in order, a contradiction.

All maximizing laws are consequently supported on one common set of at most three points. Their masses are determined uniquely by \(1,z,h\), by strict convexity of \(h\). This proves the theorem. Sharpness follows from the uniform-prior construction in [order4.md](order4.md). A global maximum also exists. In a maximizing sequence with at most three outputs one may take limits of the priors, posterior values and masses. The prior bound \(1/e\le p\le1/2\) keeps the moment formulas continuous, and the limiting data satisfy the same channel constraints.

## A two-parameter formula at a fixed prior

There is a convenient exact search domain for the higher orders. Keep the two-node candidate. For every
\[
       0\le r<a,\qquad b<s\le1,
\]
construct a law on \(r,x,s\) as follows. For \(f=h,g\), write \(L_f\) for its chord on \([r,s]\), \(D_f(z)=L_f(z)-f(z)\), and let \(\Delta_f=L_f(p)-E_{ab}f\). The middle point is the unique solution in \((a,b)\) of
\[
 D_g(x)/D_h(x)=\Delta_g/\Delta_h .
\]
Indeed \(D_h>0\) in \((r,s)\), and the ratio is continuous and injective. Equal values at two distinct interior points would produce a nonzero combination of \(1,z,h,g\) with four zeros. The target ratio is a strictly weighted average of the values at \(a,b\), since \(\Delta_f=E_{ab}D_f\).

Put mass \(\lambda=\Delta_h/D_h(x)\) at \(x\), then solve for the two remaining masses by total mass and mean. The resulting signed law has all four required moments, including the \(g\) moment by the ratio equation. Its endpoint masses are positive by interlacing, as proved below. Conversely every distinct three-node representation is obtained this way. Thus the exact upper value is the maximum of \(E_{ab}T\) and these three-point expectations of \(T\). The two-node boundary can equivalently be included at \(r=a\) or \(s=b\). Compactness and uniqueness of the boundary law show that the values extend continuously to these faces.

For the interlacing assertion, evaluation of \(1,z,h,g\) on any four ordered distinct points has determinant of constant nonzero sign, by the zero count and connectedness. The null vector for evaluation on five ordered points therefore has strictly alternating signs, by the cofactor formula. A three-node representation different from \(E_{ab}\) must have five distinct points in their combined support by invertibility on four or fewer. Taking their difference, the three positive entries must occupy positions one, three and five. This proves interlacing. Applied to the signed construction above, it proves positivity of both endpoint masses and also justifies uniqueness of the boundary law when the support is confined to \([a,s]\) or \([r,b]\).
