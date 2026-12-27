# Independent review of the minimum-price removal and retained comparison

I found no blocking issue in the three proofs or the acceptance tests. The conclusion reviewed is exclusion of a reduced saturated maximizing law with a supported all-low row and \(7/5\le s_0<2\) for each integer \(7\le k=d-2\le69\), by comparison to the equal-scale relaxed witness on \(k\) columns. The strict charge inequality itself applies for every \(s_0<2\), including the origin. It does not by itself exclude an all-low optimum.

The reviewed SHA-256 prefixes are as follows.

| Argument | Proof | Certificate |
|---|---|---|
| [Strict charge](strict-charge.md) | a7f3121a6b93 | [223437015b1e](strict-charge.cpp) |
| [Compression](compression.md) | 5541670d3ec2 | [ffc684957177](compression.cpp) |
| [Retained comparison](retained.md) | 13e10a3fae34 | [c063942a3060](retained.cpp) |

I used the compatible pressure and contact equations from [the endpoint proof](../low/endpoint.tex), the [support calculation](../support-audit.md), and the [equal-scale witness construction](../uniform-small/relaxation.md). In particular there are \(k+1\) columns, a single supported low row, one distinct high row per column, positive prices, \(s_i>2\) on every high and \(\lambda_a\le s_a-2\) at a least price. Ties in that choice do not affect the calculation. The witness needs feasibility, without any further assumption about uniqueness or exact optimality in the relaxation.

## Scalar bounds

* Subtracting the high's own priced value before forming the quotient gives \(C=r-x_a-\lambda/r\). The identity \(C+d=x_a/r\) has the sign needed for \(p_ax_a=\sum_{i\ne a}p_iT(s_i)\). The reduced quotient \(B\) increases in the deficit for a fixed positive price. The integral formula for \(L\) gives the required monotonicity on both sides of zero.
* With \(v=-\log(1-z)\), the derivative of \(F(z)\) is \((1+v)(\lambda+2\varphi(e^{-v}))/v^2-d\). The lower bound through \(v=1\) and monotone decrease thereafter justify the minimum-at-an-end argument. The value at \(z=1\) is \(1-\lambda-d\) even for negative multiplier. For \(r\le1/16\) the displayed estimates at \(Y=1-.685r\) give \(F>.17r^2\), while \((t-2)T(t)<.224r^2\) for \(t>2\). At \(r\ge49\) the bound \(C>1+\lambda\) forces the origin.
* The finite check rounds \(2/3\) upward before testing against the lower bound on \(F\). In the contact prune the maximum over the high interval occurs at an endpoint, and the lower price gives the larger comparison. The slab upper products use the left endpoint for \(G\) and the right for \(B\). A nonpositive upper bound on either required positive factor cannot hide a positive contribution.
* For compression the bound \(H_a<18\) is independent of dimension. Indeed \(A\le\lambda+.6\) and \(\lambda\le s_a-2\) give \(2s_a\ge H_a+1.4\) and \(s_a(\log H_a-1)\le H_a-1.4\). These are inconsistent at 18 and beyond. The tiny \(r\) estimates use \(w^2/3\le\lambda/r^2\le1/3\) and \(w>.957\), where \(w=z_*/r\). In particular \(.669(.690+.696)<5.6(.17)\), and \(y(C_y-R)\le1.5F+\lambda R/r<3.2R\).
* On the remaining boxes the upper deficit cutoff includes the reverse switch, whose difference can cross from positive to negative only once. The lower cutoff uses the quotient or common contact. The monotonicity test at the upper \(v\) suffices for enclosing \(F\) throughout. The code intersects the bounds for \(T_*\) with \(h_0-F\). The additional lower comparison on \(d+\lambda/2+R(1+1/r)\) gives \(C_y\ge R(1-z_y)\). The partner slabs bound \(C_y-R\), which can have either sign.
* For the \(q\) secant at \(t>2\) the sign of its price derivative is the sign of \(tU_2-2U_t\), with \(U_t/U_2\) increasing in price. Thus the endpoints suffice for the lower bound. On the other side of two, \(q_{s_0}-q_2\) decreases in price. The table rounds \(h_0,x_a\) upward, covers the endpoint indices 308 and 384 and uses the tighter applicable affine cap on a price interval straddling a threshold. The curvature check through \(t=3.5\) includes that endpoint. Beyond it the mixed \(W+q\) check needs only the sign. I also checked the lower price floors at \(x=4,5,6\) and the analytic extension above price 36.

## Count and pair test

1. Balance and the charge identity give \(v=b+e+R\) exactly. After the substitution for \(p_0\), the difference between the subtracted term for \(y\) and \((y+C_y)D_y\) is
\[
 C_y(D_a-D_y)+R(1+z_y/r)(L-D_a).
\]
It is nonnegative by the two secant comparisons and \(C_y\le h_0(1+z_y/r)/(1+z_*/r)\). Applying the tangent inequality to the \(k\) retained pressures now requires \(\mathbb E F_R\ge1\). This is an algebraic count and needs no claim that the retained law alone is feasible.
2. The same actual \(\pi\) works at all stages because \(P(x)\le(b+R)/(x+C_x)\) at the actual shift. Interpolate \((b+R)F_R\), using fixed first and second rows and prices. The products with a positive part are convex on both pieces. For weak prices below .25 this follows from a constant upper numerator factor. For higher prices the slope of the price allowance dominates \(D_y\). Both nonzero stages are strict, so equality at the center when \(R=0\) leaves no gap at a positive shift.
3. For regular rows I checked the centered Hessian against the two witness identities, the price tangent when the \(W_2\) coefficient is negative, the quadratic test on both sides of the trial price and the fallback. The interpolation numerator has \(2NN''-(N')^2=4\zeta-R^2\ge0\). The right side after multiplication is separately concave since \(xP(x)\) is concave. The upward splits at \(5/X,6/X\) and the extra .01 in the corner pressure tests permit a single valid pressure allowance throughout each rectangle. The tail checks use \(K^+\le m\) and the smaller \(c=b/k\).
4. The analytic weak region \(x\le.011\) overlaps the first numerical endpoint .01. The denominator lower corner is valid for each choice of \(J\). The cost and pressure prunes have the necessary direction, including the cost hypothesis for the common contact prune. At \(m=0\) the low roots are limits from positive prices. The adjacent formulas cover \(x=2,4\) and all shared price endpoints. For a nonpositive upper price numerator the required target has already been tested positive. The weak pair split requires both directions. The mixed test charges one regular interpolation error, and dropping the tail secant is safe. The reused weak cells are independent of dimension and store all three shifts. Both caches of regular price bounds are cleared between stages.

## Replays and scope

I rebuilt and reran the entire strict charge calculation with directed MPFR and obtained 8,834 boxes, 183 pruned by the final sign check, and 32,972 positive slabs. I also rebuilt the retained certificate with C++17, no fast math or fused contraction, and its default [interval arithmetic](../uniform-small/interval.hpp) (SHA-256 prefix 49688f2abc58). The six rows for \(k=7,69\) matched [retained.log](retained.log) exactly. I checked the log covers all 189 integer-stage combinations in sequence and summed 569,694 regular rectangles, 8,919 regular rays, 408,850 mixed boxes and 23,481 weak pairs. I reviewed the [compression log](compression.log) and source and relied on the recorded runs for the full compression and interior retained grids. This is a mathematical and source review outside a proof assistant.
