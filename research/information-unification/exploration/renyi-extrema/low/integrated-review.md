# Review of the integrated endpoint argument

**Verdict.** I found no gap that changes the conclusion of [endpoint.tex](endpoint.tex) at 425 symbols. In particular Sections 4–6 exclude a supported all-low row even in the equality case \(V=B-2\). This conclusion uses the earlier profile, support, mass and reduction results as stated. It does not settle any larger dimension.

## Checks of the argument

- **Sections 1–3.** A reduced law with an all-low row has exactly one high in each of 424 columns. The slack comparison uses \(c=(B-2)/423\) after singling out one of them. The high-branch price restrictions cover all rows in \(M\). I checked the chord estimates in Section 3, the bounds used at small prices, and the signs in [extra.cpp](extra.cpp). The substitution for \(d_0\) is used only when its coefficient is negative. The positive denominator in the product bound is protected by \(\Delta\ge X^3/[3(H+u)]\).
- **Section 4.** Write \(\bar\rho=1-\bar D\). For clarity, in the less immediate case \(\bar\rho>\rho_{12}\), the high-price error is at most
  \[
  p_0h_0\bar\rho+(\delta+p_0h_0)(\rho_{12}-\bar\rho)
  =p_0h_0\rho_{12}+\delta(\rho_{12}-\bar\rho).
  \]
  This proves the claimed debit for either sign of \(\delta\). I checked the extra linear term, corner prices, interpolation, shared boundaries and tails in [local.cpp](local.cpp). In particular \(x\ell(s)\) is convex, so the penalty enters the lower interpolation bound with the correct sign. At the infinite end the debit .55 pays for .52 and the omitted penalty below .03.
- **Section 5.** The identity \(P_i=p_i\Delta_i\) gives \(v\mathbb E_\pi[xP/(c\Delta)]=\sum_M\gamma_i^2/c\), where \(\mathbb E_\pi\) denotes expectation. The factor \(1/2\) in the pair average cancels the two orientations of the exceptional rectangles. The coefficient \(bq-\delta+e_*\) equals \(\sum_J p_i(b-x_i)+p_a(b-x_a)+p_0(b+h_0)+e_*\). For negative \(\delta\) the right side is at most \(.000006-.21|\delta|\), which suffices without the extra-high bound. The two scalar alternatives after the tangent estimate give upper bounds \(15429/5600000\) and \(9477033/1494250000\) on \(D'\). In each alternative the constant before division by the remaining slope is below .0056, forcing \(N=0\).
- **Section 6.** I checked the separation from \(L_0\), the two scale estimates, the lower bound on \(q\), and the passage from \(H_a<3\) to \(H_a<2.73\). The derivative of the other low costs is zero on the negative axis, so the integration length is \(s_a-\max(s_0,0)\le3r\) even for a signed low row. The resulting \(.003r^3\) cost tolerance and \(I/p_0<.54\) suffice for [deletion.md](deletion.md). Deleting the column preserves the other means, lowers row costs weakly, and increases the gain strictly. Arbitrary finite support is allowed in \(R(423)\).

## Scope and reproducibility

I reviewed the source with SHA-256 prefix **56151a471509**. Local replays gave 5,884 leaves for the extra-high estimate, 3,146 rectangles and 2,079 tail boxes for the pair estimate, 6,446 boxes for the minimum-price charge and 100 intervals for the deletion inequality. I also recomputed the scalar bounds with rational arithmetic and checked sensitive logarithm and exponential comparisons with series bounds.

This is an AI review of the integration. I contributed the earlier charge and deletion arguments and portions of the support analysis. I checked the algebra of the scalar step directly and did not rerun Lean or all earlier dimension and support certificates during this review. The previous reduction theorem supplies both the all-high classification and the strict bound on \(R(423)\).
