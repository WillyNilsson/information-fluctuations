# A uniform exclusion of a single exceptional high

This separate consequence of the new deletion argument works beyond the finite comparisons. All logarithms are natural. Use the profile theorem and compatible contact equations as in [endpoint.tex](endpoint.tex). Write \(k=d-1,\ l=\log k,\ M=k/l\).

**Proposition.** Suppose \(l\ge20\). In a reduced saturated global optimizer with an all-low row, at least two of the \(k\) highs must be below \(k/2\).

The large alphabet is arbitrary. No upper ratio bound on the scales, upper bound on the highs, or bound on the signed low multiplier is assumed. The proof does not cover multiple small highs or optimizers without an all-low row.

## Elementary estimates

Assume to the contrary all highs except possibly \(a\) are at least \(k/2\). Use \(i,j\) for those other indices, and call them the remaining indices. There is one high per column. Write \(s=s_i\) for the shifted multiplier at a high \(H=H_i\). The all-low contact has \(s_0<2\), every high has \(s>2\), and \(\lambda_i\le H_i-2\) at \(H_i\ge e\). These support arguments in [support-audit.md](../support-audit.md) and Section 3 of the endpoint proof have no dimension restriction. In the proof excluding \(s_0\ge2\) the small-high certificate uses only the scalar price and multiplier conditions. The Jensen estimate and permutation lower bound give
\[
 (1-2/k)M\le B_k\le\bar s\le k^2/\varphi(k+1)\le1.053M .
\]
Put \(S=\sum_{i\ne a}a_i\), here and below summing only columns. First \(S\le 2/(l-1.7)<.11\) from \(a_i\varphi(H_i)\le1\). Thus \(a_a\ge1-S>.89\) by the all-low cost, \(H_a<3,\ s_a<4\). Set \(r=H_a-1\). We have \(\lambda_a\le r^2/3<4/3\), \(a_a r^2<4\) by monotonicity of \((H-1)^2/\varphi(H)\).

Write \(P,P',A,X\) as in the endpoint proof, and \(F(\lambda)=2+\lambda-P/P'\). At any remaining price, \(A-\lambda\le4\). Indeed for \(s_0\ge0\), every quotient \(W_t/z_t\le\lambda+1\). For the origin \(s_0=-w\le0\), the positive highs satisfy \(W_t/z_t\le\lambda\), so
\[
 A-\lambda\le p_0(1+w)/P'(\lambda),\qquad
 p_0(1+w)\le P(\lambda_a)=A_aP'(\lambda_a)\le 2P'(\lambda_a).
\]
Here \(A_a<2\), every price is at least \(e-2\) by switching, and \(P'(\lambda_a)\le2P'(\lambda)\) by concavity of the individual deficits in price and their nonnegative intercepts. In particular \(p_0(-s_0)_+\le2\).

Consequently for a remaining high,
\[
 s\ge H/\log H\ge .5M,\quad s\le2H/\log H,\quad
 \lambda\ge H-s-4>.89H\ge.445 k .
\]
Now \(P'\ge\lambda/(\lambda+\bar s+2)>.89\) by Jensen, and \(P'=p_i X_i\le p_iH_i\). This improves \(S\) to \(1/[.89(l-1.7)]<1.23/l\).

## Controlling arbitrarily large highs

Use the two equations of [pressure.tex](../cutoff/pressure.tex), Section 3, derived from the exact contact and cost identities. With \(u=U(\lambda,s)\), \(L=\log H-1+2u/s\) they are
\[
 H=s(\log H-1)+u+F,\qquad
 s=F+L J(s)/Q'(s).
\]
For \(z_j(t)=1-U(\lambda_j,t)\), \(f_j(z)=z^2+\lambda_j z\), the definitions and the contact at row zero give
\[
 Q'(s)=1-\sum_j a_j\varphi(U(\lambda_j,s)),\qquad
 J(s)=\sum_j a_j\{f_j(z_j(s_0))-f_j(z_j(s))\}.
\]
Both displays with sums over \(j\) include column \(a\). Indeed \(W_t+t\varphi(U)=f_j(z_j(t))\), \(Q(s_0)=Q'(s_0)=0\). Also
\[
 F=\bar s+1-\frac{\operatorname{Cov}(t,U)+\mathbb E[U(\lambda+1-U)]}{1-\mathbb E U}
 \le\bar s+1
\]
since \(U\) is nondecreasing in the random multiplier \(t\).

At the remaining multipliers \(s\ge.5M\), \(z_a(s)\le \lambda_a/(s-2)\). Thus \(a_a z_a(s)^2\le2/(s-2)^2\), since \(a_a\lambda_a^2\le a_ar^4/9<2\). Using \(\varphi(1-z)\le z^2\) gives \(Q'>.937\). Every term of \(J\) is nonnegative. Column \(a\) contributes at least \(1-S-2/(s-2)^2>.93\), and at most \(2+4/3<4\), using \(z^2\le2\varphi(1-z)\) and \(a_a\lambda_a<4/3\). A remaining term before multiplication by its scale is at most
\[
 U(\lambda_j,s)(\lambda_j+2-U(\lambda_j,s))=U(sv+U),\qquad v=-\log U(\lambda_j,s).
\]
This is at most \(s/e+1\), also at most \(H_j\). Hence \(J\le4+k/(l-1.7)<1.1M\). Since \(s-F=LJ/Q'\ge.93(l-1.7)>1>u\), we have \(H\le s\log H\le1.25M\log^2 H\), forcing \(\log H<1.3l\) by testing \(H=k^{1.3}\) and using monotonicity of \(H/\log^2 H\).

For transparency the successive improvements are given explicitly. Write \(Z\) for an upper bound on \(\log H/l\). If \(v e^{-v}\le D\) in all remaining columns, then
\[
 (1-1.23 Z D/.937)s\le\bar s+1+Zl(4+1.23/l)/.937 .
\]
With \(Z=1.3,D=1/e\) this gives \(s<2.9M\), hence \(H<3.77k\) and \(Z=1.07\) works. A second application gives \(s<2.21M\). Now \(v\ge\lambda_j/s\ge .20l\), so take \(D=.20l e^{-.20l}\) to get \(s<1.19M\), then \(D=.37l e^{-.37l}\) to get \(s<1.07M\). All numerical bounds are weakest at \(l=20\), since \(l^2e^{-l}\) and the displayed upper bounds on \(D\) decrease.

## Forcing mass on the two excluded rows

At a remaining price the covariance formula gives
\[
 0\le\bar s+1-F\le
 \frac{(\lambda+1+1.07M)e^{-\lambda/(1.07M)}}{.89}.
\]
The right side decreases in price. At \(.445k\) it is below \(.57 k e^{-.415l}<.003M\). Thus \(F,s>.996M\), and the first high equation gives \(H>.961k\) and \(\lambda=H-s+u+F-2>.957k\). Hence we can use \(D=.89l e^{-.89l}\) and the improved covariance loss \(1.15 k e^{-.89l}\). More explicitly,
\[
 F\ge\bar s+1-1.15 k e^{-.89l},\quad
 s\le\bar s+1+1.07l(4+(1.23/l)(1+1.07M D))/.937 .
\]
These place both \(s\) and \(F\) within \(.02M/l\) of \(\bar s\). For example \(l^2 e^{-.89l}<.000008\) and \(l^3e^{-l}<.000017\) throughout. The identity
\[
 \lambda=s(\log H-2)+2F+2u-2
\]
now gives \(\lambda/s_{\max}>l-.1\), since \(\log H>l-.04\) and \(s_{\max}\le\bar s+.02M/l\). Reapply the decreasing covariance bound with \(s_{\max}\) in place of \(1.07M\), testing at \((l-.1)s_{\max}\). The loss is at most \(1.5\), so
\[
 s\ge\bar s-.5+.93(l-1.04)>\bar s+.85l.
\]
Write \(q=p_a+p_0\), \(I=\sum_{i\ne a,0}p_i/(s_i-2)\). Averaging the last estimate gives \(q(\bar s+.85l)\ge .85l-2\), so \(q>.65l/M\) and \(I<1.01/M\). As in Section 6 of the endpoint proof \(q\le2p_0+rI/3\), hence \(p_0>.25l/M\) and \(I/p_0<.54\).

Finally \(S<.45,\ s_a<4\), and every other price exceeds 37. The same cost derivative argument as in the endpoint proof gives \(r<1.73\) and a cost difference at most \(.003 r^3\). The [scalar deletion lemma](deletion.md) proves the column has negative gain. Deleting it and filling the slack after reducing weights as in [neighbors.md](neighbors.md) strictly improves the global objective. This proves the proposition.

The rational comparisons at the lower endpoint are in [single.py](single.py). They bound negative exponentials by reciprocals of positive Taylor sums through degree 80.
