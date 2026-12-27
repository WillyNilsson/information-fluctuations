# A possible extension of the scale equations to optimizers without slack

This remark concerns the relaxation \(R(k)\) with arbitrary finite support and freely varying positive scales. It is a possible next step beyond the slack argument in [rigidity.tex](rigidity.tex). It does not settle rigidity without slack or apply directly to a model with a fixed limit on the number of rows.

Let \(a_j>0\), \(p_i>0\) and \(r_i=(r_{ij})\) describe a finite optimizer, with value \(V\). Write
\[
 G_a(r)=\sum_j a_j h(r_j),\qquad C_a(r)=\sum_j a_j\varphi(r_j).
\]
Thus \(\sum_i p_i=1\), \(\sum_i p_i(r_i-\mathbf1)=0\), and \(C_a(r_i)\le1\). Here \(\varphi(r)=r\log r-r+1\) and \(h(r)=(r-1)^2-2\varphi(r)\), with the continuous values at zero.

**Claim.** One can choose a single vector of prices \(a_j\lambda_j\) and nonnegative multipliers \(m_i\) satisfying all of
\[
\begin{aligned}
 G_a(r)-\sum_j a_j\lambda_j(r_j-1)&\le V
      &&(r\ge0,\ C_a(r)\le1),\\
 h'(r_{ij})-m_i\log r_{ij}&=\lambda_j,
      &m_i(C_a(r_i)-1)&=0,\\
 \sum_i p_i\bigl[h(r_{ij})-m_i\varphi(r_{ij})\bigr]&=0
      &&(1\le j\le k).
\end{aligned}
\]
The first inequality is an equality on each supported row, and \(\sum_i p_i m_i=V\).

**Interior entries.** At the optimal scales the cost sublevel set is compact and contains \(\mathbf1\) in its interior. Supporting the convex hull of the graph of \(G_a\) over that mean gives a finite affine majorant, tight at every supported row. No such row has a zero entry, since increasing it slightly saves cost and \(h'(0+)=+\infty\). This preliminary supporting plane is used only to justify differentiability.

**Finite test sets.** Choose any finite collection of nonnegative test rows \(y_l\) with \(C_a(y_l)<1\). Append them with weights \(z_l=0\). Keep their entries fixed and allow their weights to vary subject to \(z_l\ge0\). Vary the original entries, weights and scales as well. This enlarged finite problem still has the given optimizer because the relaxation allows extra rows.

The total mass and \(k\) centered means have independent gradients. Varying one original weight and the \(k\) entries of its positive-mass row already gives rank \(k+1\). To find a direction tangent to those equalities, increase all test weights at unit speed and compensate with those original variables. Then add the scale direction \(\dot a=-M a\). It preserves the equalities, and for large \(M\) makes the derivative of every binding cost strictly negative, since its scale contribution is \(-M C_a(r_i)=-M\). All test costs are slack. This proves the Mangasarian–Fromovitz constraint qualification even when every original cost binds.

Use the maximization Lagrangian with the centered means and total mass subtracted with multipliers \(\beta_j\) and \(\eta\), the original cost excesses subtracted with multipliers \(\mu_i\ge0\), and \(+\sum_l\nu_l z_l\) for \(\nu_l\ge0\). Stationarity in the original weights gives
\[
 G_a(r_i)-\beta\cdot(r_i-\mathbf1)=\eta=V,
\]
where the second equality follows by averaging. Stationarity in \(z_l\) gives the same left side at \(y_l\) equal to \(V-\nu_l\le V\). Put \(\lambda_j=\beta_j/a_j\) and \(m_i=\mu_i/p_i\). Differentiation in the original entries and scales now gives exactly the remaining displayed equations. The test rows contribute nothing to either derivative because their weights and cost multipliers vanish. Multiplying the scale equations by \(a_j\), summing and using complementary slackness gives \(\sum_i\mu_i=V\).

**Compatibility for all rows.** At the fixed optimizer, \(0\le\mu_i\le V\). The entry equations bound every \(\lambda_j\) by using any one original row, since its mass is positive and its entries are fixed and strictly positive. Thus the original contact, stationarity and complementary slackness equations describe a closed subset of a common compact box of \((\lambda,\mu)\), independent of the test set. Each test row adds a closed half-space. The finite-test argument gives the finite intersection property, hence one choice of multipliers works for every strictly feasible row. For any boundary row \(r\), the ratios \((1-\epsilon)r+\epsilon\mathbf1\) have cost at most \(1-\epsilon\) by convexity. Continuity extends support to that row as well. This proves the claim without requiring a predetermined supporting plane to coincide with a KKT multiplier.

Finally, if every column is nonconstant, each has some supported entry in \((0,1)\) by balance. The entry equation there gives \(\lambda_j>0\). Strict increase of \(R(k)\) from \(R(k-1)\) ensures nonconstancy, since a constant column could be removed. Without a slack contact one still has to analyze the support pattern and the constant term in the row contact identities separately.
