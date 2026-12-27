# Fixed-prior curvature, a local change at 11, and stability on the whole line

This is a written proof. Its local part uses only finite-dimensional
calculus. The final global stability conclusion assumes the optimal
basis classification from the [input-budget theorem](../uniform/unrestricted.tex).

## Result

Let \(p\) have full support on \(d\ge3\) inputs and write \(K(p)\)
for the supremum of \((M-1)/C\) over all finite channels of positive
capacity for which **this same** prior achieves Shannon capacity.
Set
\[
 n=d-1,\quad c=1+1/n,\quad L=\log n,\quad A=n-1/n,\quad
 B=A/L,\quad T=(n-1)L,\quad k=Bn-2,\quad
 J=\frac{B^2/n-c^2}{c(B-2)}.
\]
Write \(\pi\) for the uniform law and
\(a_i=dp_i-1,\ S=\sum a_i^2,\ V=S/d\).

**Theorem.** In a neighborhood of \(\pi\), \(K(p)\) is analytic.
It is also the small-capacity limit of the optimal ratio with the
prior held fixed and at most \(d+1\) outputs. Its expansion is
\[
 K(p)=B-\kappa_d V+O_d(V^{3/2}),\qquad
 \kappa_d=\frac{A^2}{2T}\left[J-\frac A k\right].                 \tag{1}
\]
The uniform law is a strict local minimum for \(3\le d\le10\)
and a strict local maximum from **11** onward. Between 11 and 73
this local maximum is not global, by the separate proof that the
input-budget coefficient exceeds \(B\) there. At \(d=74\) one has
\(1.15634<\kappa_{74}<1.15635\).

This is a local statement about the best ratio at a prescribed
optimal prior. It does not assert attainment at fixed positive capacity,
or a new breakpoint for the globally optimal value.

## The contacts for uniform prior

Use \(\phi(t)=t\log t-t+1\). For any balanced column
\(r\ge0,\ \sum_i p_i r_i=1\) consider the dual expression
\[
 F(a,b,r)=\sum_i[(1+a_i)(r_i-1)^2-(B+b_i)\phi(r_i)].             \tag{2}
\]
At \(a=b=0\) it is nonpositive. Its only zeros are \(\mathbf1\)
and the \(d\) vectors \(R^j\) with entry \(n\) at \(j\) and \(1/n\)
elsewhere.

Here is a self-contained verification. Put \(u_i=r_i/d\),
\(\lambda=B/d\). Maximizing (2) is equivalent to minimizing
\(\sum [u_i(1-u_i)+\lambda u_i\log u_i]\) on the probability
simplex. A zero coordinate is ruled out by the negative infinite
right derivative. A stationary point has at most two distinct
entries since the scalar second derivative is \(\lambda/u-2\).
In a nonuniform minimum the larger entry is unique, as two
coordinates in the strictly concave region would allow a negative
second variation. Write its ratio to the other entries as \(q>1\).
Along this family the derivative in \(q\) has the sign of
\[
 \lambda-\Lambda(q),\qquad \Lambda(q)=\frac{2(q-1)}{(q+n)\log q}.
\]
The sign of \(\Lambda'\) is the sign of
\(D(q)=d q\log q-(q-1)(q+n)\). Since \(D(1)=D'(1)=0\) and
\(D''(q)=d/q-2\), the function \(D\) is initially positive and
changes sign just once to negative. At \(q=n^2\) it is negative
by \(2\log n<n-1/n\), and \(\Lambda(n^2)=\lambda\).
Thus the only possible nonuniform minimum has \(q=n^2\). Its value
ties the uniform one by direct substitution. This proves the assertion.

## Analytic continuation and the exact fixed-prior value

At \(R^j\) the Hessian of (2) in \(r\) is diagonal with entry
\(h=2-B/n\) at \(j\) and \(-k\) elsewhere. It is negative definite
on \(\sum_i u_i=0\) since
\(k/n-h=c(B-2)>0\). Here and below \(B>2\) follows from
\(2\log n<n-1/n\). Thus the constrained local maximum near each
\(R^j\) continues uniquely and analytically for small \(a,b\)
with \(\sum a_i=0\), by the implicit function theorem. Denote its
value by \(F_j(a,b)\). At the origin the price derivative matrix
is \(-\phi(R_i^j)\). It is invertible: the row sum is
\(\phi(n)+n\phi(1/n)=T\), and
\(\phi(n)>\phi(1/n)\) since integrating \(\log t\) from \(1/n\)
to \(n\) gives \((n+1/n)\log n-(n-1/n)>0\).
The last inequality is \(L>\tanh L\).
Solve all \(F_j=0\) for analytic \(b=b(a)\) near the origin.

For these prices (2) is nonpositive on the entire feasible set.
Indeed each continued contact has uniformly negative constrained
Hessian locally. In a neighborhood of the constant column the Hessian
is negative definite even without the constraint and the constant
column is stationary with value zero. Away from these neighborhoods
compactness gives a strict negative margin by the uniform case,
since nearby balanced columns satisfy \(0\le r_i\le2d\).

For every true channel with optimal prior \(p\),
\(\mathbb E\phi(r_i)=C\) and \(\mathbb E\sum p_i(r_i-1)^2=M-1\).
Thus \(K(p)\le B+\sum b_i/d\). To see sharpness, let \(r^j\)
be the continued contacts and put \(\Phi_{ij}=\phi(r_i^j)\).
The vector \(\Phi^{-1}\mathbf1\) has positive entries, by continuity
from the constant vector \(1/T\). For small \(C>0\) assign the
\(d\) columns probabilities \(Cw_j\) and add a column of probability
\(q_0=1-C\sum_jw_j\) and ratios
\[
 r_i^0=\frac{1-C\sum_j w_j r_i^j}{q_0}.
\]
All columns are balanced and the row means are one. Solve
\[
       \Phi w+q_0\phi(r^0)/C=\mathbf1
\]
for \(w\) near \(\Phi^{-1}\mathbf1\). Here \(\phi\) acts componentwise.
The last term extends analytically with value zero at \(C=0\),
as \(r^0=\mathbf1+O(C)\). The derivative in \(w\) at zero is
\(\Phi\), so the solution exists with positive probabilities and
ratios. Each divergence equals \(C\), verifying optimality of the
unchanged prior. The added column has \(F=O(C^2)\), whereas all
others have \(F=0\). Consequently the ratio tends to
\(B+\sum b_i/d\), as claimed.

## Computing the Hessian

Subtract \(\Lambda_0\sum_i(1+a_i)(r_i-1)\) from (2), where
\(\Lambda_0=(n-1)^2/n\). This quantity vanishes on the balanced
set. The scalar function \(P(t)=(t-1)^2-\Lambda_0(t-1)\) has
\(P(n)=P(1/n)=\Lambda_0\) and
\(P'(n)=-P'(1/n)=A\). At the contact, \(P'=B\phi'\).
Thus all first derivatives of \(F_j\) in \(a\) vanish on
\(\sum a_i=0\), and \(b=O_d(\|a\|^2)\).

For a displacement \(u\) of the \(j\)-th contact, put \(z=a_j\).
The first-order balance condition is \(\sum_i u_i=-Az\).
Apart from \(-\sum_i\phi(R_i^j)b_i\), the quadratic term in the
contact value is the maximum of
\[
       A z u_j-A\sum_{i\ne j}a_i u_i+
           \tfrac12 h u_j^2-\tfrac12 k\sum_{i\ne j}u_i^2         \tag{3}
\]
under this condition. Indeed the continued optimum is stationary
and the quadratic form on the tangent space is negative definite.
Equivalently, eliminate one low coordinate from the exact linear
balance equation before Taylor expansion. Terms of order two in
the eliminated displacement do not enter (3) since the modified
objective has zero \(r\) gradient at the base point.

Put \(t_i=a_i+z/n\), \(v_i=u_i+(Az+u_j)/n\) for \(i\ne j\).
Both have zero sum. The terms involving \(v\) give the maximum
\[
       \frac{A^2}{2k}\sum_{i\ne j} t_i^2
       =\frac{A^2}{2k}(S-cz^2).
\]
The remaining terms are
\[
 -\tfrac12 c(B-2)u_j^2+A(c-B)zu_j-\tfrac12 BA^2 z^2 .
\]
Their maximum is \(-A^2Jz^2/2\), since
\(J=B-(B-c)^2/[c(B-2)]\). Therefore
\[
   \sum_i\phi(R_i^j)b_i=
       \frac{A^2}{2}\left[\frac S k-\left(J+\frac c k\right)a_j^2\right]
              +O_d(\|a\|^3).
\]
Summing in \(j\) and using \(d-c=A\) and the matrix row sum \(T\)
gives (1).

For \(n\ge21\), \(B^2/(nc^2)=(n-1)^2/(n\log^2 n)>2\).
The ratio is increasing since \(\log n>2\), and the inequality
at 21 follows from \(\log21<3.05\). Hence
\(J>c/(B-2)>A/k\). The adjacent exact-arithmetic script
prior_slope.py checks the remaining \(2\le n\le20\) by rational
logarithm enclosures and verifies the quoted \(d=74\) example.

## Gap-only stability throughout the straight branch

For fixed \(d\ge74\) there exists a number \(c_d>0\) such that at
**every** positive capacity with input budget \(d\),
\[
             B-\frac{M-1}{C}\ \ge\ c_d V .                      \tag{4}
\]
Near \(\pi\) use (1) with \(c_d=\kappa_d/2\). Outside that
neighborhood the left side is bounded away from zero. Indeed,
if a sequence approached zero, reduce its balanced columns to an
independent system without decreasing return, keeping the prior
unchanged. The compactification in the basis lemma of
[the input-budget proof](../uniform/unrestricted.tex) produces a
maximizing limiting system at the limiting positive masses, possibly
with quadratic columns. Fewer than \(d\) surviving masses or fewer
than \(d\) independent columns are excluded by strict increase and
\(K_1(d)<B\). The maximizing basis classification in that proof
forces the uniform permutation system, including the uniform prior.
This contradicts exclusion of its neighborhood. Since \(V\le d-1\),
a smaller \(c_d>0\) works globally. This last compactness step gives
no numerical value for \(c_d\).

For \(0<C\le C_*\) define the relative loss
\(e=1-(M-1)/(BC)\). From (4), \(V\le Be/c_d\), and the
normalized loss in [the posterior stability note](posterior.md)
is \(Ce\). Thus its equation (3) gives
\[
 W_1(\mathcal L(u),\nu_C)
       \le K_d\sqrt e
\]
with a finite constant depending only on \(d\), uniformly as \(C\)
decreases toward zero. For example one can take
\[
 K_d=7.1\sqrt{32C_*+
      [32(1.18+\log d)+4096(\log d)^2(3d+1)]B/c_d}
                   +1.5\sqrt{B/c_d}.
\]
This completes the prior reduction for the entire positive straight
branch. The exponent is sharp at each fixed \(C\) by the erasure
example of the posterior note. The capacity normalization matters
near zero, and this result gives no dimension-independent constant
for the whole line.
