# Exact optimum near full Shannon capacity

Fix \(d\ge3\). Take a finite channel at a capacity-achieving input law
\(p\), with at most \(d\) inputs and any finite output alphabet.
As in [the unrestricted-alphabet note](../uniform/unrestricted.tex), let
\(M=1+\chi^2(P_{XY}\Vert p\otimes q)\), where \(q\) is the output law.
All logarithms are natural. Unused rows and columns are omitted.

**Theorem.** Put
\[
  0<l<1/d,\qquad v=1-(d-1)l,\qquad \eta=1-v,\qquad L=\log(1/l),
\]
\[
  \delta=-v\log v-(d-1)l\log l,\qquad C=\log d-\delta,\qquad
  \lambda=\frac{2(v-l)}{\log(v/l)}.
\]
Assume
\[
                   L\ge8,\qquad d^2 lL\le\frac1{16}.                 \tag{1}
\]
At capacity \(C\) the sharp bound is
\[
                    M\le d\{v^2+(d-1)l^2\}.                       \tag{2}
\]
Equality requires the uniform prior and the symmetric channel with
diagonal \(v\) and off-diagonal \(l\), up to permutations and splitting
each output into outputs of identical posterior. In fact if
\(a_i=dp_i-1\), then
\[
   d\{v^2+(d-1)l^2\}-M\ \ge\ \frac\lambda5\sum_i a_i^2.            \tag{3}
\]
The same sharp upper bound (2) holds if only the output alphabet is
bounded by \(d\), by the fixed-output-law reduction below. The prior
bound (3) is for the input restriction.

In particular the formula holds throughout
\[
                \log d-\frac1{64d}\ \le C\le\log d .              \tag{4}
\]
To see this, condition (1) gives a nonempty interval ending at \(\log d\) for each \(d\).
Indeed \(lL\) is increasing in \(l\) for \(L>1\), and
\(\delta'(l)=(d-1)\log(v/l)>0\). At the largest permitted \(l\), either \(L=8\) and
\(\delta\ge8(d-1)e^{-8}\ge 1/(64d)\), or \(d^2lL=1/16\)
and \(\delta\ge(d-1)/(16d^2)>1/(64d)\).
At the endpoint \(C=\log d\),
put \(l=0\) in (2). The bound then follows from perfect recovery
and uniformity. This proof is analytic and uses no interval checks.

## 1. Posteriors and the row constraints

Write \(u_i=P(X=i\mid Y)\), so the random posterior \(u\) has mean
\(p\). Use \(h(t)=-t\log t\) and \(b(t)=t(1-t)\), with \(h(0)=0\).
Each active row has divergence \(C\) from \(q\). Indeed the identity
\[
 I(r,W)=\sum_i r_i D(W_{i\cdot}\Vert q)-D(rW\Vert q)
\]
holds for any prior \(r\) on the active rows. The last term has
zero derivative at \(p\) on every mass transfer, so optimality
equalizes the row divergences to their mean \(C\). Conversely equal
divergences suffice by the same identity. For the posterior this gives
\[
       \mathbb E h(u_i)=p_i(\log(1/p_i)-C).
\]
To see this, write \(u_i=p_i W_{iY}/q_Y\) in the expectation. In
particular \(p_i\le e^\delta/d\) and
\[
     \frac{d-M}{d}=\mathbb E\sum_i\frac{b(u_i)}{1+a_i}.            \tag{5}
\]
The last formula uses that there are \(d\) active rows, which we now
verify. From (1),
\[
 dl\le\frac{1}{16dL},\qquad
 \delta\le\eta(L+1)\le\frac9{128d}.
\]
Thus \(\delta<1/d\le\log(d/(d-1))\), so fewer than \(d\) rows could
not attain \(C\). In particular \(\sum_i a_i=0\).

Write \(P=e^\delta-1\). Each \(a_i\) is at most \(P\), at least
\(-(d-1)P\), and the sum of all its negative parts is at most \(dP\).
The following estimates hold.
\[
 \frac{1.9}{L}\le\lambda\le\frac2L,\qquad
 \eta\le dl\le\frac{\lambda^2}{32}\le\frac{\lambda}{128},
 \qquad dP\le\frac1{12},\quad P\le\frac{\lambda}{12}.             \tag{6}
\]
The lower bound on \(\lambda\) uses \(v-l=1-dl\) and the upper bound
uses \(-\log v\le\eta/v\le dl L\). To see the bound on \(dl\), use
\[
             dlL^2\le L^{3/2}e^{-L/2}/4<1/9.
\]
Indeed the right hand function decreases for \(L\ge8\). Finally
\(P\le\delta/(1-\delta)\le1.05\delta\le1.2 dlL\), giving
both estimates on \(P\).

## 2. A supporting function

Define
\[
 \theta=dl+\lambda\log v,\qquad
 g(t)=b(t)-\lambda h(t)-\theta t,\qquad
 m=-vl,\qquad \beta_i=1-a_i.
\]
Here \(0\le\theta\le dl\) by (6) and \(-\log v\le\eta/v\).
The choice of \(\lambda,\theta\) gives two simultaneous identities
\[
            g(v)=g(l)=m,\qquad g'(v)=g'(l)=\lambda-v-l.            \tag{7}
\]
In particular the common derivative has absolute value at most one.
We show that every posterior law of mean \(p\) satisfies
\[
 \mathbb E\sum_i\beta_i g(u_i)\ \ge
 dm-\frac{21}{10}\frac{l e^{L/11}}{\lambda}\sum_i a_i^2.         \tag{8}
\]
For \(a_i=0\) throughout, equality in (8) requires each active
posterior to be a permutation of \((v,l,\ldots,l)\).

Choose an index \(k\) of a largest coordinate of \(u\), breaking ties
by the least index, and write \(\epsilon=1-u_k\), \(\epsilon_0=\lambda/12\).

### Away from a vertex

Suppose \(\epsilon\ge \epsilon_0\). Compare to the point mass at \(k\). The
collision deficit satisfies
\[
 \sum_i b(u_i)\ge \epsilon\max\{1,2(1-\epsilon)\},
\]
using \(\sum_i u_i^2\le u_k\) and
\(\sum_{i\ne k}u_i^2\le \epsilon^2\), respectively.
The entropy is at most \(\epsilon(1+\log((d-1)/\epsilon))\), by concavity on the
other \(d-1\) entries and \(h(1-\epsilon)\le \epsilon\). Also
\(h(u_i)\le \epsilon(1+\log(1/\epsilon))\) for every \(i\), since
\(t(1-\log t)\) increases through 1.
The extra entropy with weights \(\beta_i\) is at most \(1/12\)
times this last bound, by (6) and the bound on the negative parts.
Finally \(|\beta_i-\beta_k|\le dP\le1/12\). Thus
\[
 \sum_i\beta_i g(u_i)-\beta_k g(1)\ \ge\ \epsilon F(\epsilon),
\]
\[
 F(\epsilon)= (1-P)\max\{1,2(1-\epsilon)\}-
 \lambda\left[1+\log((d-1)/\epsilon)+\frac{1+\log(1/\epsilon)}{12}\right]
 -\theta/12 .
\]
We have \(F(\epsilon)>\lambda/8\). Indeed
\(\log d\le L/2-\frac12\log(16 L)\) by (1). For \(\epsilon\ge1/2\)
the bracket is at most \(L/2-1/2\), since
\((13/12)(1+\log 2)-(\log128)/2<-1/2\). Use
\(\lambda L\le2,\ P\le\lambda/12,\ \theta\le\lambda/128\).
On \(\epsilon_0\le \epsilon\le1/2\) the function \(F\) is concave, so it remains
to test \(\epsilon_0\). There \(1/\epsilon_0\le7L\) and the bracket is at most
\[
 \frac{13}{12}+\frac L2-\frac12\log(16L)+\frac{13}{12}\log(7L)
 \ \le\ L-\frac12.
\]
The last comparison holds at \(L=8\) and the derivative of the left
side is less than one. Hence
\[
 F(\epsilon_0)\ge 2-\lambda/3-\lambda(L-1/2)-\theta/12>\lambda/8 .
\]
The point mass satisfies
\[
 \beta_k g(1)-dm
   =-\lambda\log v-dl\eta+\theta a_k
   \ge\eta(\lambda-dl)-\theta/12\ge-\lambda^2/384.
\]
Since \(\epsilon F(\epsilon)>\lambda^2/96\), the left side in (8) before
expectation is strictly greater than \(dm\) in this case.

### Near a vertex

Suppose \(\epsilon\le \epsilon_0\). Put \(w_k=v,\ w_i=l\) for \(i\ne k\),
\(\Delta_i=u_i-w_i\) and
\(D_i=u_i\log(u_i/w_i)-u_i+w_i\), continuous at \(u_i=0\).
Taylor's exact remainder for \(g\) is
\[
 g(u_i)-g(w_i)=g'(w_i)\Delta_i+\lambda D_i-\Delta_i^2 .
\]
Write \(D_*=\sum_{i\ne k}D_i\).
The bound \(\Delta_i^2\le2\max(u_i,w_i)D_i\) follows by integrating
the lower bound on the second derivative of \(t\log t\) between
the two endpoints. Consequently
\[
 \sum_{i\ne k}\Delta_i^2\le2\epsilon_0 D_*,
 \qquad
 \Delta_k^2\le 2\sum_{i\ne k}\max(u_i,w_i)\,D_*
                 \le2(\epsilon_0+\eta)D_* .
\]
The second inequality uses Cauchy and \(\sum_i\Delta_i=0\).
By (6),
\(\lambda(1-P)-(13/12)(4\epsilon_0+2\eta)\ge\lambda/2\). Thus (7) gives
\[
 \sum_i\beta_i g(u_i)-dm
       \ge\sum_{i\ne k}\left(\frac{\lambda}{2} D_i+c_i\Delta_i\right),
 \qquad c_i=(\lambda-v-l)(a_k-a_i).
\]
For \(t\ge0\), \(s\in\mathbb R\), minimization at \(t=l e^{-s}\) gives
\[
 t\log(t/l)-t+l+s(t-l)\ge-l(e^{-s}-1+s)\ge-\tfrac12 l s^2 e^{|s|}.
\]
Apply this with \(s=2c_i/\lambda\), whose absolute value is at most
\(2dP/\lambda\le L/11\). Therefore
\[
 \sum_i\beta_i g(u_i)-dm
    \ge -\frac{l e^{L/11}}{\lambda}
            \left(\sum_i a_i^2+d a_k^2\right),
\]
using \(\sum_i(a_i-a_k)^2=\sum_i a_i^2+d a_k^2\).

Crucially, the high index \(k\) cannot be chosen freely for every
output. The joint probability of the near-vertex event and a specified
high index \(k\) is at most
\(p_k/(1-\epsilon_0)\le 11/(10d)\), by the posterior mean constraint and (6).
Averaging and using the strict estimate away from the vertices now
gives (8). When \(p\) is uniform all \(c_i\) vanish, so equality
forces \(D_*=0\), hence \(u=w\).

## 3. Averaging the support

Use \(1/(1+a_i)\ge1-a_i=\beta_i\) in (5), then (8) and the row
constraints. Write \(\overline{z}=d^{-1}\sum_i z_i\). It follows that
\[
 \frac{d-M}{d}
 \ge dm-\frac{21}{10}\frac{dl e^{L/11}}{\lambda}\overline{a^2}
   +\lambda\overline{(1-a^2)(\delta-\log(1+a))}
   +\theta(1-\overline{a^2}).
\]
At the symmetric posterior,
\(dm+\lambda\delta+\theta=1-v^2-(d-1)l^2\) by (7).
Subtracting this from the right hand side and using \(\bar a=0\)
gives
\[
 \lambda\overline{a-(1-a^2)\log(1+a)}
  -\left(\frac{21}{10}\frac{dl e^{L/11}}{\lambda}+\lambda\delta+\theta\right)
     \overline{a^2}.
\]
For \(|a|\le1/12\), integration of \(a/(1+a)\) gives
\(a-\log(1+a)\ge(6/13)a^2\), and
\(\log(1+a)\ge-1/11\). Thus the averaged integrand is at least
\((6/13-1/11)a^2\) before averaging. Also
\[
 \lambda\delta+\theta=dl+2\eta(v-l)\le3dl\le3\lambda/128,
\]
\[
 \frac{dl e^{L/11}}{\lambda^2}
 \le\frac{L^{3/2}e^{-9L/22}}{4(1.9)^2}<\frac1{16}.
\]
The last function decreases from \(L=8\), where it is below .060.
The difference \(6/13-1/11-3/128-21/160\) exceeds \(1/5\).
This gives (3) and hence (2).

Equality in (2) forces uniformity by (3). Equality in (8) then
forces every active posterior to have the symmetric form. The mean of the posterior requires total mass \(1/d\)
at each permutation indexed by its high position. This is precisely
the claimed channel up to output splitting. Conversely the uniform
prior on that symmetric channel has uniform output, all row divergences
equal \(C\), and gives equality by substitution.

## Output budget and scope

With at most \(d\) outputs and arbitrary finite input count, keep the
output law fixed and vary the prior on the original active rows.
Each feasible prior still attains capacity because the row divergences
are unchanged. The objective \(M\) is linear over this polytope, and
its vertices use at most \(d\) positive rows. This proves (2) there
as well. At equality all such vertices in a decomposition of the prior
must give the symmetric channel and uniform output. Consequently every
original active input row is one of its rows, with equal total mass
on each of the \(d\) groups. This also covers both budgets together.

## Shape near the endpoint

The capacity curve on this interval has a horizontal tangent at
the noiseless endpoint. More precisely write \(M_d(C)\) for the
right hand side of (2). In the interior, differentiation gives
\[
 M_d'(C)=d\lambda,\qquad
 \frac{d\lambda}{dl}
  = \frac{2}{\log^2(v/l)}
       \left(\frac{v-l}{v l}-d\log(v/l)\right)>0 .
\]
The sign follows from \(d lL\le1/(16d)\) and \(v-l=1-dl\).
Thus the optimum increases strictly and is strictly concave.
For fixed \(d\), as \(\delta\) decreases to zero,
\[
   d-M_d(\log d-\delta)
      \sim\frac{2d\delta}{\log(1/\delta)}.
\]
Indeed \(\delta=\eta(L+1)+O(\eta^2)\),
\(\log(1/\delta)\sim L\) and \(d-M_d(C)=d\eta(2-dl)\).

No assertion about the intermediate-capacity range follows solely
from (1). The argument uses capacity achievement in an essential way.
Unconstrained priors at a fixed mutual information need not obey the
row identities.

## Optional arithmetic replay

The elementary constant comparisons can also be checked using
`python3 constants.py` from this directory. The script uses rational
Taylor bounds and no external packages. It checks inequalities in
the proof and does not evaluate arbitrary channels.

