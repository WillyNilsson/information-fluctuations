# Independent review of the small-capacity support theorem

Reviewed 27 December 2026 against [local.tex](local.tex) with SHA-256
`dcfd7e25b6e8b9601e767a837ade416dd319a474f226d5ff28effdd8c9671568`.
Line references below are to that version.

## Finding

I found no counterexample or fatal gap in the new local argument.
The assertion for \(3\le d\le73\) follows **conditional on the
companion cone and square results**. I checked the use of those results,
the compactness, duality and analytic arguments, and the additional
sign checks. This was an independent mathematical audit, without
rerunning the full global numerical exclusion of other limiting
profiles. The capacity interval remains existential.

The strongest point of the proof is the use of symmetry to exclude
unseen remote contacts before applying the local fourth derivative
argument. The derivative test in isolation could only limit contact
counts near the constant column.

Two qualifications matter when communicating the result.

* Lines 580–589 give an upper bound and equality classification on
  any measurable output space. Attainment of the **unrestricted**
  optimum on a prescribed output space requires that the space admit
  \(d\) disjoint nonempty measurable events. For example, with only
  two possible observations and \(d=3\), the slope is at most
  \(U(2)=2<E_1\). This does not affect the result with freely chosen
  outputs. A space admitting those \(d\) events can realize the
  optimizer by choosing a point in each and using the corresponding
  Dirac measures. Having \(d\) different posterior values is only
  necessary for equality. The values and their probabilities must
  be those of the optimizer.
* The analytic extension at zero is for \(V\) and for the chart
  variables. Individual labeled common likelihood ratios generally
  have a square-root term in \(C\), even on the global maximizing
  branch. The common output probabilities are equal **after**
  grouping identical posteriors. Arbitrary splitting changes raw
  atom counts and the largest individual masses. The sharp prior
  exponent in lines 552–577 is a statement about approaching the
  optimum. At the exact optimum the prior distance vanishes.

## Adversarial checks on each transition

1. **Cone input and compactness, lines 103–193.** The strict
   exclusion of full \(d\)-column maximizing bases is a separate
   input from [unrestricted.tex](../uniform/unrestricted.tex).
   The formula for the optimal coefficient alone would not give
   this exclusion. A smaller independent basis fits the
   [dimension profile](../uniform/classification.tex) by absorbing
   quadratic scales into the directions and padding with zero
   coordinates. Equality uses all \(d\) inputs and the specified
   \(k+1\) columns. For the finite-law reduction the total rank is
   at most \(1+(d-1)+d=2d\) including normalization. One may use
   \(\sum q_jr_{ij}=1\) as row equations, whose \(p\)-average is
   normalization. For a disappearing column of scale \(a\to0\)
   and height \(H\), its return vanishes even if \(H\to\infty\)
   since \(a(H-1)\le(H-1)/\varphi(H)\) in that case. Its cost
   vanishes on each row of nonvanishing mass. For a scale tending
   to infinity the bound on \(a\varphi(r_i)\) controls every
   displacement, including on rows whose masses disappear. These
   facts rule out a lost return at a zero-mass row. A limiting
   one-row system cannot have unit cost. The strict lower-dimensional
   gap rules out every other loss of rows.

2. **Existence of a bounded dual, lines 195–245.** The proposed
   off-diagonal cost is \(\gamma_i<1\). With
   \(D=\operatorname{diag}(1-\gamma_i)\),
   \(B^{-1}\mathbf1=D^{-1}\mathbf1/(1+\gamma^TD^{-1}\mathbf1)>0\).
   The residual column has strictly positive coordinates and is
   balanced when \(m\) is centered. Its cost divided by \(C\) is
   \(O(C)\), analytically removable at zero. Thus both signs of a
   fixed rescaled perturbation are available uniformly in \(p\).
   For the centered coordinates one can take
   \(m=e_i-(p_i/p_d)e_d\) times a small constant, which bounds
   \(p_i(t_i-t_d)\). The gauge then bounds all \(t_i\). A vertical
   supporting plane alone would have been insufficient. The
   relative interior argument supplies a genuine supergradient.

3. **Dual limit, lines 246–261.** Evaluation at the unit column
   gives \(L\ge0\), hence \(E_p s\le V\). The limiting dual has
   \(t=0\) by stationarity on the centered hyperplane. Its Hessian
   test has the exact factor two in the quadratic return. Applying
   both tests with the original positive witness scales gives
   \(E_k\le E_\pi s_{\rm lim}\), forcing equality at each column.
   Polarization on the centered subspace forces the two low
   multipliers to equal 2. At every rare contact the common price
   is then determined by the low entry \(\ell\), and stationarity
   at \(H>1\) determines the high multiplier uniquely. No assumption
   of dual uniqueness at positive \(C\) is needed.

4. **Additional contact attack, lines 265–298.** A potential new
   contact with unequal low entries need not have cost in the old
   span. Its sum with the swapped cost always does. The high cost
   matrix is invertible, including when \(k=1\), and the quadratic
   cost adds the equal-low axis. Small signed compensation is possible
   because every old scale is strictly positive. The resulting
   optimum is in a bounded nonnegative polytope, so a coordinate
   positive there is positive at some vertex. Every vertex uses
   independent positive costs. The classified maximizing vertex has
   the same ordinary columns, since its quadratic direction is forced
   onto the last pair. Repeated copies make no difference to this
   projection argument. Boundary contacts with zero entries are also
   covered.

5. **Hessian and elimination, lines 300–334.** For the rare owner let
   \(K=2-s/H\) and \(B=(k-1)u/(s-2u)+\rho\ell/[p_*(2-2\ell)]\).
   Weighted Cauchy gives a loss \(p_* y_j^2/B\) against gain
   \(p_*K y_j^2\). Both \(B,K\) are positive. The sign of
   \(1-BK\) agrees with \(D_2=(1-BK)/K\). At the constant column
   the low cubic is \(\rho m^3/3+\rho m z^2\). Solving the transverse
   gradient gives \(y_i=-z^2/X+O(z^4)\). The transverse quadratic
   costs \(Mz^4/(2X)\), while the mixed cubic recovers \(Mz^4/X\).
   Thus \(f_0^{(4)}(0)=-4(\rho-3M/X)\). Omitting the mixed term
   would give a different test. The next order is even by low
   symmetry. The small value of \(\ell\) at large \(k\) permits
   local neighborhoods but gives no useful quantitative radius.

6. **Counting contacts and loss, lines 336–399.** The transverse
   graph is defined on a full fixed interval by the implicit
   function theorem with the dual parameters treated as parameters.
   Analyticity of the actual dual selector is unnecessary. Three
   contacts yield at least five zeros of the first derivative
   there, impossible by repeated Rolle. All maxima are interior in
   the chosen relative neighborhoods. The strict output bound
   \(U(d-1)<E_k\) forces all \(d\) slots to have positive mass, even
   for a prescribed nearby prior. If two weight vectors existed,
   their difference preserves every affine equality and the return,
   and can be extended until one atom vanishes. For the Hermite
   estimate the coefficient is \(-f^{(4)}(\xi)/24\). The product of
   squared distances bounds the fourth power of the nearest
   distance also when the contacts coalesce. A uniform graph
   Lipschitz bound and the transverse Hessian transfer this inequality
   to the original coordinates.

7. **Globalization and output-only case, lines 403–429.** A strict
   improvement of the supremum along \(C\downarrow0\) would supply
   actual channels beating the square branch. At their own priors
   the best law is already square by the preceding step. This avoids
   any prior assumption of existence of the unrestricted maximum.
   For an output bound the vertices in a fixed-output-law
   decomposition at equality must each attain the bound. The rare
   probabilities \(Ca\) and common probabilities \(Q/2\) cannot be
   interchanged for small \(C\). Permuting the rare positions and
   the two common positions only permutes the allowed row list, so
   the original rows are copies. For the global quadratic improvement
   one can take \(c_d=\min(\Gamma_k/2,\eta_d/\log d)\), where
   \(\eta_d>0\) is the uniform slope gap outside the initial interval
   supplied by the final compactness lemma in the cone argument.

8. **Analytic chart and prior, lines 432–509.** The relevant input
   from [analytic.tex](../uniform-finite/analytic.tex) is strict
   negativity in the full chart, including the odd variables.
   Strict negativity restricted to its three symmetric coordinates
   would not suffice. The high-mass derivative block has eigenvalues
   \(H-u\) and \(H+(k-1)u-k\ell=(1-\ell)/p_*>0\) with the former
   omitted for \(k=1\). The low split derivative in direction
   \(w_1\) is \(-p_*/\sqrt S\ne0\). This proves full prior rank.
   The vanishing gradient makes the Hessian transform by congruence.
   The Schur complement after optimizing the other coordinates
   is strictly negative. To identify this stationary point with
   the fixed-prior optimum it is essential that compactness in
   [curvature.tex](../uniform-finite/curvature.tex) applies to any
   sequence of square laws of slope tending to \(E_k\), including
   ones that are suboptimal at a varying prior. Its Section 2 does
   give this. The sign separation in (1) permits the labels on the
   low rows to be fixed, using the order of the common outputs to
   orient the contrast. The local concavity gives the prior estimate
   in each small orbit neighborhood and compactness gives it outside.

9. **Stability and sharp powers, lines 511–578.** If the total
   loss is \(o(C^2)\), the nearest-contact error has fourth moment
   \(o(C^2)\) and second moment \(o(C)\). Taylor's bound for the
   costs at actual ratio zero is valid because the base ratio is
   in a fixed compact subset of \((0,\infty)\). In particular
   \(\{\varphi(x)-\varphi(y)-\log y\,(x-y)\}/(x-y)^2\) extends
   continuously at the diagonal in this domain. The common-root
   expansion, inversion of the high cost matrix and contrast mean
   then give the claimed grouped masses. Independent erasure of
   the optimizer at \(2C\) really does preserve capacity achievement
   and puts mass \(1/2\) at distance comparable to \(\sqrt C\)
   from the nearest common contact. The loss is \(O(C^2)\), which
   excludes every lower positive power uniformly. For the prior,
   a path of fixed-prior maximizers through a global maximizer at
   fixed positive small capacity gives the opposite bound of order
   \(C\|p-p_C\|^2\).

## Numerical replay

All commands below were run serially from `outputs/dec26-review`.
On the review machine the system C++ compiler used the installed
Command Line Tools.

~~~sh
export DEVELOPER_DIR=/Library/Developer/CommandLineTools
set -e -o pipefail
(cd uniform-local && shasum -c SHA256SUMS)
(cd uniform-local && sh replay.sh | cmp - quartic.log)
(cd uniform-local && python3 -B crosscheck.py)
(cd uniform-finite && sh replay.sh | cmp - curvature.log)
(cd uniform-finite && sh blocks.sh | cmp - blocks.log)
~~~

The seven supplied hashes matched. The directed MPFR run matched the
71-row quartic log byte for byte. The independent integer replay
passed. Both 422-dimension companion checks matched their logs byte
for byte. The enclosing arithmetic in `quartic.cpp` uses the square
witness root enclosures. The independent solver uses five variables
and a certified contraction with fixed-point integer arithmetic.
I additionally checked the rare Hessian through \(1-BK\) and compared
**upper** and lower endpoints across dimensions to exclude a smaller
minimum hidden in rounding.

| Quantity | Minimizing \(d\) | Lower endpoint | Upper endpoint |
| --- | ---: | ---: | ---: |
| \(\rho-3M/X\) | 73 | .271468888917257 | .271468888917258 |
| \(D_2\) | 24 | .501916556346775 | .501916556346776 |
| \(\rho/2-p_*\) | 73 | .168664450730749 | .168664450730750 |
| \(\Gamma_k\) | 73 | .130867140108866 | .130867140108867 |
| Odd penalty \(G_k\) | 73 | .026154378071718 | .026154378071719 |
| Mean determinant | 3 | 1.000687329806196 | 1.000687329806197 |
| Contrast determinant | 12 | .644412612843409 | .644412612843410 |
| \(E_k-B_d\) | 73 | .000719879677730 | .000719879677731 |

Run this additional calculation from `uniform-local`. Each reported
pair is scaled by \(10^{15}\).

~~~sh
python3 -B - <<'PY'
import sys
sys.path.insert(0,"../uniform-check-lean")
from witness import proofbox,decay,coefficients,lower,upper,symmetric
data={}
for k in range(1,72):
    _,R=proofbox(k)
    H,s,price,v,w=R
    X=s-2
    ell,u=decay(w),decay(v)
    p=(1-ell)/(H+(k-1)*u-k*ell)
    M=k*p
    rho=1-M
    E,Gamma,odd,blocks=coefficients(k,R)
    Q=rho-3*M/X
    C=(k-1)*u/(s-2*u)+rho*ell/(p*(2-2*ell))
    K=2-s/H
    if min(C.lo,K.lo,(1-C*K).lo,(E-symmetric(k+2)).lo) <= 0:
        raise ArithmeticError(k)
    data[k+2]={'Q':Q,'rare':(1-C*K)/K,'mass':rho/2-p,
               'gamma':Gamma,'odd':odd,
               'detMean':blocks[2],'detDiff':blocks[3],
               'B gap':E-symmetric(k+2)}
for key in data[3]:
    d=min(data,key=lambda d:data[d][key].lo)
    z=data[d][key]
    if not all(z.hi<data[j][key].lo for j in data if j!=d):
        raise ArithmeticError(key)
    print(key,d,lower(z,15),upper(z,15))
PY
~~~

## Additional consequence for the full posterior law

The existing argument supports the following strengthening. This is
a proposed extension in the review, separate from the checked source.

For the input budget and small \(C>0\), pad unused inputs with zeros.
Let \(Z=P(X=\cdot\mid Y)-p\) be the centered posterior vector, and let
\(Z_C^*,p_C^*\) denote the corresponding quantities for the global
optimizer. Put \(\Delta=A_1(d,C)-\mathcal M\).
Then there is \(c_d>0\) such that, after a common relabeling of the
optimal prior and its posterior coordinates,
\[
 \Delta\ \ge\ c_d\left[
   C\|p-p_C^*\|^2+
   W_2\bigl(\mathcal L(Z),\mathcal L(Z_C^*)\bigr)^4\right].
\]
Here \(W_2^2\) is the infimum of expected squared Euclidean distance
over couplings. This compares the complete laws, including masses,
rather than only the distance to the set of contacts.
The fourth power is sharp. All implicit constants below may depend
on the fixed dimension.

### Fixed-prior coupling

Let \(\nu^*\) be the optimal law of ratio vectors at a nearby prior
and \(\nu\) any feasible law at the same prior and capacity. Write
\[
 b^2=C V(p,C)-(\mathcal M-1),\qquad h_0=C+v^2,
\]
where \(v\) is the scalar skew of the analytic chart for \(\nu^*\).
The two common contacts \(S_1,S_2\) have sizes
\(\|S_j-\mathbf1\|=O(\sqrt{h_0})\). Their separation in the common
contrast \(z=(r_+-r_-)/2\) is
\[
       |z(S_1)-z(S_2)|
        =\tfrac12|w_+-w_-|\sqrt{v^2+4\tau}\asymp\sqrt{h_0}.
\]
This uses \(w_+-w_-\to2\sqrt S>0\) and \(\tau=2C/Q\).
In the Hermite bound the larger distance to the two contact coordinates
is at least half the separation. Thus the product of squared distances
bounds both the fourth power of the nearest distance and a constant
times \(h_0\) times its square. The same transverse estimate and
the uniform estimates on the other neighborhoods prove
\[
 \mathbb E\big[\|r-\hat r\|^4+h_0\|r-\hat r\|^2\big]\lesssim b^2,
\]
where \(\hat r\) is the nearest contact. In particular
\(\mathbb E\|r-\hat r\|^2\lesssim\min(b,b^2/h_0)\).

The error in the mean of the projected law is \(O(b/\sqrt{h_0})\).
The error in each cost is \(O(b)\). Indeed, Taylor expansion at
\(\hat r\), as in lines 533–537, bounds it by a constant times
\[
 \mathbb E\|r-\hat r\|^2+
 \big(\mathbb E\|r-\mathbf1\|^2\big)^{1/2}
 \big(\mathbb E\|r-\hat r\|^2\big)^{1/2}
 \ \lesssim\ b+\sqrt C\,b/\sqrt{h_0}.
\]
Here \(|\log\hat r_i|\lesssim|\hat r_i-1|\) and
\(|\hat r_i-1|\le|r_i-1|+|\hat r_i-r_i|\) justify the use of
the actual law's second moment.

Subtract the weights of \(\nu^*\) from those of the projected law.
Let \(T\) be the sum of absolute differences over the rare contacts
and let \(x\) be the signed difference at \(S_1\). Eliminate the
difference at \(S_2\) by normalization. The contrast mean and
the \(k\) high-row costs give, respectively,
\[
 h_0|x|\lesssim b+\sqrt{h_0}T,\qquad
 T\lesssim b+h_0 |x|.
\]
For the first inequality use the displayed contrast separation.
For the second, the matrix of rare costs on the high rows minus
the corresponding costs at \(S_2\) stays invertible with bounded
inverse. Both common cost vectors are \(O(h_0)\). Shrinking the
joint neighborhood makes the coefficient of \(T\) after substitution
less than \(1/2\), giving \(T+h_0|x|\lesssim b\).

Couple \(r\) to its projection. The projected and optimal laws are on
the same support. Moving mass involving a rare contact costs at most
a constant times \(T\), since the ratio vectors stay bounded. Remaining
mass moved between common contacts costs \(O(h_0(|x|+T))\).
The triangle inequality gives
\[
                         W_2^2(\nu,\nu^*)\lesssim b .
\]
The same bound holds after the map \(r\mapsto p\odot(r-\mathbf1)\),
where \(\odot\) is componentwise multiplication. This map is
1-Lipschitz and yields the centered posterior.

### Allowing the prior to vary

Choose a nearest relabeling of \(p_C^*\) and write
\(u=\|p-p_C^*\|\). The prior estimate gives
\(\sqrt C\,u\lesssim\sqrt\Delta\).
All centered posterior laws in the problem have
\[
 \mathbb E\|Z\|^2
  =\sum_{i:p_i>0} p_i^2\,\mathbb E(r_i-1)^2
  \le \mathcal M-1\le E_k C .
\]
If \(u\ge\sqrt C\), independent coupling already bounds the squared
transport cost by \(O(C)=O(\sqrt\Delta)\). This argument includes
priors with missing or very small masses.

If \(u<\sqrt C\), both priors lie in the same local chart after
relabeling. The fixed-prior estimate above costs \(O(\sqrt\Delta)\)
since \(b^2\le\Delta\). Compare the two optimal laws at the two
priors. Their chart parameters differ by \(O(u)\). Rare weights
differ by \(O(Cu)\) and rare locations by \(O(u)\). The global skew
is zero, so both skew values are \(O(u)\). The variance parameter
\(\tau\) changes by \(O(C^2u)\). From
\(\zeta_{1,2}=(v\pm\sqrt{v^2+4\tau})/2\) the paired common roots
therefore change by \(O(u)\). The positive-root probability
\((1-v/\sqrt{v^2+4\tau})/2\) changes by \(O(u/\sqrt C)\).
Thus common centered locations are \(O(\sqrt C)\) and paired
locations differ by \(O(u)\).

Match the mass at corresponding locations first. The remaining
mass involving rare contacts costs \(O(Cu)\). The unmatched
common mass moved between common contacts costs
\(O(Cu/\sqrt C)\). The matched cost is \(O(u^2)\).
The total is \(O(\sqrt C\,u)\), as \(u<\sqrt C\).
Combining the two couplings and the prior estimate proves the claim.

For sharpness use the independent erasure example of lines 558–564.
The centered posterior law has mass at least \(1/2\) at zero,
whereas all points of the optimal centered law have norm at least
a constant times \(\sqrt C\), uniformly in the permutation. Thus
\(W_2\gtrsim\sqrt C\) against a loss \(O(C^2)\).

