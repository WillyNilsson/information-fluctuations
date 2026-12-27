# Signed comparisons and partner interpolation

This folder supplies estimates for a full independent basis with
\(s_0=2-h\), \(0<h\le .75\), and \(s_i=2+x_i>2\) otherwise. Let
\(a\) minimize \(x_i\) on ordinary rows and write \(x=x_a\).

* [The reciprocal-mass lemma](half.md) proves
  \(\sum_{j\ne0,a}p_j/(p_a x_j)>1/2\) for \(x\le1\). Its proof
  when row 0 owns a high is in [the two-contact section](smallprice.md).
* [The comparison near \(x=h\)](windows.md) excludes \(x\le h+.04\)
  for \(3\le d\le424\), at arbitrary positive ordinary owner prices.
  Its corollary excludes selected prices up to \(1/20\) when the strict
  row comparison holds. This uses the coarse scalar estimates,
  secant bounds and counting method of [smallprice.md](smallprice.md).
* [A nonpositive extra column](extra.md) forces \(h>.30\) and a
  sharper upper bound on the exceptional mass in the remaining
  interval \(h+.04<x<1\). This is an input to
  [the nonpositive-column count](../uniform-noowner/nonpositive.md).
* [The interpolation correction](partner.md) records why the
  previous convexity claim fails and how to use the transformed
  coordinate \(Y\) in the two-type comparisons. The corrected
  [separated comparison](../uniform-separate/separate.md) includes
  a check on the monotonicity of the potential at all partner knots.

## Lean coverage

Run `sh lean.sh` here with Lean 4.36.0. The script accepts an
absolute path through `LEAN_BIN`. It looks for a local project
toolchain first if that variable is unset, then for `lean` on
the search path. The seven modules import only Std and local modules.
The [fresh-build transcript](lean.log) contains 104 reports on
dependencies. All computations use one Lean thread.

[Partner.lean](Partner.lean) gives a proof of the repaired partner
interpolation by taking a common affine support of the pressure
at the interior multiplier. The support follows from the value
of one maximizing low and the trial inequality at other multipliers
by `Partner.lowSupport`. The theorem `Partner.Piece.certificate`
takes positive endpoint tests and gives strict positivity at every
interior partner. At fixed first row, price and shift its residual is
\[
  c-gJ(y)+u+vy-(b_0+b_1 Y(y))R+A(b-Y(y)),
\]
where \(v,g\ge0\). Here \(u+vy\) is the potential and
\(b_0+b_1Y(y)\) is the interpolated coefficient on that piece.
The shape requirements are proved for the two choices
\(\psi(y)=c_0+d_0y\) with \(d_0\ge0,\ \psi(l)>0\) on \([l,r]\),
and \(\psi(y)=(y+k)/(y+k+u)\) with \(l+k>0,\ u\ge0,\ k+u\ge h\).
Both use \(l+h\ge0\). These are `affinePiece` and `rationalPiece`.

[PartnerCount.lean](PartnerCount.lean) proves the two averaging steps
and the square comparison for any finite list with nonnegative
normalized masses. [TwoType.lean](TwoType.lean) constructs the common
mixture between two bracketing bounds on the exceptional mass, proves
normalization and the contact and count identities on duplicated rows,
and applies the averaging theorem. The main statement `Partner.twoType`
takes the two bracketing inequalities, the high-contact identities,
the indicated sign conditions and the pointwise strict certificate
on all typed pairs. It concludes the strict bound \(V<2+b\).
The weighted sum denoted by `avg` uses the masses passed to it.
In the original list they sum to \(1-p_0\), while on the doubled
list their sum is one. The term `total xs c` is the sum of one
copy of \(c\) per ordinary row. It corresponds to \(b_*=nc\).

[PartnerGrid.lean](PartnerGrid.lean) checks the scalar steps used
to extend the tests between knots. It includes the denominator
correction for a product of chords and its exact rational form,
the shift interpolation at fixed partner knots, the interpolation
of \(A\) in price with extra denominator weights, and the first-row
step using the convexity of \(f^2/D\). Three further lemmas handle
the algebraic inequalities for the two final rays. These are local
lemmas with explicit hypotheses on the endpoint bounds.

[PairCount.lean](PairCount.lean) checks the finite averaging argument
in Section 4 of [the small-price note](smallprice.md), including
normalization of the shifted law, the pressure bound, the row square,
the strict pair test with a signed product correction and the final
contradiction. The main theorem `Partner.Law.retained` takes the
normalized law, count and sign assumptions, upper offsets, the
post-removal secant bound (10) under \(v\ge B\), and the pointwise
comparison with any majorant of the signed bracket. It gives \(v<B\).
In particular the bracket may be replaced by its positive part.

[Compression.lean](Compression.lean) adds the two-row removal and
shift payment that precede that count. The theorem
`Partner.compressed` proves \(V<2+B-R\) from the original contact
identities in secant form, order and sign conditions, the scalar
pressure allowances and the pointwise pair comparisons. It includes
the case of a clipped shift in [the repeated-owner proof](../uniform-noowner/anchor.md).
The lemma `Partner.signedAllowance` supplies the scalar step from
(5) of [the offset comparison](windows.md) and
`Partner.clippedAllowance` supplies its counterpart from (8) of the
repeated-owner proof. The two specializations are as follows.

* In the offset comparison take \(D=0,\ \Omega_i=0\),
  \(s_i=J_2+R d_*+e_i^*\) and \(U_j=1-B/X^+(y_j)\).
* In the repeated-owner comparison use
  \(D=(p_a+p_0)[r_a-R]_+\), \(s_i=J_2+R d_*\), the stated
  \(\Omega_i\) and \(U_j=[1-B/X^+(y_j)]_+\).
  The lemma `Partner.clippedPayment` verifies the payment identity.

In both cases the variables `d` and `W` in the Lean theorem denote
the pressure denominator and the upper shifted offset \(X^+\).
The symbol `D` there denotes the surplus in the payment identity.

[Reciprocal.lean](Reciprocal.lean) treats the case of two positive
contacts in the first section of [the small-price note](smallprice.md).
`Partner.GapShape.reciprocal` proves \(2L>1\) from the nonnegative
second variation, the two balance and contact identities and the
three scalar shape inequalities for \(G(t)=g(1+t)\). It includes
the Hessian test, the weighted Cauchy bound, the square completion
and both cases of the cubic comparison. `Partner.entropicShape`
reduces the scalar hypotheses to the two entropy inequalities and
their strict alternative, a lower bound at a low, and the decreasing
cubic quotient shown by the integral representation in the note.

The analytic root bounds, joint tangent inequality for the high
denominator, numerical tests on the mesh, and verification that a
maximizing basis satisfies the input hypotheses remain written or
computer-assisted arguments outside Lean. There is no Lean theorem
linking all cells of a particular run to the count.

## Numerical replay

Run the following commands in this folder with Python 3, C++17,
MPFR, GMP and pkg-config. The reciprocal-mass check also uses
the exact Bernstein code in [uniform-double](../uniform-double).
The two mass estimates use the [matched-parameter](../uniform-input/twolow.md)
and [extra-column](../uniform-double/double.md) results as cited
in their proofs.

~~~sh
sh half.sh
sh domain.sh
sh window.sh
sh windows.sh
sh extra.sh
~~~

For an independent replay with directed MPFR elementary operations,
add `--mpfr` to the last four commands. The first already uses
exact coefficients and full MPFR. The default serial checks use
outward binary64 elementary operations and MPFR for logarithms
and exponentials. The older `sh pairs.sh` check, with its optional
`--mpfr` variant, is needed only for the separate theorem
in [smallprice.md](smallprice.md) with the weaker \(L>2/5\)
hypothesis. The application to a maximizing full basis is covered by
the comparison in [windows.md](windows.md) without that extra run.
