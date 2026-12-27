# Binary upper moments at fixed prior and the symmetric-channel transition

## Fixed-prior upper moments

[The eight-page supplement](support.pdf) contains the combined proofs. Its [body](support-body.tex) is usable as a standalone section with the packages and theorem environment in [the wrapper](support.tex).

- [Quadrature](quadrature.md) establishes the unique two-output maximizing channel at fixed feasible prior and capacity through order three, including the normalized limit at order one. It gives the one-variable formula for the upper envelope with the prior free and the sharp equal-cost formula for the initial slope.
- [Extension through four](order4.md) proves the same facts up to and including order four. A four-rectangle polynomial certificate is needed only in the open interval between orders three and four.
- [Higher orders](higher.md) proves that at each fixed prior and capacity, the maximizing law is still unique and has at most three points. It gives a two-parameter formula there. For each order above four, some uniform-prior data require three points. Sharpness of three when optimizing over priors is a separate question.

From this directory use Python 3 and pdfLaTeX.

```sh
python3 -B quartic.py
pdflatex -interaction=nonstopmode -halt-on-error support.tex
pdflatex -interaction=nonstopmode -halt-on-error support.tex
```

All 120 rational Bernstein coefficients passed. The second local pdfLaTeX pass completed without warnings. This internal proof has no external or Lean verification. It leaves the global optimizing prior and the evaluation of the slope maximization to separate work.

## Symmetric-channel transitions at fixed capacity

[The 15-page proof](phase.pdf) combines the transition results. The [source](phase.tex) includes the [proof body](phase-body.tex) and cites the companion [moment bounds](../uniform-moments/sharp.tex), [optimizer and slope theorems](../uniform-order/order.tex) and [cubic theorem](../uniform-cubic/cubic.tex). It includes two-parameter asymptotics at zero capacity and a sharp expansion for the large-order transition.

- [Two-output local transition](transition.md) derives the unique increasing analytic critical order from the quadratic coefficient. This part is analytic.
- [Global transitions](global-transition.md) proves a unique continuous global critical order at each capacity. It identifies that order near zero capacity, near the cubic point, and near full capacity. The intervals in these statements are existential. Global monotonicity on the remaining capacity range is open.
- [Quartic sign](quartic-sign.md) proves strict local optimality at every two-output transition with a square-root bifurcation. This step uses directed interval arithmetic.
- [Meeting of the two curves](meeting.md) proves the exact local threshold with any output alphabet. The active obstruction changes at moment order approximately 12.0944213005.

The order variable in these notes is shifted by one, so the moment order is always \(\alpha=1+t\). The replay uses C++17, pkg-config, MPFR, GMP and the neighboring [interval library](../uniform-binary/directed.hpp).

~~~sh
shasum -a 256 -c SHA256SUMS
sh local4.sh
pdflatex -interaction=nonstopmode -halt-on-error phase.tex
pdflatex -interaction=nonstopmode -halt-on-error phase.tex
~~~

The checksum command checks distributed files before any local TeX rebuild changes PDF metadata. The second local pdfLaTeX pass completed without warnings. [Recorded output](local4.log) includes the intersection brackets, 32 Taylor slabs and 4,329 direct boxes. As with the fixed-prior work, these are internal research proofs. No external review or proof-assistant verification is implied.
