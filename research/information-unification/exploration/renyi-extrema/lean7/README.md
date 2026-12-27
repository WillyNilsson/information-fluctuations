# Residual bounds for binary likelihood moments

From the directory containing both lean6 and lean7, run

```sh
sh lean7/verify.sh
```

This uses Lean 4.36.0 with Std. The script compiles the existing lean6/Prior.lean dependency in a temporary directory, then checks the new module. The build log lists six dependency declarations and three new declarations.

* `BinaryPrior.cell` transfers an interior interval test to either orientation of a posterior. It allows interval lower bounds on the chord gap and entropy coefficient and an upper bound on the magnitude of the residual.
* `BinaryPrior.residualBound` proves the two alternatives of the manuscript's chord lemma from those cell enclosures or from the separate endpoint estimates. It combines independent bounds on the two residuals, using the constants 19737 near zero and 607 near one half.
* `BinaryPrior.strictFromRegions` applies this result to a finite posterior law and invokes the prior module to obtain strict loss when the prior is just below one half.

The endpoint curvature and slope estimates after integration are hypotheses. The analytic entropy and normalization bounds are also hypotheses. No transcendental function evaluation, subdivision coverage or Python output is checked by this module. The code checks the implication from supplied bounds to the strict comparison.
