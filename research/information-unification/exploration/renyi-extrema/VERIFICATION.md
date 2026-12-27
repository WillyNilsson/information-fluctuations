# Verification record

**27 December 2026 · Research supplement.** All four offline suites completed with exit status 0. The suite logs record 33 successful groups. These checks cover named mathematical subclaims, interval calculations and regression tests. Acceptance of the theorems also depends on the written reductions and correct implementation of the arithmetic.

## Reproduce from this directory

The recorded machine used macOS on Apple silicon, Apple Clang 17, Python 3.13.5, GMP 6.3.0, MPFR 4.2.2 and Lean 4.36.0. Use a C++17 compiler, POSIX sh, Python 3, pkg-config with MPFR and GMP, and the specified Lean release. Keep the directory structure. Do not enable fast math, floating-point contraction or Python optimization. Use an absolute Lean executable path if a toolchain manager might pick up a different toolchain after changing directories.

```sh
shasum -a 256 -c SHA256SUMS
export LEAN_BIN="$(command -v lean)"
"$LEAN_BIN" --version
python3 --version
c++ --version
pkg-config --modversion gmp mpfr
sh replay-all.sh
```

The version line should say Lean 4.36.0. Set LEAN_BIN directly to the absolute path of that release if needed. The wrapper runs the four commands below in sequence. These were run individually for the recorded verification. To preserve the shipped logs, redirect new output outside this tree.

| Command | Passed | Main coverage | Recorded output |
|---|---:|---|---|
| `sh replay-uniform.sh` | 12/12 | Earlier proofs, finite algebra, dimension classification, small positive capacity, binary comparisons | [replay.log](uniform-checks/replay.log) |
| `sh replay-cone.sh` | 9/9 | Linear bound under either alphabet constraint, exceptional cases and formal lemmas | [cone.log](uniform-checks/cone.log) |
| `sh replay-frontiers.sh` | 8/8 | Local support, upper arc, stability constants, lower moments, cardinality, orders three and four, local transitions | [frontiers.log](uniform-checks/frontiers.log) |
| `sh replay-continuum.sh` | 4/4 | Zero-entry boundary, small chart, tail and finite interior charts | [continuum.log](uniform-checks/continuum.log) |

The first suite regenerates and compares the 423 integer slope enclosures used downstream. Checks include 423 independently certified five-variable witnesses and 422 curvature, imbalance and block comparisons. Finite comparisons by themselves cannot extend to infinitely many dimensions. That step uses the analytic bounds in the [dimension paper](uniform/classification.tex).

## Trust and review boundaries

* **Lean.** The first two logs contain 488 and 104 axiom reports, with 515 distinct declaration names after repetitions are removed. Only the standard axioms propext, Classical.choice and Quot.sound occur. Some declarations use fewer or no axioms. The files formalize individual algebraic implications and reductions. No Lean theorem combines all the hypotheses and all numerical bounds into the main classification results.
* **Arithmetic.** Some verifiers use exact integers or rationals. Some combine native floating-point enclosures with MPFR. The final interior run uses FULL_MPFR. No claim is made that every older calculation was repeated entirely in MPFR. Review the compiler flags, standard arithmetic assumptions, exclusions at singular boundaries, analytic tail bounds and coverage of the domains as part of any independent replication.
* **Continuum.** The last suite checks the exact multiset of 81 separated and nine centered starting tiles. It visits 4,056 and 585 cells respectively. The sign and determinant tests exclude incorrectly oriented stationary points. They do not prove a global determinant sign away from zeros. The origin, remote region and endpoints have separate arguments. The [code review](uniform-continuum/code-review.md) includes independent coefficient checks, omitted-tail tests and three rerun tiles. See also the [formula review](uniform-continuum/formula-review.md).
* **Corrections during review.** An interpolation shortcut in an exceptional case was replaced by a running maximum. An older convexity claim needed a change of coordinate. The corrected implementations and [signed comparison review](uniform-check-lean/signed-review.md) are included. The [upper-arc scalar review](uniform-transition/scalar-audit.md), [partner review](uniform-transition/partner-audit.md) and [order-slope review](uniform-order/slope-review.md) describe their individual scope. These are independent AI checks within the same research effort.
* **Checksums.** SHA256SUMS in this directory covers all other distributed files. Historical review notes refer to the files at the time of those reviews. The current manifest governs this snapshot. Earlier logs include intermediate ranges that the later arguments extend. Diagnostic examples, decimal approximations and numerical plots are not substitutes for enclosures.

### Additional checks

The following selective reruns or independent diagnostics were also checked. They complement the default suites.

```sh
sh uniform-binary/replay.sh --mpfr
sh uniform-owner/replay.sh --mpfr 104 104
sh uniform-conditional/replay.sh --mpfr 72 72
python3 -B uniform-order/taylor_audit.py
```

The two indexed results are in [owner-mpfr.log](uniform-checks/owner-mpfr.log) and [conditional-mpfr.log](uniform-checks/conditional-mpfr.log). The optional illustrative script `uniform-finite/channel.py` needs mpmath. It is separate from the proof checks.

## Documents

The main manuscripts were typeset with Tectonic. Run TeX inside the manuscript's own directory, keeping the sibling directories for shared inputs. For example, with the TeX resources available locally, use

```sh
(cd uniform && tectonic --only-cached classification.tex)
(cd uniform && tectonic --only-cached unrestricted.tex)
(cd uniform-transition && tectonic --only-cached full.tex)
(cd uniform-moments && tectonic --only-cached sharp.tex)
(cd uniform-order && tectonic --only-cached order.tex)
(cd uniform-continuum && tectonic --only-cached continuum.tex)
```

Regenerating PDFs may change file hashes because of the typesetter, fonts or timestamps. Check the original manifest first.
