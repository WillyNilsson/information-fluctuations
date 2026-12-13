# Publication and reproducibility review

13 December 2026. Internal review by ChatGPT research agents, with root
integration. This is not external peer review.

This is the historical review of the completion release published at
`4cb0616db9d500020841ab89451e22ef26654725`. The subsequent channel,
cost-mean, quantum-embedding and dilution formalizations are reviewed in
`CERTXIV_EXTENSION_REVIEW.md`; the written-only descriptions below record
the boundary at the earlier release.

## Mathematical scope

Separate agents checked the physical and capacity PDFs against the actual
formal statements. The review retained the distinction between formal
alphabet envelopes and the written Jensen refinement, between classical
supercritical constructions and their written diagonal quantum embedding,
and between the formal frontier interfaces and the full written frontier.
The final registry statement review is recorded separately in
`FORMAL_SCOPE_REVIEW.md`.

## Equation-preservation correction

The initial appendix renumbering replaced every parenthesized numeral.
This corrupted `f(1)` and the fifth derivative `f^(5)` in two appendices.
The converter now works on Pandoc's parsed nodes: it renumbers equation
tags inside mathematical expressions and prose equation references outside
them, preserving mathematical arguments and code. Corrected formulas were
visually checked in the PDF.

A separate round-trip check compared mathematical nodes parsed from the
source Markdown with those parsed from the generated LaTeX. All expressions
matched, apart from the intended equation-tag prefixes:

| Source appendix | Mathematical expressions preserved |
|---|---:|
| Dimension-two reduction | 220 |
| Contrast saturation | 102 |
| Direct local canonical bound | 77 |
| Zero-background endpoint | 30 |

The physical and capacity PDFs were inspected for clipping, missing signs,
overlap and scope consistency. The final typesetting logs contain no
missing-glyph, overfull-box or undefined-reference errors. The obsolete
description of the boundary proof was replaced with the quadratic-
perturbation argument, and the unnecessary frontmatter page break was removed.

## Numerical comparison

The hosted diagnostic job for source commit
`e5900af18b338b9b95fa8eee762286a640919f43` passed. Its three JSON outputs
match the tracked outputs under the existing comparison policy. Nine
floating values differ, with maximum absolute difference
`8.881784197001252e-16`; all other typed JSON values agree exactly.
The hosted receipt records every differing field and preserves the
original downloaded archive. No tolerance was changed for this release.

Floating-point diagnostics remain separate from mathematical proof.
