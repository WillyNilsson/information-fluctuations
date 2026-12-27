# Capacity moments · research update

Willy Nilsson directed the research. ChatGPT and Codex contributed mathematical development, computations, drafting and AI review. This public working record extends [8024f0e](https://github.com/WillyNilsson/information-fluctuations/commit/8024f0e4caaae5c278ecd3a0d199ccc9a5c388d7). It leaves the certXiv edition unchanged. No independent human review or claim of priority is implied.

## Binary inputs

[Paper PDF](paper6/main.pdf) · [LaTeX](paper6/main.tex) · [Verification log](paper6/verification.log)

At the capacity of a Z-channel with error 1/320, the manuscript gives a final switch between orders 27.30773513924514 and 27.30773513924515. A symmetric channel with independent erasure wins immediately below, both tie at the switch and only the Z-channel wins above, up to the equivalences in the paper. Arbitrary finite output alphabets are allowed. The paper does not classify the full lower-order region.

The argument combines written analysis and decimal interval arithmetic. The [additional Lean module](lean7/README.md) connects endpoint and interior estimates to strict loss for nearby unequal priors. The four modules audit 17 distinct declarations with standard Lean axioms. The analytic hypotheses, interval computations and end-to-end conclusion remain outside Lean.

## Square alphabets

**The unrestricted full-curve cutoff at 425 remains open.** See the [earlier overview](README.md) for the different small-capacity result.

- [Coexistence argument](square-stability/all.md) with a finite calculation for dimensions 3 through 1024 and an analytic continuation. This concerns existence of a tie, not uniqueness of a switch.
- [Proposed sufficiently-large-dimension classification](square4/theorem.md), conditional on the component arguments linked there. It gives no explicit starting dimension.
- [All-capacity comparison from 425](square6/README.md) for one distinguished output and nearly equal remaining masses. The [relative version](square7/relative.md) lets the distinguished probability approach one while keeping a fixed tolerance on the conditional distribution of the others.
- [Several unequal heavy outputs](square7/agent.md) with an explicit range for their total weight. At 425 this excludes examples with two, three or four such outputs. Neither neighborhood radius is quantified.

The last two extensions in square7 are working mathematical arguments. The preceding square6 result and binary draft have separate internal AI reviews. The square proofs rely on earlier written results and do not have formal verification.

## Replay from this directory

Use Python 3 with assertions enabled and Lean 4.36.0 with Std. The Lean scripts accept an absolute LEAN_BIN override. The verification log includes command labels.

```sh
shasum -a 256 -c UPDATE-SHA256SUMS
sh paper6/replay.sh
sh lean6/verify.sh
sh lean7/verify.sh
python3 -B square6/check.py
python3 -B square-stability/certificate.py
python3 -B square-stability/all.py
(cd paper6 && pdflatex -no-shell-escape -halt-on-error main.tex && pdflatex -no-shell-escape -halt-on-error main.tex)
```

The square6 script is a diagnostic for constants and identities. The square-stability scripts certify specific witnesses. The earlier SHA256SUMS covers the previous archive.
