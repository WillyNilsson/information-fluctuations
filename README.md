# Information fluctuations under physical and alphabet constraints

[Square channels — proof of the last transition for every budget from 425 onward](research/information-unification/exploration/renyi-extrema/square9/README.md) (research draft with interval checks, middle range still open)

[Square channels — unique candidate crossing, comparison bounds and counterexample](research/information-unification/exploration/renyi-extrema/square8/README.md)

[Research branch update — binary switch manuscript and square-alphabet bounds](research/information-unification/exploration/renyi-extrema/RESULTS.md)

**Research direction: Willy Nilsson. Mathematical development, implementation,
formalization, internal review and writing: ChatGPT.**

This repository contains two manuscripts and their Lean proofs on the relation
between average information, fluctuations, physical spectral resources and
the size of a classical or quantum information system.

Both version1 papers are published on certXiv and earned **TCB-0** through
independent venue replay: [physical resources](https://certxiv.org/abs/certxiv:2612.00085)
and [capacity moments](https://certxiv.org/abs/certxiv:2612.00086). The
[publication record](research/information-unification/CERTXIV_PUBLICATION.md)
links the exact source, edition hashes, verification reports and AI reviews.

## Read the work

- [Physical resources, quantum information fluctuations and distinguishability](research/information-unification/publication/Physical_Information_Resources.pdf)
- [Rényi Moments at Capacity: Verified Finite Envelopes and Classical–Quantum Asymptotics](research/information-unification/publication/Fixed_Capacity_Renyi_Envelopes.pdf)
- [The common information-budget argument](research/information-unification/publication/Information_Budgets.pdf)
- [Plain-language guide](research/information-unification/PLAIN_LANGUAGE.md)
- [Exact formal coverage and verification evidence](research/information-unification/VERIFICATION.md)
- [Claim registry](research/information-unification/claims.json)
- [Full research index](research/information-unification/README.md)

The claim registry distinguishes exact Lean theorems from written arguments.
In particular, a verified ingredient does not formally certify the complete
finite-resource frontier. The manuscripts record the remaining boundary.
Internal AI review and automated checking are distinct from human peer review
and do not establish priority or scientific importance.

## Reproduce the checks

The repository pins Lean 4.33.1 and Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`. Both libraries are default build
targets. To compile, recursively audit the allowed logical axioms, validate
claim links, and replay the proof objects in a fresh kernel, run:

```bash
bash research/information-unification/tools/check-lean.sh
```

`certxiv.json` names the root Lean project and all three numerical checks.
The numerical checks are diagnostics; they do not prove the theorems.
The GitHub workflow independently runs the strict build and fresh replay.

## Source and attribution

The project began in
[OpenAIAnthropicMathExtensions](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/research/information-unification-20261213/research/information-unification).
`UPSTREAM_SNAPSHOT.json` records the exported source tree and exact file hashes.
The retained `Extensions` library supplies the original capacity ingredients.
Adapted QICLean proof patterns and their Apache-2.0 licence are identified in
[the third-party notice](research/information-unification/third_party/NOTICE.md).
Manuscript licences and publication status are recorded in the venue receipts;
preparing a submission manifest alone does not publish an article.
