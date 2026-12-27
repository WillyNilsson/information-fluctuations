# Square channel bounds from dimension 425

Working research directed by Willy Nilsson, mathematical development, checks and writing by Codex. The unrestricted cutoff is open. No priority claim or independent human review.

- [Uniform outputs and unique crossing](uniform.md) proves that the two proposed values cross exactly once at positive capacity for each dimension from 425 onward. It excludes other winners near the uniform output distribution, with an unspecified radius.
- [Explicit prior comparison](prior.md) gives a quantitative penalty for unequal input weights on a specified interval beyond the earlier symmetric join. It assumes a square budget and input weights close to uniform.
- [Several heavy outputs](heavy.md) doubles the total weight allowed in the previous comparison. The counterexample in the same file rules out extending that stronger statement to unrestricted total weight. It leaves the global conjecture intact.
- [Transition window](window.md) combines the preceding results with the earlier theorems. Both candidates are feasible where their values cross. A third channel could still do better. At dimension 425 the actual last transition lies between approximately 5.899712 and 6.021264 nats, with the upper endpoint excluded. See the exact inequalities in the note.

The first three arguments received a separate AI review conditional on the cited results. The transition window is a subsequent deduction. These are written arguments without Lean verification. From the parent directory run `python3 -B square8/check.py` for floating-point diagnostics, including the 425 counterexample. The script does not prove the mathematical claims.
