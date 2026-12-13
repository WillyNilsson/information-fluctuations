# A stronger three-dimensional frontier search

13 December 2026. Research direction: Willy Nilsson. Mathematical
development and numerical investigation: ChatGPT.

The two-dimensional exceptional-block conjecture in
[the frontier note](../FRONTIER_EXPLORATION.md) was unresolved when these numerical searches ran. It is now settled by the written [dimension-two proof](../FRONTIER_DIMENSION_TWO.md). This
follow-up provides a stronger numerical test, with no global certificate.

After the written two-level-background reduction, a three-dimensional
background has either a rank-one high-eigenvalue space or a rank-one
low-eigenvalue space. In an eigenbasis of the perturbation, diagonal phase
conjugation makes the rank-one vector entrywise nonnegative. It therefore
has two real angular parameters. Together with the perturbation's spectral
width, middle eigenvalue and scalar shift, these coordinates describe the
complex three-dimensional problem after that reduction.

The script [explore_three_block_global.py](explore_three_block_global.py)
uses differential evolution on these five coordinates. Its search width is
restricted to `[0.001 Delta, Delta]`; it does not search smaller widths or
the zero-width limit. The two angular parameters range over `[0,pi/2]`,
the relative middle eigenvalue over `[-1/2,1/2]`, and the scalar shift
over the full allowed interval at the chosen width. The background width
is the full allowed `B`. The code states the exact seed, population,
iteration budget, tolerance and denominator cutoff.

Twelve runs cover both background multiplicities at the six resource pairs
`(B,Delta)=(0.5,2),(2,2),(4,2),(8,2),(4,8),(8,0.5)`.
The stored [results](three_block_global_results.json) reproduce the
previous best qubit-block values to approximately `1e-10`. Numerically,
the returned blocks approach a qubit block with a spectator on which the
perturbation vanishes. At `(B,Delta)=(4,2)`, one returned perturbation
spectrum is approximately `(-0.1668455,-0.0000020,1.8331545)`, with the
middle direction nearly decoupled. Its quotient is about `5.422978025`.

This suggests a useful formulation of the missing theorem: restrict each
active invariant block to two dimensions while allowing zero-perturbation
spectators. A restriction to exactly two global eigenvalues of the
perturbation at fixed dimension would be a stronger claim. Neither
dimension-reduction statement is proved by this search.

To reproduce, from this directory run:

```sh
python3 explore_three_block_global.py > three_block_global_results.json
```

The numerical requirements are the pinned NumPy and SciPy versions in the
parent package. This is an optional exploratory computation, not a proof or
a publication verification gate.
