# Counting high rows and reducing the bound to pairs

The main result is `PairwiseCount.from_columns` in [Pair.lean](Pair.lean).
It is a finite algebraic theorem over an ordered field with Lean 4.36.0
and Std. All price and kernel conditions are inputs to the theorem.

## Count

Represent the high rows by concatenating a list of groups, one group per
column. Each list entry is one occurrence in the probability law.
A column may contain several high rows. Give row i positive probability
pᵢ with total mass one, gap Δᵢ > 0, and a value Pᵢ constant in its group.
For each group g the formal assumption `Partition` says

    Pᵢ = ∑_{j in g} pⱼ Δⱼ > 0    for i in g,

with the group sum required to be positive even before choosing i.
Thus empty groups cannot occur. Let k be the sum of one per group.
[Count.lean](Count.lean) proves that each group contributes one to
E(Δᵢ/Pᵢ), so E(Δᵢ/Pᵢ) = k. For b > 0, c = b/k and k > 0, put

    Uᵢ = c Δᵢ/Pᵢ.

This gives E U = b. The direct application assumes the grouped high
rows carry the entire probability law. It does not silently drop any
positive-mass row. The theorem `PairwiseCount.bound` may instead be
used with any finite law for which E U = b has been shown separately.

## Pairwise reduction and equality

Take any array W with Pᵢ = ∑ⱼ pⱼ Wᵢⱼ. Symmetry of W is unnecessary.
For arbitrary s, f, a define

    Cᵢⱼ = 2 fᵢ − sᵢ − [fᵢ²/(c Δᵢ)] Wᵢⱼ − aᵢ(sⱼ − b).

Here Eᵢⱼ means expectation over two independent draws from p, including
the diagonal. `PairwiseCount.identity_squares` proves

    2(1 + E a)(b − E s)
        = Eᵢⱼ(Cᵢⱼ + Cⱼᵢ) + 2 Eᵢ[(Uᵢ − fᵢ)²/Uᵢ].

Consequently if E a > −1 and Cᵢⱼ + Cⱼᵢ ≥ 0 for every pair, then
E s ≤ b. This includes the case E a ≥ 0. Equality holds if and only
if **both** conditions hold on the entire support.

* fᵢ = Uᵢ on every row.
* Cᵢⱼ + Cⱼᵢ = 0 for every pair, including i = j.

The proof derives necessity from strict positivity of the probabilities.
The two conditions are also sufficient. No positivity restriction is
needed on individual fᵢ, aᵢ or Wᵢⱼ.

## Scope and replay

The algebra does not establish that a specific optimizer satisfies the
price and count equations, supply a choice of f or a, or check any
kernel inequality for particular dimensions. Those are separate tasks.

Run `./verify.sh` here with the pinned compiler installed. It builds both
modules in a fresh temporary directory on one thread and checks all 13
axiom reports against `propext`, `Classical.choice` and `Quot.sound`.
The recorded local command was

```sh
LEAN_BIN="$PWD/../../../work/dec26-review/lean-scratch/bin/lean" ./verify.sh >build.txt 2>&1
cat build.txt
```

Check the distributed files with `shasum -a 256 -c SHA256SUMS`.
