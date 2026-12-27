# Finite rigidity from four secant bounds

This companion to [the final contraction in exact-large.tex](../all-d/exact-large.tex)
checks a finite sufficient condition for symmetry in Lean 4.36.0 with
Std. It works over any linearly ordered field. The top theorem is
`Rigidity.rigidity` in [Symmetry.lean](Symmetry.lean).

A list of distinct labels indexes the rows and columns. After relabeling,
each diagonal entry is high and every other entry in row i and column j
is U(λⱼ,mᵢ). Each row has cost one and each column has mean one.
The theorem proves that all scales and row probabilities agree and that the
rows are permutations of one common row (H,u,…,u). With n the field sum of
one per label, the common mass p and scale a satisfy

\[
 np=1,\qquad H+(n-1)u=n,\qquad
 a[\varphi(H)+(n-1)\varphi(u)]=1 .
\]

The proof needs the two separations H > u and φ(H) > φ(u), and the
contact and quantitative assumptions below. It does not derive stationarity,
the single-high pattern, the analytic estimates, the scalar Potts equality
case or the small-capacity limit. The logarithm, low root function and
price corrections enter through their values and identities.

## Contact identities

In [Rigidity.lean](Rigidity.lean), a point records H, λ, m, Z, u, A, T
where Z = log H, u = U(λ,m), A = Λ(λ), T = Θ(m) in the paper. Put
b = 2u/(2+m). The `Contact` hypothesis requires m > 0 and

\[
 2(H-1)-(2+m)Z=\lambda,\qquad
 \lambda-A=H+u-2-m=(m-T)(Z-1+b).
\]

The separate theorem `paired` derives these equations from the two
stationary root equations and the paired P, P′, Q, Q′ identities of
[rigidity.tex](../all-d/rigidity.tex), with positive p, a, m, Q′ and H > u.
In particular `cost_difference` proves
φ(H) − φ(u) = (H − u)(Z − 1 + b) using the formal log values.
With ε = mZ − H + 2, `normal_form` derives

\[
 \lambda=H-2Z-\epsilon,\qquad
 m=2Z-2+\epsilon+u+A,\qquad
 \epsilon=2b-u+T(Z-1+b).
\]

## Explicit bounds and their use

[Secants.lean](Secants.lean) supplies a criterion in terms of seven
constants L, r, M, B, g, d, t. Here d is a rate, B bounds a correction,
and neither denotes the alphabet size or a Potts coefficient.
The box and rate requirements are

\[
 0\le Z\le L,\quad r\le m\le M,\quad 0\le u\le1,\quad |T|\le B,
 \qquad L,B\ge1,\quad g,d,t\ge0,
\]
\[
 4B\le r,\quad 4B\le r^2 d,\quad 64 Ld\le1,
 \quad 8Mg\le1,\quad Bg\le d,\quad Lt\le d.
\]

For each pair put N = |ΔH| + |Δλ| + |Δm|. The four input inequalities are

\[
 |\Delta Z|\le gN,\quad |\Delta u|\le dN,
 \quad |\Delta A|\le dN,\quad |\Delta T|\le tN .
\]

The theorem `correction` bounds |q Δb| by dN whenever |q| ≤ B.
The identity it uses is (2 + m₁)Δb = 2Δu − b₂ Δm.
The theorem `estimates` checks all remaining weighted bounds in
[Contraction.lean](Contraction.lean). There `changes` proves
|Δε| ≤ 6dN and |Δm| ≤ 8dN, and `shrink` proves 16N ≤ 15N.
Hence N = 0. This sum norm is between the paper's maximum norm and
three times that norm. Finally the weighted sums of the one exceptional
entry and the common low entries give the scale and mass conclusions.

To relate the criterion to the written proof, put ℓ = log k.
Take L of order ℓ, r and M of order k/ℓ, and B of order k/ℓ².
The rectangle estimates give g of order 1/k and allow t of order
k^(−δ) ℓ for a fixed δ > 0. Take d = C/ℓ² with C large enough for
Bg ≤ d. The remaining smallness conditions then hold for sufficiently
large k. This asymptotic specialization and the passage from derivatives
to secants are written arguments outside the Lean files. No numerical
alphabet cutoff is established here.

## Replay

Run `./verify.sh` here with the pinned compiler. The local build used

```sh
LEAN_BIN="$PWD/../../../work/dec26-review/lean-scratch/bin/lean" ./verify.sh >build.txt 2>&1
cat build.txt
shasum -a 256 -c SHA256SUMS
```

The script compiles into a fresh temporary directory on one thread.
The [build log](build.txt) reports the compiler version and ten axiom
checks. Each lists only propext, Classical.choice and Quot.sound.
