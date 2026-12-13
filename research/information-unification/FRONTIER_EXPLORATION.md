# The finite-resource fluctuation frontier: exceptional blocks and background reduction

13 December 2026. A bounded follow-up investigation to `MAIN_RESULT.md`.
Research direction: Willy Nilsson. Mathematical development and diagnostics:
ChatGPT. This note preserves the initial variational reductions and numerical exploration; the subsequent dimension reduction is linked below.

The statements in Sections 2–4 below have complete written proofs. The exact
state/block equivalence in Section 2 and zero-background formula in Section 4
now also have complete Lean proofs, detailed in the
[frontier completion note](FRONTIER_FORMAL_COMPLETION.md). The Lieb-concavity
background reduction remains a written proof. The former dimension-two conjecture is now proved
in the subsequent [dimension-two note](FRONTIER_DIMENSION_TWO.md), through
the intermediate [dimension-three reduction](FRONTIER_DIMENSION_THREE.md).
The full chain remains a written proof. Numerical searches are exploratory
checks, not global optimization certificates or evidence of priority.

## 1. The frontier

For finite numbers $B\ge0$, $\Delta>0$, let

$$
 F(B,\Delta)=\sup\left\{
 \frac{V(\rho\Vert\sigma)}{D(\rho\Vert\sigma)}:
 \begin{gathered}
 \rho,\sigma>0,\quad \operatorname{Tr}\rho=\operatorname{Tr}\sigma=1,\\
 D(\rho\Vert\sigma)>0,\quad \operatorname{osc}(\log\rho)\le B,\\
 \operatorname{osc}(\log\rho-\log\sigma)\le\Delta
 \end{gathered}
 \right\}.
$$

The supremum runs over all finite common Hilbert-space dimensions. Every
state is faithful: zero eigenvalues of $\rho$ or $\sigma$ are excluded.
The Hermitian logarithm difference may have zero eigenvalues. We do not
define an optimization at $\Delta=0$, where there is no distinct normalized
pair; the small-contrast limit in the main manuscript is the relevant
boundary statement.

The proved bounds from the main note give

$$
 F(B,\Delta)\le
 \min\left\{\frac{\kappa(\Delta)}{c(B)},\ \kappa(B+\Delta)\right\},
 \quad
 \kappa(t)=\frac{t^2}{t-1+e^{-t}},\quad
 c(B)=\frac{2\tanh(B/2)}B,
$$

with continuous values at zero. The exact finite $(B,\Delta)$ frontier is
not determined here.

## 2. A proved exact reduction to an unnormalized small block

For a faithful normalized state $\omega$ in any finite dimension $d\ge1$
and a nonzero Hermitian matrix $L$, define

$$
 G(\omega,L)=\operatorname{Tr}(\omega L)
      +\operatorname{Tr}e^{\log\omega-L}-1,
 \qquad
 R(\omega,L)=\frac{\operatorname{Tr}(\omega L^2)}{G(\omega,L)}.
$$

Let $L\oplus0$ denote $L$ together with one additional zero eigenvalue.
It is the spectral range including the common bulk, rather than only the
range within the exceptional block, that matters.

**Proposition 1.** Exactly,

$$
 \boxed{
 F(B,\Delta)=
 \sup_{\substack{d\ge1,\ \omega>0,\ \operatorname{Tr}\omega=1\\
      \operatorname{osc}(\log\omega)\le B,\ L=L^*\ne0\\
      \operatorname{osc}(L\oplus0)\le\Delta}}
 R(\omega,L).}
 \tag{F1}
$$

The numerator is an uncentered second moment. The denominator is a trace
exponential remainder. The matrix $e^{\log\omega-L}$ is not required to
have trace one.

### Positivity and the zero case

The denominator is strictly positive for every nonzero $L$. To see this,
put $f(t)=\operatorname{Tr}e^{\log\omega-tL}$. Then
$G=f(1)-f(0)-f'(0)$. The Duhamel formula gives

$$
 f''(t)=\int_0^1
 \operatorname{Tr}\left[e^{sH_t}L e^{(1-s)H_t}L\right]ds>0,
 \quad H_t=\log\omega-tL.
$$

In an eigenbasis of $H_t$, this is a sum of strictly positive weights
times $|L_{ij}|^2$, so strict positivity follows from $L\ne0$.
Taylor's integral remainder proves $G>0$. For $L=0$, both numerator
and denominator vanish; that case is excluded. Its directional limits
are still approached by nonzero admissible $L$.

`FrontierBlocks.lean` now verifies this strict positivity directly for
actual matrices, using the exact Nussbaum–Szkoła spectral remainder.
It also proves the homogeneous unnormalized form, whose denominator
subtracts $\operatorname{Tr}\omega$, its invariance under positive
rescaling, and the normalization of every positive block to trace one.
For an actual block-diagonal pair it proves the logarithm/exponential
identities and selects a normalized nonzero block whose quotient is at
least the full quotient, preserving both resource widths. The subsequent
varying-dimension dilution construction and the exact state/block
variational equality are now formalized in `FrontierDilution`,
`FrontierDilutionLimit`, `FrontierDilutionBoundary` and `FrontierEquivalence`.
The final theorem proves equality of all strict real thresholds over all
finite positive dimensions. It includes actual normalized matrices,
closed resource boundaries and the ordinary centered variance. It does
not assert finite-dimensional attainment. The later restriction to
two-eigenvalue backgrounds still uses the written Lieb-concavity argument.

### Upper comparison

Take any normalized pair in the definition of $F$, and set
$\omega=\rho$, $L=\log\rho-\log\sigma$. Then
$\operatorname{Tr}e^{\log\omega-L}=1$, so $G=D$, and

$$
 R(\rho,L)=\frac{V+D^2}{D}=\frac VD+D\ge\frac VD.
$$

Normalization puts zero between the extreme eigenvalues of $L$: a
strictly positive or strictly negative difference of the logarithms would
contradict monotonicity of the trace exponential and equality of the
traces. Hence $\operatorname{osc}(L\oplus0)=\operatorname{osc}(L)$.
Every normalized pair supplies an admissible block, proving
$F\le\sup R$.

### Matching lower comparison by dilution

Fix an admissible $(\omega,L)$, initially with the strict contrast slack
$\operatorname{osc}(L\oplus0)<\Delta$. Write

$$
 T=\operatorname{Tr}e^{\log\omega-L},\quad
 \mu=\operatorname{Tr}\omega L,\quad
 \nu=\operatorname{Tr}\omega L^2.
$$

For an integer $n\to\infty$, set $w=d/(d+n)$ and form two normalized
states on dimension $d+n$:

$$
 \rho_n=w\omega\ \oplus\ \frac{1-w}{n}I_n,
 \qquad
 \sigma_n=w e^{\log\omega-L}\ \oplus\ \frac{1-wT}{n}I_n.
 \tag{F2}
$$

Both states are faithful for all sufficiently large $n$, since $T$
is finite and $wT<1$ eventually. Their traces are exactly one.
The common-bulk eigenvalue of $\rho_n$ is
$(1-w)/n=w/d$. Since $1/d$ lies between the smallest and largest
eigenvalues of $\omega$,

$$
 \operatorname{osc}(\log\rho_n)=\operatorname{osc}(\log\omega)\le B.
$$

The logarithm difference is

$$
 \log\rho_n-\log\sigma_n=L\oplus\ell_nI_n,
 \qquad
 \ell_n=\log\frac{1-w}{1-wT}.
$$

Here $\ell_n\to0$ and $\ell_n/w\to T-1$. Consequently the contrast
converges to $\operatorname{osc}(L\oplus0)$, so the strict slack ensures
the required contrast bound for sufficiently large $n$. Directly,

$$
 D_n=w\mu+(1-w)\ell_n,
 \quad
 \operatorname{Tr}\rho_n(\log\rho_n-\log\sigma_n)^2
 =w\nu+(1-w)\ell_n^2.
$$

Thus $D_n/w\to\mu+T-1=G>0$, and

$$
 \frac{V_n}{D_n}
 =\frac{w\nu+(1-w)\ell_n^2}{D_n}-D_n
 \longrightarrow\frac\nu G=R(\omega,L).
$$

This proves the lower comparison for strict contrast slack. If the block
is on the boundary, replace $L$ by $\gamma L$, $0<\gamma<1$.
Its contrast including zero is strictly below $\Delta$, and
$R(\omega,\gamma L)\to R(\omega,L)$ as $\gamma\uparrow1$, because
the denominator at $\gamma=1$ is positive. Taking the two limits proves
(F1), without asserting that any finite-dimensional optimizer attains
the supremum.

## 3. A proved reduction of the background spectrum

**Proposition 2.** For every fixed finite dimension $d\ge2$, fixed
$B>0$, and fixed nonzero Hermitian $L$, the supremum of
$R(\omega,L)$ under the background constraint can be restricted to states
with exactly two distinct eigenvalues, whose ratio is exactly $e^B$.
Their multiplicities remain unrestricted. For $B=0$, only the maximally
mixed state is allowed. Dimension one is a separate scalar case.

**Proof.** The relevant eigenvalue polytope is

$$
 \mathcal P_R=\{p_i\ge0:\ \sum_i p_i=1,\ p_i\le Rp_j\text{ for all }i,j\},
 \qquad R=e^B>1.
$$

All its coordinates are bounded away from zero. Its vertices have only
two coordinate values, $a$ and $Ra$, with both values present.
Indeed, if $\max p_i<R\min p_i$, all ratio constraints have slack, so
the point is not a vertex. If equality holds but an intermediate
coordinate is present, the active constraints force the minimum group
to a common value $a$ and the maximum group to $Ra$, leaving $a$
and the intermediate coordinates free subject to only their sum. A
sufficiently small nonzero perturbation preserves the active constraints,
the sum, positivity, and the inactive strict inequalities. Again the
point is not a vertex. If only the two endpoint values are present, the
active constraints and sum uniquely determine the point. This proves
the asserted vertex description.

Diagonalize any admissible $\omega$, and decompose its eigenvalue
vector into a convex combination of those vertices. This writes
$\omega=\sum_j t_j\omega_j$, with all $\omega_j$ in the same
eigenbasis and having the asserted two-level spectra.

For fixed $L$, Lieb's trace concavity theorem says that
$\omega\mapsto\operatorname{Tr}e^{\log\omega-L}$ is concave.
Therefore $G(\omega,L)\ge\sum_jt_jG(\omega_j,L)$, while the
numerator $N(\omega,L)=\operatorname{Tr}\omega L^2$ is linear.
All denominators are strictly positive. If
$K=\max_jR(\omega_j,L)$, then

$$
 N(\omega,L)=\sum_jt_jN(\omega_j,L)
 \le K\sum_jt_jG(\omega_j,L)
 \le K G(\omega,L).
$$

Hence $R(\omega,L)\le K$, proving the restriction. This argument
does not restrict $L$ to two eigenvalues, and does not prove that the
joint algebra generated by $\omega,L$ has only two-dimensional blocks.

The input theorem is Lieb's established result:
E. H. Lieb, *Convex trace functions and the Wigner–Yanase–Dyson conjecture*,
Advances in Mathematics 11 (1973), Theorem 6,
[DOI](https://doi.org/10.1016/0001-8708(73)90011-X).
An explicit proof of precisely the trace-concavity formulation is also in
[Y.-L. Yu, Note on a Concavity Theorem of Lieb](https://cs.uwaterloo.ca/~y328yu/notes/KL.pdf).
The application above is a written derivation; no priority is claimed.

## 4. An exact boundary value

For every $\Delta>0$,

$$
 \boxed{F(0,\Delta)=\kappa(\Delta).}
 \tag{F3}
$$

The upper bound follows from the main theorem with $B=0$. For the
lower bound, take the dimension-one block $\omega=1,L=\Delta$.
Its quotient is exactly $\Delta^2/(\Delta-1+e^{-\Delta})$, so
Proposition 1 gives the result. Equivalently, a uniformly distributed
classical state in increasing dimension can put probability $1/d$ on
one rare likelihood event; the sharp two-point likelihood construction
in the main note supplies the same limit. The final normalized states
are faithful and commuting. The block itself is not a normalized state
pair, which is why the dilution step matters.

More generally, the supremum restricted to commuting pairs equals
$\kappa(\Delta)$ for every allowed $B\ge0$: the classical upper
bound is independent of $B$, and the maximally mixed constructions
are admissible for every such bound.

## 5. Numerical findings

Three reproducible scripts in `exploration/` were used, with deterministic seeds:

- `explore_frontier.py`: differential evolution over normalized qubit
  pairs for 42 resource pairs. Results: `frontier_results.json`.
- `explore_blocks.py`: differential evolution over exceptional qubit
  blocks and their scalar logarithm shifts. Results: `block_results.json`.
- `explore_higher_blocks.py`: 30,000 random blocks in dimensions 3, 4, 6,
  and 8, including two-level and non-two-level spectra, with a numerical
  scalar-shift optimization. Results: `higher_block_results.json`.

Each script requires Python 3, NumPy, and SciPy. They are self-contained,
read no input files, and write JSON to standard output. From the directory
containing the scripts, regenerate the accompanying results with:

```bash
python explore_frontier.py > frontier_results.json
python explore_blocks.py > block_results.json
python explore_higher_blocks.py > higher_block_results.json
```

Absolute script paths also work from another directory; the redirected
result files are then written to the current directory. These searches
take time and are optional exploratory diagnostics, not proof checks.

These are floating-point searches. They do not prove global optimality,
and each finite value should be treated as an approximate lower-bound
witness or search estimate, not a certified supremum.

### Normalized qubit parametrization

Let $b\le B$, $\delta\le\Delta$, $q\in[-1,1]$,
$r=\tanh(b/2)$, and
$c=\sqrt{b^2+\delta^2-2b\delta q}$. A normalized qubit pair then has

$$
 D=\log\frac{\cosh(c/2)}{\cosh(b/2)}+\frac{r\delta q}{2},
 \qquad
 V=\frac{\delta^2}{4}(1-r^2q^2).
$$

Across the tested parameter grid, the search used the full background
and contrast bounds, and usually chose a finite noncommuting angle.
For example, $B=4,\Delta=2$ gave $V/D\approx5.260762$, exceeding
the local coefficient $4\coth2\approx4.149259$. For small background
and large contrast, the qubit optimizer became commuting. Thus the
finite-angle problem cannot be replaced by the local coefficient alone.

### Qubit exceptional-block parametrization

Take $\omega=(I+rZ)/2$ and
$L=kI+\frac\delta2(qZ+\sqrt{1-q^2}X)$. With the same $c$,

$$
 \mu=k+r\delta q/2,\quad
 \nu=k^2+kr\delta q+\delta^2/4,\quad
 T=e^{-k}\frac{\cosh(c/2)}{\cosh(b/2)},\qquad
 R=\frac{\nu}{\mu+T-1}.
 \tag{F4}
$$

The constraint including zero is exactly
$0\le\delta\le\Delta$ and
$|k|+\delta/2\le\Delta$. The optimizer frequently has a nonzero
scalar shift, which cannot occur freely in the normalized pair.

| Background B | Contrast Δ | Normalized qubit estimate | Exceptional-block estimate | Main proved upper bound |
|---:|---:|---:|---:|---:|
| 0.5 | 2 | 2.611921 | 3.549440 | 3.596284 |
| 2 | 2 | 3.435005 | 3.943406 | 4.626071 |
| 4 | 2 | 5.260762 | 5.422978 | 7.196432 |
| 8 | 2 | 9.720558 | 9.741493 | 11.111055 |
| 12 | 2 | 13.939051 | 13.941865 | 15.076922 |

The upper column is the minimum of the two proved bounds, rounded for
orientation to six decimal places; rounding is not directed and these
displayed decimals are not rigorous numerical interval bounds. The JSON
files retain only the numerical search outputs.
All higher-dimensional random searches stayed below the best qubit
block values for the tested resource pairs. Some came within about
$10^{-6}$. This is suggestive but weak evidence: the searches are
finite and have no global certification.

## 6. Subsequent dimension-two closure and contrast saturation

The former conjecture that exceptional blocks of dimensions at most two
suffice now has a complete written proof. The first step reduces arbitrary
dimension to at most three through endpoint stationarity, a shared
polynomial, and an elementary dimension count. The second step considers
the two variable coefficients of a cubic characteristic polynomial. Its
trace-exponential Hessian is related to the information variance of an
exponentially tilted simplex distribution. The established log-concave
varentropy bound gives the required sign. A boundary minimum principle
then replaces every three-dimensional block by one of dimension at most two.

The complete proofs and their dependencies are in
[FRONTIER_DIMENSION_THREE.md](FRONTIER_DIMENSION_THREE.md) and
[FRONTIER_DIMENSION_TWO.md](FRONTIER_DIMENSION_TWO.md). They preserve the
common-background dilution construction: a two-dimensional exceptional
block is not being identified with a normalized pair of qubits attaining
the full frontier.

That step gives an exact three-variable scalar supremum for every positive
finite $(B,\Delta)$. The subsequent
[saturation proof](FRONTIER_SATURATION.md) establishes the numerical
suggestion about full internal contrast. An affine-ratio coordinate moves
the block to a boundary, and a projection BMV measure proves that a
semidefinite boundary block is dominated by a full-width projection.
The result is an attained maximum over two bounded scalar variables.
A closed elementary expression for those maximizing parameters is not
asserted. The numerical searches above remain exploratory records; the
proof does not rely on their outputs.
