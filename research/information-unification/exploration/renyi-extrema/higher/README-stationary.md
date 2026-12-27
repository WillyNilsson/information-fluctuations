# Stationary systems for two and three rare coordinates

`stationary.cpp` isolates all roots of the **specified reduced equations inside the stated boxes**. It proves that exactly one such root exists for each k, and that it is invariant under every simultaneous permutation of the columns and corresponding high rows. The reduction from global optimization to these systems and the initial ranges are separate mathematical obligations. The program does not certify that reduction or any channel limit.

## Reproduction

The program needs C++17, GNU MPFR and GMP. On a Mac with these packages in the Homebrew prefix, run from this directory

```sh
out="$(mktemp -d)"
clang++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off \
  -I/opt/homebrew/opt/mpfr/include -I/opt/homebrew/opt/gmp/include \
  -L/opt/homebrew/opt/mpfr/lib -L/opt/homebrew/opt/gmp/lib \
  stationary.cpp -lmpfr -lgmp -o "$out/stationary"
"$out/stationary"
```

If the dependencies are on the default search paths, omit the `-I` and `-L` lines. Use normal floating-point semantics. The executable is single-threaded, needs no data files and must finish both cases with a zero exit status. The reference build used Apple clang 17.0.0, MPFR 4.2.2 and GMP 6.3.0. A second run with `-O2 -fsanitize=undefined -fno-sanitize-recover=all` gave the same enclosures.

| k | Nodes | Surviving leaves | Low endpoints checked | High endpoints checked | System size |
|---|---:|---:|---:|---:|---:|
| 2 | 757 | 13 | 18,848 | 9,528 | 13 |
| 3 | 14,053 | 84 | 658,950 | 220,190 | 19 |

Endpoint counts in this table cover the search, before interval Newton. Branch counts can depend on floating-point proposals. The following strict rational bounds are checked in `finalChecks`.

| k | H | V |
|---|---|---|
| 2 | (15.7621137436, 15.7621137438) | (0.62816982421, 0.62816982422) |
| 3 | (17.3985672277, 17.3985672278) | (0.91991795664, 0.91991795666) |

## Equations and domain

Let $\phi(r)=r\log r-r+1$ and $h(r)=(r-1)^2-2\phi(r)$. Let $b(\lambda,m)$ be the unique root in $(0,1)$ of

$$2(b-1)-(2+m)\log b-\lambda=0.$$

For $1\le i\le k$, the unknowns are $H_i,a_i,p_i,\lambda_i,m_i,\epsilon_i$ and a single common $V$. Their closed initial ranges are

$$
4\le H_i\le100,\quad 0\le a_i\le1/5,\quad 0\le p_i\le1/4,\quad
1\le\lambda_i\le100,\quad 0\le m_i,\epsilon_i\le100.
$$

Use $V\in[0.62816,0.32283k]$ for $k=2$ and $V\in[0.91991,0.32283k]$ for $k=3$. Put

$$
\begin{aligned}
p_0&=1-\sum_i p_i,\qquad Z_i=\log H_i,\\
L_i&=b(\lambda_i,0),\qquad B_{ij}=b(\lambda_j,m_i)\quad(i\ne j),\\
b_i&=\lambda_i-(1-L_i)^2,\\
E_i&=\sum_{j\ne i}a_j[\lambda_j B_{ij}-(1-L_j)^2-h(B_{ij})],\\
M_i&=p_0 L_i(H_i-L_i-m_i)
+\sum_{j\ne i}p_j B_{ji}(H_i-B_{ji}+m_j-m_i).
\end{aligned}
$$

The residual function $F$ in `equations` consists of the differences of the two sides of the following equations, ordered by row, then the common value equation.

$$
\begin{aligned}
a_i\phi(H_i)+\sum_{j\ne i}a_j\phi(B_{ij})&=1,\\
p_i H_i+p_0 L_i+\sum_{j\ne i}p_j B_{ji}&=1,\\
\lambda_i-H_i+2 Z_i+\epsilon_i&=0,\\
m_i Z_i-H_i+2-\epsilon_i&=0,\\
a_i[H_i\epsilon_i-L_i(2-L_i)]&=E_i,\\
m_i-2 Z_i+1-V+M_i-\epsilon_i&=0,\\
V&=\sum_i a_i b_i.
\end{aligned}
$$

## Directed search

Interval endpoints are finite binary64 numbers. MPFR imports each arithmetic operand exactly. Operations use 53-bit precision with downward or upward rounding, then export with the same direction. Logarithms and reported decimal intervals are also rounded outwards. Comparisons against claimed decimal bounds use directed division of exactly representable integers with rounding against acceptance.

Native exponential, logarithm and square root supply numerical guesses only. For `root`, the residual defining $b$ decreases strictly in $b$ and changes sign from positive to negative. Every proposed lower endpoint must have a nonnegative **lower** residual bound, and every upper endpoint a nonpositive **upper** residual bound. The root decreases in $\lambda$ and increases in $m$, so opposite corners enclose the whole input rectangle. For `invlow`, which inverts $\phi$ on $[1,\infty)$, the test requires the upper cost bound at the proposed lower endpoint to be at most the target and the lower cost bound at the upper endpoint to be at least the target. Failure to verify a proposal aborts the run.

Sort $H_i$ to remove redundant permutations. A step of `Box::step` intersects existing intervals with direct consequences of the equations. The following facts justify the additional contractions.

* $0\le\phi(B_{ij})\le1$ implies $1-\sum_{j\ne i}a_j\le a_i\phi(H_i)\le1$. The left side is at least $3/5$, so the updated scale intervals exclude zero. Both the scale and the high ratio can now be bounded by division and inversion.
* All probabilities are nonnegative, including $p_0\ge1-k/4$, so $p_iH_i\le1$.
* Since $L_j\le B_{ij}\le1$ and $h'$ decreases on $(0,1)$, the function $g(x)=\lambda_j x-(1-L_j)^2-h(x)$ increases on $[L_j,1]$. It runs from zero to $b_j$. Consequently $0\le E_i\le V$ and $0\le H_i\epsilon_i\le1+V/a_i$.
* Eliminating $\epsilon_i$ gives $m_i=(2(H_i-1)-\lambda_i)/Z_i-2$. Putting $T_i=2Z_i-1+V-M_i$ gives $H_i=2+Z_iT_i+(Z_i-1)\epsilon_i$.

No assumption $V=\sum_i p_i m_i$ is used in the search. Only a disjoint intersection eliminates a box. Otherwise the program keeps it as a surviving leaf or splits its widest high-ratio interval at a checked interior point, retaining both closed children. The width and iteration stopping rules only schedule work. A branch limit, singular denominator or failed verification stops the program.

## Existence, uniqueness and symmetry

Enclose all surviving leaves and every permutation of each leaf in one rectangular hull. Pad every coordinate by $2^{-17}$ in both directions. Call this box $X$. Forward differentiation with interval values bounds every Jacobian entry over the entire box. For the implicit low root, the derivative is

$$
db=\frac{d\lambda+\log b\,dm}{2-(2+m)/b}.
$$

The denominator interval is checked to be strictly negative. Interval Gaussian elimination on the resulting matrix box $\mathcal J$ requires every pivot to exclude zero. Consequently **every** real matrix in $\mathcal J$ is invertible. This includes every segment average of the Jacobian on the convex box $X$. Two zeros in $X$ would therefore have zero difference by the integral mean-value formula.

Take the checked center $c\in X$. Interval elimination and back substitution enclose $c-A^{-1}F(c)$ simultaneously for all $A\in\mathcal J$. The first run verifies strict containment of this image inside $X$. In particular the continuous map

$$
x\longmapsto c-A(x)^{-1}F(c),\qquad
A(x)=\int_0^1 DF(c+s(x-c))\,ds
$$

maps $X$ into itself. Brouwer's theorem supplies a fixed point, which is a zero by the same integral formula. The original hull and equations are permutation invariant, so uniqueness forces symmetry. Two further interval steps tighten the enclosure. The final checks put the enclosed root strictly inside the initial numerical ranges. Thus the original search box contains exactly one root.

Finally, `finalChecks` verifies positive low mass, $0<L<B<1$ and strict slack of the all-low row. Its intersections for cost, mean and direct gain are consistency checks only. The exact identities come from $F=0$. In particular the priced contribution of the high coordinate above its low-row value equals $a_i[H_i\epsilon_i-L_i(2-L_i)]$, which cancels the deficit $E_i$ of all the other coordinates. Averaging thus gives the true gain $V$ because the column means are one.

