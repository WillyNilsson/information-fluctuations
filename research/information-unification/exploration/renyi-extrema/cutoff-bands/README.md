# Excluding saturated profiles for six, seven and eight symbols

Let $d=k+2$, $n=k+1$, and use the order-two limiting profile model in
`../higher/higher.tex`. Write $\phi(r)=r\log r-r+1$ and
$h(r)=(r-1)^2-2\phi(r)$, with $\phi(0)=1$. Let $R(k)$ maximize
$\mathbb E\sum_{j=1}^k s_j h(r_j)$ over positive scales and finite laws
with each ratio nonnegative and of mean one, and cost $\sum_j s_j\phi(r_j)\le1$
on every row. The gain is measured above two.

For $k=4,5,6$ every finite profile with $n$ rare coordinates and cost one
on each row has gain **strictly below** $R(k)$. This excludes an attained
optimum with that shape. The estimate has no uniform gap as the scales vary.
Together with the companion support reduction and slack splitting, it gives
$K_1(k+2)=2+R(k)$. Determining the optimizer of $R(k)$ is separate.

| k | d | H | B | Direct threshold $T_k$ | Transfer cap $U_k$ | Certified witness gain at least |
|---|---|---|---|---|---|---|
| 4 | 6 | 19 | .16 | 1.20069 | .235 | 1.200697184 |
| 5 | 7 | 21 | .14 | 1.47268 | .220 | 1.472689307 |
| 6 | 8 | 22 | .13 | 1.73724 | .200 | 1.737246223 |

## Explicit lower witnesses

Put $P=H+(k-1)B$, $Z=H\log H+(k-1)B\log B$ and $s=1/(Z-P+k)$.
Use equal scales $s$. Give each of the $k$ permutations of
$(H,B,\ldots,B)$ mass $1/P$ and the zero row mass $1-k/P$.
The program `transfer.py` checks $P>k$ and $Z>P$. All means are one.
The high rows have cost one and the zero row has cost $ks<1$.
The gain is

$$
\frac{k[H^2+(k-1)B^2-2Z-P]}{P(Z-P+k)} > T_k .
$$

The zero row splits into two equally weighted copies at quadratic values
$\pm\sqrt{1-ks}$ in the exact profile model. The program uses exact
fractions and the same 16-term logarithm enclosure as `../higher/transfer.py`,
with the reciprocal identity for $B<1$.

## Extension of the transfer estimate

Write $S$ for the removed scale, $s_i$ for the $k$ retained scales and
$u=\sum_i s_i\le U_k$. Take $S\ge1-u$. For the fixed-scale optimum $R_s$
on the retained coordinates, the argument in `../higher/transfer.tex`
gives the following bound on the full saturated gain after the changes
proved below.

$$
\mathbb E\left[\sum_i s_i h(r_i) + S h(1+y)\right]
\le R_s-\frac{3}{16000S}< R(k).
$$

**Slack at fixed scales.** Let $H_i>1$ solve $s_i\phi(H_i)=1$.
Every ratio satisfies $r_i\le H_i\le8+1/s_i$, since $\log 8>2$ and
$\phi(H_i)>H_i$ for $H_i\ge8$. Balance and the tangent to $\log$ at 40
give

$$
\mathbb E\sum_i s_i\phi(r_i)
\le \sum_i s_i\log H_i
< \sum_i s_i(3+H_i/40)
\le 3.2u+k/40 <1 .
$$

Hence some supported row of every feasible law has slack.
This replaces the small-dimensional simplex estimate in the transfer
proof. The supporting plane argument then gives positive prices and the
unique low contact $L$ as there. The low cube is feasible since $u<1$.
The ratio-gap, remainder, high-chord and mixed-term estimates of that
proof apply unchanged since $U_k\le1/4$. The prices added there remain
$\beta_i=.15s_i+.00425$.

**All retained ratios low.** In the notation of the transfer proof put
$v=1-c\ge1-U_k$. The new residual lower bound is

$$
\gamma v^2-KG U_k v/9-.15U_k-.00425k.
$$

Here $(\gamma,K,G)=(1/6,.66,3.15)$ or $(2/9,1,2)$ according to the
sign of $y$. The derivative is positive on the range in use and the
lower endpoint passes $3/16000$ for all six tests.

**One high retained ratio.** Use the transfer proof's notation for
the remaining budget $d_0=1-c_o$, full high ratio $H$, high cost fraction
$z$, and chord coefficient $B_0$. Then $d_0\ge1-U_k+s_i$ and
$s_i(\phi(H)-1)\ge1-U_k$. In particular $\phi(H)\ge1/U_k\ge4$.
Its residual bound is

$$
\left(\beta_i(H-1)-\frac2{9B_0}\right)z
+\frac29 d_0(d_0-u_o/.6)(1-z)^2-\beta_o.
$$

On a closed interval $[a,b]$ of the original 403-interval decomposition
put $s_0=(1-U_k)/(b(\log^+b-1))$, using zero on the last ray, and
$B_*=(a-3)/\log^+a+2/(a-1)$. As in that proof $s_i\ge s_0$ and $B_0\ge B_*$.
With $D_0=1-U_k+s_0$, the residual is at least $Nz+W(1-z)^2-O$ where

$$
\begin{aligned}
N&=(.15s_0+.00425)(a-1)-2/(9 B_*),\\
W&=\tfrac29 D_0\left(D_0-(U_k-s_0)/.6\right),\\
O&=.15(U_k-s_0)+.00425(k-1).
\end{aligned}
$$

The checker verifies $N,W>0$ and minimizes exactly on $[0,1]$.
The smallest lower bounds exceed .000850, .000925 and .002412
respectively. Both branches therefore suffice.

## Exhaustive direct tests

Sort the $n$ parameters $v_i=1/\sqrt{s_i}$ in nondecreasing order,
writing $s_1=S$ here. The simplex argument in `../higher/higher.tex`,
Section 4, gives $v_1^2\le n\log n<16$. We cover $0<v_1<4$ and all
larger subsequent parameters. Put $D=10^7$ for the integer grid unit.

The scalar MPFR enclosures, the price levels, costs, tilted low-coordinate
bounds and the high and all-low tests in `bands.cpp` follow that section.
The program additionally checks the final directed inequalities at both
high-root bounds. For each low subinterval the tangent at its midpoint
gives an affine lower bound on cost, and the stored floor at a shared
endpoint is the smaller of the two lower bounds. The endpoint quadratic
test is therefore valid for both adjacent intervals. The last band
$v\ge50$ uses the whole analytic ray. Its right endpoint marker `INF`
is for indexing and split scheduling only.

For clarity, let $G_j(c)$ denote the priced high gain and let $B$ be the
sum of the low priced gains on any row. If $U$ is the sum of its high
costs, a passed grid test gives $G_j(U)+B\le T_k$ for every high
coordinate $j$. For this test set the other high coordinates to zero
cost and zero gain, covered by the nonnegative low tilt allowances.
Convexity and $G_j(0)=0$ now give
$U G_j(c_j)\le c_j G_j(U)\le c_j(T_k-B)$. Sum and divide by $U$ when
positive. If $U=0$ the all-low test suffices. Prices are fixed by the
actual column subintervals across the entire law, so averaging cancels
them. The finite algebra of this implication is also documented in
`../saturation-lean`. Instantiation of its numerical hypotheses is external
to Lean.

**Coverage of sorted tuples.** The initial binary tree groups consecutive
bands with the original cut points. Each internal table takes componentwise
maxima of its child tables at each price level. A successful test for the
parent therefore works for every parameter in its union. At a finite leaf
requiring more resolution, the program splits the interval and computes
new tables on both closed children. Each finite table covers ten subintervals
with shared integer endpoints, including the full outer endpoints.

A node of the search stores one interval for each sorted coordinate.
Repeated copies of a selected interval form a contiguous block. Every
sorted assignment to that block lies in a left-child prefix and a
right-child suffix. All prefix lengths from zero through the full block
length are visited. The invariant of equal or ordered disjoint interiors
is checked at every call. The recursion starts with all coordinates in
the entire domain. A bound on depth, number of nodes or memory use can
only cause failure. Floating-point scores choose a split and never accept
a box. A direct test accepts only after a full pass with fixed levels,
including the all-low test. No monotonicity of the search heuristics is
required.

The transfer branch is used only when $v_1\le1$ throughout its interval
and the other scales total at most $U_k$. For an integer lower endpoint
$l>D$ of another band, the upward bound in units $1/D$ is
$\lceil D\lceil D^2/l\rceil/l\rceil$. For $l\le D$ a sentinel larger
than the entire allowed sum rejects transfer. The inequalities imply
$S\ge1$ throughout every accepted transfer case.

| d | Direct leaves | Transfer leaves | Search visits | Cumulative band tables |
|---|---:|---:|---:|---:|
| 6 | 1,536 | 206 | 3,065 | 69 |
| 7 | 10,618 | 1,862 | 22,045 | 91 |
| 8 | 115,498 | 17,366 | 238,048 | 123 |

## Replay and scope

Run `./replay.sh` in this directory with Python 3, a C++17 compiler and
MPFR/GMP installed. The program is single threaded. The original run used
MPFR 4.2.2 and GMP 6.3.0. The optional undefined-behavior sanitizer build
uses `SANITIZE=1 ./replay.sh`. The signed integer ranges are unchanged in
the scalar operations from the earlier proof. In particular the finite
products before division are bounded by $2.5\cdot10^{17}$, while sums
of up to seven low envelopes fit easily in signed 64 bits. The largest
new geometric index marker is $1000D$, used only in comparisons, splitting
priorities or storage.

These computations assume the analytic lemmas identified above. They
exclude saturated maximizers in the three stated dimensions. They do
not independently establish the channel limit or the stationary analysis
of $R(k)$.

