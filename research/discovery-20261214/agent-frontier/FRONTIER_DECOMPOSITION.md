# An additive fluctuation bound and the low-temperature boundary layer

14 December 2026. Research directed by Willy Nilsson; derivation by ChatGPT.

## Status

This is a research continuation from source snapshot
`82c81a5ae7fff7dee0ab80725f712930a6995d0c`. The statements below are written
mathematical proofs, conditional on the source's complete written reduction
of the all-dimensional frontier to the exceptional two-level block. They
are not additional Lean-verified declarations or claims of established
literature priority. Numerical checks are separate from the proofs.

The previously proved all-degree rank-one/support-two extension is already
in `FRONTIER_DIMENSION_TWO.md`, Section 7; it is not a new finding here.

## 1. The recovered frontier

For faithful normalized states, let

\[
D=\operatorname{Tr}\rho(\log\rho-\log\sigma),\qquad
V=\operatorname{Tr}\rho(\log\rho-\log\sigma-DI)^2.
\]

The source defines \(F(B,\Delta)\) as the supremum of \(V/D\), over all finite
dimensions with \(D>0\),
\(\operatorname{osc}(\log\rho)\le B\), and
\(\operatorname{osc}(\log\rho-\log\sigma)\le\Delta\).
For \(B,\Delta>0\), its dimension reduction and saturation theorem give

\[
F(B,\Delta)=\max_{|t|\le a,\ |c|\le1} R(t,c),\qquad
b=B/2,\quad a=\Delta/2,\quad r=\tanh b,
\]

\[
R(t,c)=\frac{N}{G},\qquad
N=t^2+a^2+2trac,\quad
G=t+rac+e^{-t}\frac{\cosh q}{\cosh b}-1,
\quad q=\sqrt{b^2+a^2-2bac}.
\tag{1}
\]

The denominator is positive throughout this compact rectangle. This is a
maximum of exceptional-block quotients. The source does not identify it
with the maximum over normalized qubit pairs.

## 2. A decomposition with nonnegative weights

Put

\[
\epsilon=e^{-2b},\qquad
h=q-b+ac,\qquad d=t+b-q,\qquad e=t+q-b,
\qquad g(x)=x+e^{-x}-1.
\]

Then \(h\ge0\), because
\(q^2=(b-ac)^2+a^2(1-c^2)\) implies \(q\ge b-ac\).
Also \(d,e\le2a\), using \(|b-a|\le q\le b+a\) and \(t\le a\).

**Exact identities.**

\[
\boxed{(1+\epsilon)G=(1-\epsilon)h+g(d)+\epsilon g(e),}
\tag{2}
\]

\[
\boxed{(1+\epsilon)N
=2[(1+\epsilon)b+(1-\epsilon)t]h+d^2+\epsilon e^2.}
\tag{3}
\]

For (2), write
\(\cosh q/\cosh b=(e^{q-b}+\epsilon e^{b-q})/(1+\epsilon)\).
The first linear part satisfies \(t+ac=d+h\); the second satisfies
\(t-ac=e-h\). Combining the two exponential remainders gives (2).
For (3), direct expansion gives

\[
t^2+a^2+2tac=d^2+2(b+t)h,
\qquad
t^2+a^2-2tac=e^2+2(b-t)h.
\]

Define the continuous scalar function
\(\kappa(x)=x^2/g(x)\), with \(\kappa(0)=2\), and set

\[
H=(1-\epsilon)h,\qquad
K(t)=2b\coth b+2t.
\]

Thus \(R\) is exactly the denominator-weighted average

\[
\boxed{
R=\frac{K(t)H+\kappa(d)g(d)+\epsilon\kappa(e)g(e)}
{H+g(d)+\epsilon g(e)}.
}
\tag{4}
\]

Zero weights are omitted. Equation (4) separates a coefficient coming from
the change in the two-level spectrum from two ordinary scalar exponential
remainder coefficients. All its weights are nonnegative; \(K(t)\) itself
can be negative at some nonmaximizing points with large negative \(t\).
The identity does not identify the ordinary quantum variance with a
canonical/BMV variance.

## 3. A new additive upper bound

**Proposition.** For every \(B,\Delta>0\),

\[
\boxed{F(B,\Delta)<B\coth(B/2)+\Delta.}
\tag{5}
\]

Consequently every admissible normalized pair obeys the stronger quadratic
bound

\[
\boxed{V<[B\coth(B/2)+\Delta]D-D^2.}
\tag{5a}
\]

Indeed, normalized states put zero between the extreme eigenvalues of
\(L=\log\rho-\log\sigma\), so they are themselves admissible exceptional
blocks. Their block quotient is \(N/G=(V+D^2)/D\), and the source's
exceptional-block reduction bounds this by \(F\). The source's other
bounds remain available; one can take their minimum with (5a).

**Proof.** The integral identity

\[
g(x)=x^2\int_0^1(1-s)e^{-sx}\,ds
\]

shows that \(\kappa\) is increasing on the whole real line. For \(x\ge0\),
\(\kappa(x)\le x+2\). Indeed, after multiplication by \(g(x)>0\),
this inequality reduces to
\(x-2+(x+2)e^{-x}\ge0\); its derivative is
\(1-(x+1)e^{-x}\ge0\), and its value at zero is zero.
It is strict for \(x>0\).

Because \(b\coth b>1\),

\[
\kappa(d),\kappa(e)\le\kappa(2a)<2a+2
<2b\coth b+2a=:K_a,
\]

while \(K(t)\le K_a\). Equation (4) gives \(R\le K_a\).
If \(t<a\), all positive terms have coefficient strictly below \(K_a\).
If \(t=a\), at least one of \(d,e\) is nonzero because \(d+e=2a>0\),
and the corresponding scalar weight is positive. Thus \(R<K_a\)
everywhere. Compactness and positivity of the denominator give the strict
maximum inequality (5). \(\square\)

At \(B=0\), the source's exact answer is \(\kappa(\Delta)<\Delta+2\).
The bound therefore has a continuous extension, with
\(B\coth(B/2)\) assigned value 2 at zero.

## 4. A square with no square root

When \(b\ge a\), introduce \(u=q-b\). Then \(-a\le u\le a\), and

\[
ac=\frac{a^2-2bu-u^2}{2b},\qquad
h=\frac{a^2-u^2}{2b},\qquad d=t-u,\qquad e=t+u.
\tag{6}
\]

As \(c\) ranges over \([-1,1]\), \(u\) ranges over \([-a,a]\). At
\(b=a\) the coordinate map remains one-to-one despite a zero derivative
at its endpoint. The exact frontier is consequently the maximum over
\((t,u)\in[-a,a]^2\) of (4), with

\[
H=\frac{1-\epsilon}{2b}(a^2-u^2).
\tag{7}
\]

For \(b<a\) the same formulas hold on
\(u\in[a-2b,a]\); the larger square must not be used in that regime.

The two-variable optimization has not disappeared. It is now a transparent
competition between a nonnegative spectral weight and two scalar remainders.
This form supplies an exact asymptotic solution.

## 5. Exact exponentially small approach to the additive limit

Fix \(a>0\), and send \(b\to\infty\). Write

\[
\eta=e^{-b},\qquad
A=\sqrt{\frac{g(2a)}a}>0,\qquad K_a=2b\coth b+2a.
\]

**Theorem.**

\[
\boxed{
F(B,\Delta)=B+\Delta
-2B\sqrt{\frac{2(\Delta-1+e^{-\Delta})}{\Delta}}
\,e^{-B/2}+o(B e^{-B/2})
}
\tag{8}
\]

as \(B\to\infty\), for each fixed \(\Delta>0\). In particular,

\[
\lim_{B\to\infty}[F(B,\Delta)-B]=\Delta.
\tag{9}
\]

The old source proved only \(F(B,\Delta)/B\to1\). Equation (8) identifies
the additive term and the leading deficit.

### 5.1 Matching witness

Choose

\[
t=u=a-\delta_b,\qquad \delta_b=bA\eta.
\]

For sufficiently large \(b\), this lies inside the parameter square.
Here \(d=0\), \(e=2t\), and

\[
H=\frac{1-\eta^2}{2b}(2a\delta_b-\delta_b^2)
=aA\eta(1+o(1)),\quad
g(e)=g(2a)+o(1).
\]

Equation (4) gives the exact deficit

\[
K_a-R
=\frac{2\delta_b H+\eta^2[K_a-\kappa(e)]g(e)}
{H+\eta^2g(e)}.
\]

Since \(K_a-\kappa(e)=2b+O(1)\), division by \(b\eta\) yields

\[
\frac{K_a-R}{b\eta}
\longrightarrow 2A+\frac{2g(2a)}{aA}=4A.
\tag{10}
\]

This proves the required upper bound on the deficit of the maximum.

### 5.2 Every optimizer enters the same boundary layer

Choose a maximizing pair \((t_b,u_b)\), which exists by compactness, and put

\[
\delta=a-t_b,\quad \zeta=a-u_b,\quad d=t_b-u_b=\zeta-\delta,
\quad e=t_b+u_b,
\]

\[
S=g(d)+\eta^2g(e),\qquad \mathcal D=H+S,
\qquad T_b=K_a-F(B,\Delta).
\]

The exact deficit is

\[
T_b=
\frac{2\delta H+[K_a-\kappa(d)]g(d)
+\eta^2[K_a-\kappa(e)]g(e)}{\mathcal D}.
\tag{11}
\]

All terms are nonnegative. Since \(|d|,|e|\le2a\), both \(\kappa\)
values are uniformly bounded. For large \(b\), their coefficients in
(11) are at least \(b\). By (10), \(T_b=O(b\eta)\), so

\[
S/\mathcal D=O(\eta),\qquad H/\mathcal D=1-O(\eta),
\qquad \delta=O(b\eta).
\tag{12}
\]

In particular \(H>0\) for large \(b\). Since
\(d^2\le\kappa(2a)g(d)\) and
\(H\le a\zeta/b\), (12) gives

\[
d^2=O(\eta\zeta/b)=O(\eta(\delta+|d|)/b).
\]

Using \(\delta=O(b\eta)\) and solving this quadratic bound yields
\(d=O(\eta)\). Hence \(\zeta=O(b\eta)\), both \(t_b,u_b\to a\),
and \(g(e)\to g(2a)>0\).

The last term in (11), together with \(\mathcal D\sim H\le a\zeta/b\),
now implies

\[
T_b\ \ge\ C\frac{b^2\eta^2}{\zeta}
\]

for some constant \(C>0\) and all sufficiently large \(b\). Combining
with \(T_b=O(b\eta)\) gives \(\zeta\ge C' b\eta\). Since
\(d=O(\eta)\), also \(\delta\ge C''b\eta\) for large \(b\).
Therefore

\[
x_b=\frac{\delta}{b\eta}
\]

stays in a fixed compact subinterval of \((0,\infty)\),
\(\zeta/\delta\to1\), and

\[
H=a x_b\eta(1+o(1)),\qquad \mathcal D/H\to1.
\tag{13}
\]

Dropping the nonnegative \(g(d)\) term in (11) and using (13) gives

\[
\frac{T_b}{b\eta}
\ge 2x_b+\frac{2g(2a)}{a x_b}+o(1)
\ge4A+o(1).
\tag{14}
\]

Equations (10) and (14) prove \(T_b/(b\eta)\to4A\).
Finally \(K_a-(2b+2a)=O(b\eta^2)=o(b\eta)\), which gives (8).
All error estimates above are for fixed \(a>0\); uniformity as
\(a\to0\) or \(a\to\infty\) is not asserted. \(\square\)

### 5.3 Location of every maximizing block

Equality in the limiting arithmetic-geometric mean comparison forces

\[
\frac{a-t_b}{b e^{-b}}\longrightarrow A,
\qquad
\frac{a-u_b}{b e^{-b}}\longrightarrow A.
\tag{15}
\]

Moreover the discarded term in (14) must be of smaller order, which,
using \(g(d)\sim d^2/2\), proves \(t_b-u_b=o(e^{-b})\).
In the original angle coordinate,

\[
1+c_b\sim\frac b a A e^{-b}.
\tag{16}
\]

Thus the rare background eigenvalue has weight of order \(e^{-B}\),
while the optimizing angular displacement \(1+c_b\) has order
\(B e^{-B/2}\). The exponent one-half comes from balancing the spectral
displacement cost against the rare eigenvalue's remainder. These are
properties of the maximizing exceptional blocks, not a circuit lower bound.

## 6. Normalized qubits achieve the same leading expansion

The asymptotic witness need not use the dilution construction. Choose
\(u=a-bA e^{-b}\) as above, determine \(c\) by (6), and choose

\[
t=\log\frac{\cosh(b+u)}{\cosh b}
=u+\log\frac{1+e^{-2b-2u}}{1+e^{-2b}}.
\tag{17}
\]

Then \(\operatorname{Tr}\exp(\log\omega-L)=1\), so this is a pair of
faithful normalized qubit states. For all sufficiently large \(b\),
\(|t|<a\), and its logarithm difference has width exactly \(2a\).
Here \(d=t-u=O(e^{-2b})\), which is negligible in the preceding asymptotic
calculation; (10) still holds. Its relative entropy is
\(D=G\sim aA e^{-b}\). Its normalized variance quotient is
\(V/D=N/G-D=R-O(e^{-b})\), whose difference from \(R\) is
\(o(b e^{-b})\). Consequently normalized qubits have the same complete
leading expansion (8).

This does not say normalized qubits attain the full finite-parameter
frontier. It says their finite-parameter deficit becomes smaller than the
leading low-temperature deficit just computed.

## 7. What remains unresolved

The exact finite-\((B,\Delta)\) maximizing pair and the boundary/interior
transition remain unsolved here. The data in the source already showed a
phase with \(t=a\) and another with \(t<a\). The new coordinates make this
an ordinary two-variable positive-remainder problem, and provide exact
stationarity equations if needed.

The strict additive inequality, the boundary-layer asymptote, and the
normalized-qubit realization are derived above. Literature searches made
during this continuation did not establish priority for them. The
appearance of \(B\coth(B/2)\) is consistent with the already established
ordinary/canonical covariance comparison and quantum fluctuation-dissipation
factors. No claim is made that this hyperbolic factor itself is new.

## 8. Provenance and reproducibility

- Recovered exact frontier: source `FRONTIER_SATURATION.md`, Theorem 1.
- Recovered dimensional reduction: source `FRONTIER_DIMENSION_TWO.md` and
  `FRONTIER_DIMENSION_THREE.md`.
- Recovered large-background result to be strengthened: source
  `MAIN_RESULT.md`, equation (15b).
- New derivation: equations (2)–(17) of this note.
- `check_frontier_decomposition.py` checks the exact identities at high
  precision and records the explicit asymptotic witnesses. Its numerical
  output is diagnostic, not a proof of global optimization.
