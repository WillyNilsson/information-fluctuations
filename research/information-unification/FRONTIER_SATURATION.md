# The exact frontier uses the full internal contrast

13 December 2026. Research direction: Willy Nilsson. Mathematical work,
implementation and internal review: ChatGPT research agents.

**Status.** This note gives a complete written proof of the internal-width
saturation conjecture left in `FRONTIER_DIMENSION_TWO.md`. It uses that
note's written dimension reduction and the established BMV representation
for a projection. The scalar inequalities and positive-measure comparison
have a separate Lean implementation in `FrontierSaturation.lean`; the full
matrix-to-optimization chain is not Lean formalized. The internal review
was performed by another AI agent, not by an external human referee.

## 1. Exact two-variable formula

Keep the all-finite-dimension normalized-state frontier $F(B,\Delta)$ from
`FRONTIER_EXPLORATION.md`. Thus the states are faithful, their relative
entropy is positive, the logarithm of the first state has spectral width
at most $B$, and their logarithm difference has width at most $\Delta$.
Assume $B>0$ and $\Delta>0$, and put

$$
b=B/2,\qquad r=\tanh b,\qquad a=\Delta/2.
$$

**Theorem 1.** Exactly,

$$
\boxed{F(B,\Delta)=
\max_{\substack{-a\le t\le a\\-1\le c\le1}}
\frac{t^2+a^2+2trac}
{t+rac+e^{-t}\cosh\sqrt{b^2+a^2-2bac}/\cosh b-1}.}
\tag{1}
$$

The denominator is strictly positive everywhere on this compact rectangle.
Consequently the maximum in (1) is attained by an exceptional block. The
normalized pairs approaching the same value still use the dilution
construction from the earlier note and can have increasing dimension.
This theorem does not claim that a normalized pair of two-dimensional
states attains the all-dimension frontier.

For $B=0$ the already established answer is $F(0,\Delta)=\kappa(\Delta)$,
where $\kappa(x)=x^2/(x+e^{-x}-1)$ for $x\ne0$ and $\kappa(0)=2$.
There is no distinct normalized pair at $\Delta=0$, so that case is
described by the small-contrast limit rather than by this optimization.

The only optimization left in (1) is over the position of two contrast
levels and their orientation relative to the background eigenvectors.
Their separation is exactly the allowed width $\Delta$. A closed elementary
formula for the maximizing position and orientation is not asserted.

## 2. A scalar shift inequality

Write $g(x)=x+e^{-x}-1$. For $\Delta\ge0$ and $s,u\in[0,1]$,

$$
g\bigl(\Delta[s+(1-s)u]\bigr)
\ge g(\Delta u)+(1-u)g(\Delta s).
\tag{2}
$$

To prove (2), subtract its right side from its left side and call the
result $h(u)$. Its values at both endpoints are zero. Direct differentiation
gives

$$
h''(u)=\Delta^2e^{-\Delta u}
\left[(1-s)^2e^{-\Delta s(1-u)}-1\right]\le0.
\tag{3}
$$

Concavity therefore gives $h(u)\ge0$ throughout the interval. We also use

$$
g(\Delta s)\ge s^2g(\Delta),\qquad
g(\Delta u)\le u g(\Delta).
\tag{4}
$$

The second assertion follows from convexity and $g(0)=0$. For the first,
the exact integral remainder

$$
g(x)=x^2\int_0^1(1-v)e^{-xv}\,dv
$$

shows that $g(x)/x^2$ is decreasing; the integral formulation also covers
$s=0$ without division. Finally $g(-x)\ge g(x)$ for $x\ge0$, by the same
integral or by $e^x-e^{-x}-2x\ge0$.

## 3. Semidefinite blocks are dominated by a full-width projection

Fix a faithful normalized matrix $\omega$ and a nonzero orthogonal
projection $Q\ne I$. Put $p=\operatorname{Tr}\omega Q$, so $0<p<1$.
The BMV theorem supplies a positive probability measure $\mu$ on $[0,1]$
such that

$$
\operatorname{Tr}e^{\log\omega-zQ}
=\int_0^1 e^{-zu}\,d\mu(u),\qquad
\int_0^1u\,d\mu(u)=p.
\tag{5}
$$

Its support is in the convex hull of the eigenvalues of $Q$. The mass is
one by evaluating at zero, and the first moment follows by differentiating
there. The compact support permits differentiation under the integral.
The representation extends to real $z$ by real analyticity (equivalently,
both sides are entire in $z$). Only the two-dimensional case is needed in
the application below, although this lemma holds in every finite dimension.
Stahl's Theorem 2 gives the support statement explicitly; his Proposition 1
also records the earlier two-dimensional representation.

Consider

$$
L=yI+(\Delta-y)Q,\qquad 0\le y\le\Delta,
\qquad s=y/\Delta,
$$

with $\Delta>0$. Its upper eigenvalue is $\Delta$. In the exceptional-block
quotient $R=N/G$,

$$
N=\Delta^2[p+(1-p)s^2],\qquad
G=\int g\bigl(\Delta[s+(1-s)u]\bigr)\,d\mu(u).
\tag{6}
$$

Let $G_0=\int g(\Delta u)\,d\mu(u)>0$. Positivity also follows from the
strict trace-exponential remainder for the nonzero matrix $\Delta Q$.
Integrating (2) and then applying (4) gives

$$
\begin{aligned}
G&\ge G_0+(1-p)g(\Delta s)\\
 &\ge G_0+(1-p)s^2g(\Delta)\\
 &\ge G_0\left[1+\frac{1-p}{p}s^2\right],
\end{aligned}
\tag{7}
$$

where the last line uses $G_0\le p g(\Delta)$. Thus

$$
R\bigl(\omega,yI+(\Delta-y)Q\bigr)
\le R(\omega,\Delta Q).
\tag{8}
$$

The numerator is essential here: because $Q^2=Q$, it is the endpoint
second moment in (6), not the second moment of the BMV measure. No
identification of ordinary and canonical quantum variance is used.

The same representation and $g(-x)\ge g(x)$ show that reflecting a
negative semidefinite block to a positive one cannot decrease its quotient.
The scalar cases $Q=0$ and $Q=I$ are handled directly by
$x^2\le\kappa(\Delta)g(x)$ for $x\le\Delta$.

## 4. A fractional-linear coordinate reaches the boundary

By the preceding written reductions, it suffices to consider the background
$\omega=(I+rZ)/2$ and

$$
L=tI+a(cZ+\sqrt{1-c^2}X),\qquad
0\le a\le\Delta/2,\quad |t|\le\Delta-a,\quad |c|\le1.
\tag{9}
$$

Exclude $(t,a)=(0,0)$. Its quotient has the formula in (1), with $a$ still
variable. Define two new coordinates

$$
v=rac,\qquad q=\sqrt{b^2+a^2-2bac}.
$$

Fix $t$ and $q$, and vary $v$. Eliminating $a^2$ gives

$$
\begin{aligned}
a^2&=q^2-b^2+2bv/r,\\
N&=q^2-b^2+t^2+2(t+b/r)v,\\
G&=t-1+e^{-t}\cosh q/\cosh b+v.
\end{aligned}
\tag{10}
$$

Both numerator and denominator are affine functions of $v$. A ratio of
two affine functions with positive denominator is monotone or constant,
because the numerator of its derivative is constant.

Put $M(t)=\min\{\Delta/2,\Delta-|t|\}$. The allowed values of $v$ form
the closed interval

$$
r(b-q)\ \le v\ \le
\min\left\{r(b+q),\ \frac{r}{2b}\bigl(M(t)^2-q^2+b^2\bigr)\right\}.
\tag{11}
$$

Indeed, $|v|\le ra$ is equivalent to $(v-rb)^2\le r^2q^2$, and the
second upper bound is exactly $a^2\le M(t)^2$. The value of $a^2$ is
already nonnegative at the lower endpoint, where it equals $(q-b)^2$,
and increases with $v$. Thus (11) gives both necessary and sufficient
conditions. If $a>0$, recover $c=v/(ra)$; if $a=0$, the block is scalar.

Unless an endpoint is the excluded zero block, some endpoint of (11) has
at least the original quotient. The sole zero-block case is
$t=0,q=b,v=0$. On that slice every nonzero point satisfies

$$
N=(2b/r)v,\qquad G=v,\qquad R=2b/r.
\tag{12}
$$

The feasible interval has a positive upper endpoint because $B,\Delta>0$.
Choosing that endpoint therefore handles the puncture without invoking a
possibly unattained limit.

There are now three possible endpoint types. At $v=r(b-q)$ or
$v=r(b+q)$, $|c|=1$ unless $a=0$, so $L$ commutes with $\omega$.
At the other endpoint, $a=M(t)$. If $|t|\le\Delta/2$, this is precisely
$a=\Delta/2$, as desired. If $|t|>\Delta/2$, the block is semidefinite
and its extreme eigenvalue is $\Delta$ or $-\Delta$. Equation (8), and
reflection in the negative case, replace it by $\Delta Q$ with no smaller
quotient. That replacement also has $a=\Delta/2$.

In the commuting case, the quotient is bounded by $\kappa(\Delta)$ by
the scalar inequality applied to each eigenvalue. A commuting rank-one
$\Delta Q$ realizes exactly $\kappa(\Delta)$ for the same background.
Thus this case is dominated by a full-width block as well.

Every admissible block is consequently dominated by one with
$a=\Delta/2$. Such blocks have $|t|\le\Delta/2$, so their internal
interval includes zero and has width exactly $\Delta$. The denominator
is continuous and strictly positive on the compact parameter rectangle,
since the matrix is always nonzero. Its quotient therefore attains a
maximum. Combining this with the earlier exceptional-block identity
proves Theorem 1.

## 5. Formal scope and provenance

`FrontierSaturation.lean` proves the scalar shift, scaling and reflection
inequalities directly. Its measure theorem uses a genuine probability
measure supported in $[0,1]$, with explicit integrability hypotheses. It
does not assume the quotient comparison as an input. Its affine-ratio
lemmas are purely algebraic. Construction of the projection's BMV measure,
the Pauli-coordinate matrix formulas and the full frontier reduction remain
written arguments.

The preceding dimension reduction also still uses written analytic
interfaces: optimizer stationarity, Lieb concavity, the cubic
trace-exponential Hessian and the log-concave varentropy theorem. The new
actual-matrix dimension theorem in `FrontierDimension.lean` discharges the
linear algebra step previously represented only by scalar arithmetic.
`BoundaryMinimum.lean` also proves the boundary minimum principle from the
actual Frechet Hessian using a negative quadratic perturbation. The
specialized cubic Hessian and its varentropy estimate remain to be connected
in Lean.

The saturation argument was independently rederived by another ChatGPT
agent, including the feasible interval, the puncture, the projection
remainder inequality and the negative reflection. This is an internal
mathematical check. Literature priority and external peer review remain
separate questions.

### Primary source

H. R. Stahl, *Proof of the BMV conjecture*, Acta Mathematica **211** (2013),
255–290, [DOI](https://doi.org/10.1007/s11511-013-0104-z),
[author preprint](https://arxiv.org/abs/1107.4875). Theorem 2 of the preprint
gives support in the spectral interval; Proposition 1 gives the explicit
two-dimensional case. The saturation argument above is our application
of that established representation and of the earlier reductions in this
repository.
