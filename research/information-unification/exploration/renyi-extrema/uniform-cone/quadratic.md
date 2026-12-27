# Quadratic directions in the unlimited-output cone

This note gives necessary conditions and two reductions for the cone model. It does not settle the conjectured sharp value. All logarithms are natural. Put
\[
  \varphi(r)=r\log r-r+1,\qquad
  g(r)=(r-1)^2-2\varphi(r).
\]

## Fixed positive input probabilities

Write \(p_i>0\) for the input masses, of sum one. Nonconstant rare columns are vectors \(r\ge0\), \(\sum p_i r_i=1\). Their row costs are \(\varphi(r_i)\) and their scalar returns are \(\sum p_i(r_i-1)^2\). The nonzero quadratic directions have \(\sum p_i v_i=0\), row costs \(v_i^2\) and scalar return \(2\sum p_i v_i^2\). Maximize total return of a nonnegative linear combination of these columns with all row costs equal to one.

For three or more inputs with each mass below \(1-1/e\) the dual can be taken to be a vector of real numbers \(s_i\) minimizing \(\sum p_i s_i\), subject to
\[
   \sum_i p_i[(r_i-1)^2-s_i\varphi(r_i)]\le0
   \quad\text{for every rare column.} \tag{1}
\]
Indeed, normalize individual columns by their expected cost. Their set is compact after including quadratic directions by the second-order expansion at one. For input \(i\) with mass \(p\), put \(x=p/(1-p)\). Jensen on the other inputs gives conditional mean cost at least \(\varphi(1-x(r_i-1))\). For \(x\ge e-1\) this is at least \(\varphi(r_i)\). When \(r_i<1\), this follows by the sign of \(\varphi(1+(e-1)z)-\varphi(1-z)\) for \(0\le z\le1\). That difference vanishes at both ends, with zero initial derivative and strictly decreasing second derivative. When \(r_i>1\), use the larger absolute displacement on the low side. A nontrivial quadratic column also has strict inequality of these costs by Cauchy. Thus feasibility requires \(p\le1-1/e\). At equality all nonconstant columns are forced to be zero on this input and constant \(e\) elsewhere by strict convexity. Their return per expected cost is \(e-1<2\).

In the remaining case \(p_i<1-1/e\) for all inputs. For each index take the column equal to zero there and \(1/(1-p_i)\) elsewhere. Its cost at that index is strictly higher than elsewhere. Positive combinations of these \(d\) vectors realize the ones vector by equalizing their excesses. The cost matrix, a positive diagonal plus a nonnegative rank-one term with identical rows, is invertible. This puts the all-ones vector in the relative interior of the attainable normalized costs. A supporting affine function there gives (1), absorbing its constant into the weights since normalized costs have expected value one. Quadratic inequalities follow by continuity and each active column must give equality.

## What an active quadratic column forces

Let \(t_i=s_i-2\). The Hessian condition is
\[
  \sum p_i t_i v_i^2\ge0\qquad(\sum p_i v_i=0).
\]
In particular at most one \(t_i\) is negative. Assume there is an active quadratic direction. It belongs to the kernel of this quadratic form on the hyperplane. Therefore \(t_i v_i\) is constant. The following cases exhaust the possibilities.

**Nonnegative case.** If all \(t_i\ge0\), there must be at least two zero indices. Every mean-zero direction supported on them is a null direction. Taylor expansion of (1) at \(r=1+\epsilon v\) at both signs gives \(\sum p_i s_i v_i^3=0\). Testing pairs forces all zero-index masses equal. Testing \((1,1,-2)\) excludes three such indices. Thus precisely two indices have \(s=2\), with equal masses \(p\), and the quadratic part splits between them.

Each active nontrivial rare column in this case has one entry above one and all remaining entries strictly between zero and one. Indeed no entry is zero by the infinite derivative there. The common stationary price \(\lambda=2(r_i-1)-s_i\log r_i\) is positive at any subunit entry. An above-unit entry must then be on the strictly convex branch of the summand in (1). Two such entries contradict constrained maximality by varying only those coordinates.

If neither zero index has a high, their rare rows agree by uniqueness of the low roots. Keep their quadratic split. More than \(d-2\) rare columns allow a nonzero scale perturbation keeping the costs of all other inputs fixed, oriented to decrease or preserve the common low cost. Either sign is feasible locally by adjusting the positive quadratic slack. The objective derivative must vanish in a maximizing law. The perturbation can be continued until one rare scale vanishes. Indeed any column with zero cost on every other input would have all its entries one by the merged mean condition. Thus a nonzero perturbation preserving these costs must have both signs. Repeating leaves at most \(d-2\) rare columns and gives the upper bound \(2+R(d-2)\) from [the relaxation](../uniform-small/relaxation.md). If either zero index is high, swapping them gives a valid dual contact for the other, whether or not its scale is positive in the chosen law.

**Signed case.** Write \(s_0=\sigma=2-h\), \(h>0\). The other \(x_i=t_i\) are strictly positive. Up to rescaling the only null direction is \(v_i=1/t_i\). Balance and the vanishing cubic give
\[
  p_0=h\sum_{i>0} p_i/x_i,\qquad
  p_0\sigma=h^3\sum_{i>0} p_i(x_i+2)/x_i^3. \tag{2}
\]
In particular \(0<\sigma<2\). The test
\(r_i=1+\epsilon/t_i+\epsilon^2s_i/(2t_i^3)\)
has mean one by (2). Its fourth-order coefficient in (1) is nonpositive, giving
\[
  \sum_i p_i\frac{s_i(s_i+4)}{t_i^5}\le0 . \tag{3}
\]
Indeed the three contributions before averaging are
\(-s_i^2/(8t_i^5), s_i^2/(4t_i^5), -s_i/(12t_i^4)\).
For \(\eta_i=p_i h/(p_0 x_i)\), \(A_i=(x_i+2)/x_i^2\) and \(A_*=\sigma/h^2\), we have a probability law on \(i>0\) with
\[
 E_\eta A=A_*,\qquad 3\operatorname{Var}_\eta A
 \le 2E_\eta[A_i/x_i]+2A_*/h.
\]
Write \(D=\operatorname{Var}_\eta(A/A_*)\). Cauchy and \(1/x_i^2\le A_i/2\) give
\[
 3D\le h\left(\sqrt{2/\sigma}\sqrt{1+D}+2/\sigma\right). \tag{4}
\]
Consequently for any fixed \(X>0\) the sum of \(p_i/x_i\) over \(x_i\ge X\) is at most \((2/3+o(1))p_0\) as \(h\) tends to zero, uniformly in the number of inputs. Use \(A_i/A_*=O_X(h^2)\) on that set and (4), which first gives \(D=O(h)\).

A second convenient probability law is \(\nu_i=p_i(1+h/x_i)\) on \(i>0\). For \(V=\sum p_i s_i\), (2) gives
\[
 E_\nu x=V-\sigma,\quad
 E_\nu\frac{2h-\sigma x}{x^2}=0,\quad
 E_\nu\frac{h}{h+x}=p_0.
\]
Thus \(\min x_i\le2h/\sigma\), \(E_\nu(1/x)\le\sigma/(2h)\), \(V\ge \sigma+2h/\sigma\) and \(p_0\le \sigma/(\sigma+2)\). The last follows by concavity in \(1/x\).

## A necessary mass bound on a one-high contact

Suppose a rare contact has \(r_i=1+r>1\) on an ordinary index \(i>0\), \(r_0=1-z\) with \(0\le z\le1\), and subunit or unit entries on every other index. Let \(x=x_i\). Then
\[
  \boxed{\quad I_i:=\sum_{j\ne0,i} p_j/x_j>p_i/2.\quad} \tag{5}
\]
The same conclusion holds when \(i,0\) are the two zero indices in the nonnegative case and \(x_j=t_j\) on the other indices.

For the proof first note the strict inequality
\[
   g(1+r)+g(1-z)<(r-z)^2 .
\]
It is equivalent to \(\varphi(1+r)+\varphi(1-z)>rz\).
Use the scalar tangent inequality \(\varphi(1+r)\ge(1+r)z-e^z+1\)
and \(\varphi(1-z)\ge e^z-1-z\) by the power series, strict for \(z>0\).
The case \(z=0\) follows directly. Furthermore
\(g(1+r)/r^3\) decreases on the positive ray and
\(-g(1-z)/z^3\) increases on the unit interval by the integral
Taylor remainder with third derivative \(2/u^2\). Hence for every \(a>0\)
\[
 g(1+r)+a^3g(1-z)<\max(1,a)(r-az)^2. \tag{6}
\]
Use the first test at \(r,az\) for \(a\le1\) and at \(r/a,z\) for \(a>1\).

Write \(q=p_0/p_i,\ L=I_i/p_i\). After dividing by \(p_i\), the total contribution of the other indices to (1) is at most \(-(r-qz)^2/(2L)\), by balance, Cauchy, and \(\varphi(1-u)\ge u^2/2\) for \(0\le u\le1\).
In the nonnegative case \(q=1\) and (5) follows at once. In the signed
case put \(a=h/x\). Equation (2) gives
\[
   q=a+hL,\qquad q\sigma\ge(2+x)a^3.
\]
If \(a>1\), these imply
\(L\ge a(a+1)(2(a-1)+h)/(\sigma h)>1\).
Otherwise rewrite the first two contributions and the quadratic bound for the others as
\[
 \frac{2+x}{2}g(1+r)+\frac{q\sigma}{2}g(1-z)
 -\frac{x r^2}{2}+\frac{qh z^2}{2}-\frac{(r-qz)^2}{2L}.
\]
The last three terms sum to \(-qx(r-az)^2/(2hL)\). Since \(g(1-z)\le0\), (6) makes the whole expression strictly less than
\[
  \tfrac12\left(2+x-\frac{qx}{h L}\right)(r-az)^2
    =\tfrac12(2-1/L)(r-az)^2.
\]
A contact forces (5).

This argument assumes at least three inputs, so \(L>0\). Under \(s_i>0\) for all rows, a positive-price contact indeed has the required pattern whenever its high is an ordinary index. Zeros are impossible by the infinite derivative. Each entry above one would be on a strictly convex branch of its summand at positive price, and one such branch is the maximum possible on the mean hyperplane. This reasoning does not cover nonpositive prices.

