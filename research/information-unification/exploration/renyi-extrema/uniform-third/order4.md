# The two-output maximizer persists up to order four, sharply

**Theorem.** Under the hypotheses of [the two-node theorem](quadrature.md), the same two-node law maximizes \(M_\alpha\) for \(3<\alpha\le4\), strictly unless the posterior has this law. The one-variable capacity formula and the sharp equal-cost slope formula there therefore apply all the way through order four. The endpoint is sharp for this fixed-prior theorem.

This strengthens the fixed-prior statement and leaves the optimization over the prior open. It does not extend the universal BSC upper bound beyond \(8/3\). The proof below needs only a small rational polynomial sign check. The single order \(\alpha=4\) needs no computation.

## Geometry from the row costs

Continue to write \(p\le q=1-p,\ m=1-2p\), so \(0\le m<1-2/e<.265\). Use the centered posterior coordinate \(s=2z-1\). The nodes \(a<p<b\) of the previous note become \(-u,v\), with \(u>m,\ v\ge u\). Endpoint nodes already force uniqueness, so take \(u,v<1\). Put
\[
 t=\alpha-1,\qquad \beta=t-1\in(1,2],\qquad
 n=\frac{q^t-p^t}{q^t+p^t}=\tanh(t\operatorname{atanh}m).
\]
We will use
\[
 v>\sqrt 2\, n,\qquad
 0\le n\le n_3:=\frac{m(3+m^2)}{1+3m^2}<N:=27/40.       \tag{1}
\]
The bound on \(n_3\) follows by monotonicity at \(m=.265\).

For \(m=0\) the first inequality is immediate. Otherwise \(G\) from Section 2 of the previous note is negative at \(b\). Its expression in \(s\) vanishes doubly at \(-m\), with second derivative a positive constant times \((m-s)/(1-s^2)\). By convexity up to \(m\) and concavity thereafter, to prove (1) it suffices to show
\[
 I=\int_{-m}^w \frac{(w-s)(m-s)}{1-s^2}\,ds>0,\qquad w=\sqrt2\, n_3<1.
\]
Write \(r=m/w\), so \(.235+.61m^2<r<1/3\). Indeed
\(r=1/(3\sqrt2)+8m^2/[3\sqrt2(3+m^2)]\).
After scaling \(s=wx\), bound the denominator factor \(1/(1-w^2x^2)\) below by one on the negative part of the interval. Integrate its geometric series on \([0,1]\) to get
\[
 I/w^3\ \ge\
 \frac{3r^2}{2}+\frac{5r^3}{6}+
 \sum_{k\ge0} w^{2k}\left[
 \frac{r}{(2k+1)(2k+2)}-\frac1{(2k+2)(2k+3)}\right].
\]
The first two terms together with \(k=0\) exceed \(.044+.8m^2\) by the tangent at \(r=.235\). All terms with \(k\ge1\) are negative. Replacing \(w^{2k}\) by \(w^2\) there gives the lower bound \(w^2[r(\log2-1/2)-(5/6-\log2)]>-.096w^2\), using \(\log2>.693\). Since \(w^2\le18m^2/(1+5m^2)\) by expansion, the resulting lower bound has positive numerator \(.044-.708m^2+4m^4\) over \(1+5m^2\). This proves (1).

## The Hermite residual as a linear regression

Use \(R_0\) from Section 3 of the previous note, now composed with \(z=(1+s)/2\). Up to a positive constant,
\[
 (1-s^2)R_0''(s)=W(s)=F(s)-A-Qs,\qquad
 F(s)=1+\beta n s-(1-s^2)
  \frac{(1+n)(1+s)^\beta+(1-n)(1-s)^\beta}{2}.
\]
The double zeros of \(R_0\) at \(-u,v\) imply that \(W\) has zero integral and first moment against \(d\mu=ds/(1-s^2)\) on that interval. Thus \(Q=\mathcal B(F)\), where
\[
 \mathcal B(f)=\frac{\operatorname{Cov}_\mu(s,f(s))}{\operatorname{Var}_\mu(s)}
\]
uses the normalized measure. The residual \(W\) must change sign at least twice there. Also \(W''>0\) for \(0<s<1\). Indeed \(F''\) is a positive constant times
\[
 (3-t)(U+V)+(t+1)s(U-V),\quad
 U=(1+n)(1+s)^{t-2},\quad V=(1-n)(1-s)^{t-2}.
\]
If \(m=0\), symmetry also gives strict convexity to the left, and the proof is complete by the signs \(+,-,+\) from Section 3 of the previous note. For \(m>0\) we will show \(W'<0\) on \((-1,0]\). Strict decrease there followed by strict convexity on the right permits just the same signs, proving strict majorization.

## A lower bound on the slope \(Q\)

The key estimate is
\[
 \mathcal B(s^3)\ \ge\ 3j^2+3l^2/5\ \ge\ v^2/2\ > n^2,
 \qquad j=(v-u)/2,\quad l=(v+u)/2.                         \tag{2}
\]
The middle step uses \(j+l=v\) and the last uses (1). To prove the first step, write \(s=j+lx,\ |x|\le1\). In the \(x\) coordinate the measure has density proportional to
\[
 w(x)=\frac1{1-(j+lx)^2}=\sum_{i\ge0} d_i x^i,\qquad
 d_i=\frac12\left[\frac{l^i}{(1-j)^{i+1}}+
              \frac{(-l)^i}{(1+j)^{i+1}}\right].
\]
These series converge absolutely since \(u,v<1\), and \(d_{2k}\ge d_{2k+1}\ge0\). The covariance of \(x\) and \(x^2\) is nonnegative, since the conditional mean of \(x\) at \(|x|=y\) is \(2jly^2/(1-j^2-l^2y^2)\), increasing in \(y\). Moreover the covariance of \(x\) with \(x^3-3x/5\) is nonnegative. Before normalization it is
\[
 2\sum_{k\ge0}(d_{2k}-\mathbb E_\mu[x]d_{2k+1})
   \left(\frac1{2k+5}-\frac{3}{5(2k+3)}\right)\ \ge0 .
\]
Expanding \((j+lx)^3\) proves (2).

For even \(i\), \(\mathcal B(s^i)\ge0\) since the conditional mean of \(s\) at \(|s|=y\) is zero up to \(u\) and \(y\) above it. For odd \(i\ge3\), \(\mathcal B(s^i)\le(i/3)\mathcal B(s^3)\) by monotonicity of \((i/3)s^3-s^i\) on \([-1,1]\). Put
\[
 c_i=\left|\binom\beta i\right|,\qquad
 A_2=c_2,\quad A_3=c_3,\quad A_4=c_4,\quad A_5=c_5 .
\]
The binomial expansion gives
\[
 F(s)=(1-A_2)s^2+n(\beta+A_3)s^3+
 \sum_{\substack{i\ge4\\ i\ {\rm even}}}(c_{i-2}-c_i)s^i
 -n\sum_{\substack{i\ge5\\ i\ {\rm odd}}}(c_{i-2}-c_i)s^i .
\]
The differences of coefficients are nonnegative. Discarding even powers and bounding the odd powers yields
\[
 Q\ \ge\
 n\left[\beta+A_3-\tfrac13\sum_{i\ge5,\ i\ {\rm odd}} i(c_{i-2}-c_i)\right]\mathcal B(s^3)
 = n\,\frac{\beta+2^\beta}{3}\,\mathcal B(s^3)
 > n^3\,\frac{\beta+2^\beta}{3}.                            \tag{3}
\]
Here \(\sum_{i\ge3,\ i\ {\rm odd}} c_i=\beta-2^{\beta-1}\) follows by evaluating the binomial series at both endpoints. For clarity, substituting \(-x\) and increasing \(x\) to one shows \(\sum_{i\ge2} c_i=\beta-1\) by monotone convergence, giving absolute convergence. The remaining telescoping uses \(ic_i\to0\) since \(c_i\) is decreasing and summable.

## An upper bound on the derivative on the left

For \(0\le x<1\), every omitted term of the differentiated series at \(-x\) has nonpositive sign, so
\[
 F'(-x)\le-2(1-A_2)x+3n(\beta+A_3)x^2
       -4(A_2-A_4)x^3-5n(A_3-A_5)x^4.                  \tag{4}
\]
At the single order four, \(\beta=2\) and this reads \(6nx^2-4x^3\le 2n^3\), exactly what (3) requires.

For the whole range let \(r=2-\beta,\ y=x/n\). Since \(\log2<.7\), a tangent bound gives
\[
 (\beta+2^\beta)/3\ge 2-19r/15 .
\]
Subtract the right side of (4) divided by \(n^3\) from this last lower bound. It suffices to show
\[
 D(n,r,y)=2-\tfrac{19}{15}r+\frac{2(1-A_2)y}{n^2}
 -3(\beta+A_3)y^2+4(A_2-A_4)y^3+5n^2(A_3-A_5)y^4\ge0.       \tag{5}
\]
At fixed \(r,y\) this decreases weakly with \(n\) on \(0<n\le N,\ ny\le1\). Indeed
\(5(A_3-A_5)n^4y^3\le5Nr/3\le2(1-A_2)\),
using \(A_3=A_2r/3,\ 1-A_2=(\beta+1)r/2\). Thus use \(n=N\) for \(0\le y\le1/N\) and \(n=1/y\) thereafter.

For \(n=1/y\) the resulting polynomial has the form
\[
 2-19r/15+(2+2A_2-4A_4)y^3-(3\beta-2A_3+5A_5)y^2 .
\]
Its cubic coefficient is at least \(2+4A_2/3\ge3\beta/2\), since \(A_4=A_3(1+r)/4\le A_2/6\). The coefficient subtracted on \(y^2\) is at most \(3\beta\), since \(A_5=A_4(2+r)/5\le3A_3/10\). The polynomial is therefore increasing for \(y\ge1/N>4/3\).

It remains to check \(D(N,r,y)\) on \([0,1]\times[0,40/27]\). Its bidegree is at most \((5,4)\). In the Bernstein basis on the four rectangles split at \(r=1/2,\ y=1\), the minima of its coefficient lists are
\[
 \begin{array}{c|cc}
     &0\le y\le1 &1\le y\le40/27\\ \hline
 0\le r\le1/2 &0&0\\
 1/2\le r\le1 &11/15&134093/1476225 .
 \end{array}
\]
These values are reproduced by running `python3 -B quartic.py` in this directory. The [script](quartic.py) uses only rational arithmetic. It recovers polynomial coefficients on each rescaled unit interval by Newton interpolation at \(i/d,\ 0\le i\le d\), then converts powers \(x^j\) to Bernstein coefficients \(\binom ij/\binom dj\) for \(i\ge j\), zero otherwise. The basis is nonnegative, so the four checks prove (5). Equations (3) and (4) give \(W'<0\) on the left as required.

## Why the order cannot increase

At a uniform prior the two-node law must be the binary symmetric channel by uniqueness and reflection. In the notation of [sharp.tex](../uniform-moments/sharp.tex), its curve is
\[
 b_t(C)=1+t(t+1)C+
 \tfrac16t(t+1)t(t-3)C^2+O(C^3)
\]
by expanding in the centered posterior and eliminating its square. For \(t>3\), the curve is strictly convex close to zero. A revealed mixture of a constant output and a symmetric channel at a small fixed positive capacity therefore strictly improves the moment at every smaller positive capacity. It preserves the uniform optimal prior. Thus order four is the last order at which two outputs always suffice at every fixed prior and capacity.
