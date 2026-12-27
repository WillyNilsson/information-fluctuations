# Posterior stability through the join

This supplement to [the upper-arc proof](../uniform-transition/full.tex)
uses its notation and its two scalar appendices. The input budget is
\(d\ge74\). All distances between probability vectors use their full
\(\ell^1\) norm. Write \(\pi=(1/d,\ldots,1/d)\).

## Results

For \(0\le C<\log d\), take \(C_0=\max(C,C_*)\) and choose \(l\)
on the symmetric arc at \(C_0\). Put \(z=C_0-C\), \(\tau=C/C_0\),
\(s_j=l\mathbf 1+(v-l)e_j\), and define
\[
 \nu_C=(1-\tau)\delta_\pi+\frac{\tau}{d}\sum_j\delta_{s_j},
 \qquad
 A=\frac{M_{\rm opt}(C)-M}{d\lambda},\qquad
 V=\frac1d\sum_i(dp_i-1)^2 .
\]
Here \(M_{\rm opt}=M_s-d\lambda z\), as given by the two branches.
The results below are for the posterior law under the output mixture,
allowing arbitrary finite output cardinality. At each posterior \(u\)
let \(j\) maximize \(u_j\), with fixed tie breaking, and set
\(r(u)=s_j\) if \(u_j\ge1/2\), \(r(u)=\pi\) otherwise. Use
\[
 T(u,r)=\sum_i\frac{(u_i-r_i)^2}{u_i+r_i},\qquad 0/0=0 .
\]

**Full arc and a strip of the line.** Whenever
\(z\le 1/(1000\log d)\), including exactly at the join,
\[
 \boxed{\quad A\ \ge\ \frac{V}{12}+\frac{\mathbb ET(u,r)}{6720},
 \qquad
 W_1(\mathcal L(u),\nu_C)\le600\sqrt A .\quad}                    \tag{1}
\]
The transport cost in \(W_1\) is the stated \(\ell^1\) distance.
In particular \(\mathbb E\|u-r\|_1^2\le13440A\).
For \(C>C_*\), \(Q=1/\lambda>Q_*=1/\lambda_*\), there is also
\[
 \mathbb E\min_j\|u-s_j\|_1^2
       \le \left(13440+\frac{3600}{Q-Q_*}\right)A .              \tag{2}
\]
At \(C=\log d\) the prior and posterior laws are forced exactly by
maximal entropy and zero conditional entropy.

**Whole straight line.** For arbitrary \(0\le C\le C_*\) and
uniform prior the sharper \(\mathbb E T\le16A\) and
\(W_1\le29\sqrt A\) hold. For a general prior set \(X=\max_i dp_i\).
The following reduction holds on the entire line:
\[
 \mathbb E T\le32\big[A+(1.18+\log d)V\big]
           +4096(\log d)^2(3X+1)V,\qquad
 W_1\le7.1\sqrt{\mathbb E T}+1.5\sqrt V .                       \tag{3}
\]
This reduces stability there to a bound on the prior. It does not give
a gap-only rate on the whole line for arbitrary priors. At \(C=0\),
\(M=1\) irrespective of prior, so no such uniform conclusion can hold
through zero. All these estimates concern an input budget. Splitting
active input rows changes the posterior law if the split labels are kept.

## A pointwise estimate for uniform weights

Write \(F_a(u)=W_\lambda(u)/\lambda\) with weights \(1-a_i\),
and \(F_0\) for the unweighted case. For every \(u\),
\[
                         F_0(u)\ge T(u,r)/16.                   \tag{4}
\]
This statement uses the symmetric arc at \(C_0\), for the line as well.
To prove it, put \(y=u_j,\ \epsilon=1-y,\ s=\epsilon/n\) and
\(r'_j=y,\ r'_i=s\) for \(i\ne j\). Apply the comparison parameter
\(\widehat\eta=\min(1/d,\max(\eta,\epsilon/4))\) of the main proof.
For \(t=u_i,\ i\ne j\), the smaller-coordinate remainder at this
parameter, divided by \(\widehat\lambda\), is \(sR(t/s)\) in the
notation of [the smaller-coordinate appendix](../uniform-partner/body.tex).
For \(x=t/s\le1.5\) it gives \(R(x)\ge .36(x-1)^2\), and for \(x>1.5\)
it gives \(R(x)\ge .18(x-1)\). Hence the sum is at least
\(.18T(u,r')\). At \(\epsilon=0\) both sides are zero.

The large-coordinate estimate is
\(G/\widehat\lambda\ge .10 T(r',r)\). Here are the details.

* For \(\epsilon\le4\widehat\eta\), the exact expansion of \(G\),
  \(J(\epsilon,\widehat\eta)\ge(\epsilon-\widehat\eta)^2/
   (2\max(\epsilon,\widehat\eta))\), and
  \(c\widehat\eta\widehat Q<.06\) give
  \[
    G/\widehat\lambda\ge
          .26\,(\epsilon-\widehat\eta)^2/\max(\epsilon,\widehat\eta).
  \]
  If \(\widehat\eta=\eta\) this dominates
  \(.26(\epsilon-\eta)^2/(\epsilon+\eta)\). Otherwise
  \(\widehat\eta=\epsilon/4\) and the displayed bound is at least
  \(.14625(\epsilon-\eta)^2/(\epsilon+\eta)\).
* For \(\epsilon\ge4/d,\ y\ge1/2\) the comparison is at the join and
  the main proof gives \(G/\lambda_*\ge.56(\epsilon-1/d)\ge.42\epsilon\).
* For \(y<1/2\), use the two join estimates
  \(G/\lambda_*\ge.163(y-1/d)\) when \(dy-1\ge.45\) and
  \(G/\lambda_*\ge.378d(y-1/d)^2\) otherwise. Both imply the lower
  bound \(.163(y-1/d)^2/(y+1/d)\).

In the first two cases \(T(r',r)=2(\epsilon-\eta)^2/
[(\epsilon+\eta)(2-\epsilon-\eta)]\). In the third case replace
\((\epsilon,\eta)\) by \((y,1/d)\). In each instance
\(2/(2-1/2-1/74)<1.4\), giving the claimed coefficient .10.
Finally \(\sqrt T\) is a metric by the identity
\[
 \frac{(a-b)^2}{a+b}=2\int_0^\infty(a e^{-at}-b e^{-bt})^2\,dt .
\]
The triangle inequality and \(1/.18+1/.10<16\) prove (4).

## Keeping some of the unweighted estimate

Suppose \(z\le1/(1000\log d)\). Use \(\rho=1.0025\). The weighted
test in the main proof remains valid at the inflated vector
\(a'_i=\rho a_i\). It is only a vector of weights. It need not
correspond to a prior. We detail every change.

1. The row identity gives \(x_i\le e^{\delta+z}\) where
   \(\delta=\log d-C_0\). Thus \(\delta+z<.13\), and
   \(-\rho\le a'_i\le \rho(e^{\delta+z}-1)<.139\).
   Here \(\delta\le\log(74/73)+2\log(73)/74\).
   In all cases \(c(Q-1)\max_i a'_i<.48\). For \(z=0\)
   use the decreasing envelopes of the main proof, keeping the
   numerical slack before rounding to .48. For \(z>0\) we are
   already at the join, \(Q\le1.014\log d\), and
   \(e^{\delta+z}-e^\delta\le1.14z\). The resulting common bound is
   \[
     \rho\left[1.014(.507\cdot8.61-1)\,1.07\frac{9.61}{74}
                  +1.014^2\cdot1.14/1000\right]<.48 .
   \]
   These inequalities persist along comparison to larger \(l\)
   because \(Q\) decreases. Transfer and the large-coordinate
   argument only require these upper bounds, \(\sum a'_i=0\)
   and \(1-a'_i\ge.86\). In particular the negative-\(a'\) cases
   use a square completion or a favorable sign.
2. In the smaller-coordinate proof the bound on negative \(a'\)
   matters in the two large positive-deviation cases with negative
   slope, where \(t=-a'\le\rho\). For \(\epsilon>.1,\ y\ge3\),
   replace \(2F(y)>1.5\) by \((1+1/t)F(y)>1.99\cdot.75>
   \log10-1+.048\). For \(\epsilon\le.1,\ y\ge5\), when \(t\le1\)
   the old proof applies. When \(1<t\le\rho\),
   \(e^{-L/t}/t\le e^{-.99L}\). Hence it suffices to bound
   \(y e^{-1.99L}\). Its logarithmic derivative times \(y\) is
   \(-.99+1.99[\log(1+y)/y+\gamma y]\), convex and negative at five.
   As in the original proof the maximum is at an endpoint, bounded
   by \(\max(5e^{-1.99\cdot1.1},e^{2.42}73^{-.79})<.6\).
   The same smaller-coordinate constant follows.
3. For the actual prior, the prior appendix still gives
   \(H(a_i)-\delta-\theta/\lambda+D_i/\lambda\ge3/8\).
   For \(z>0\) its row inequality has the larger left side
   \(\delta+z+w\), which only helps. The proof uses
   \(w\ge-.13,\ x_i\le1.14\), both valid above.
   In the loss identity itself \(\delta\) is replaced by
   \(\delta+z\) and \(D_*\) by \(D_*+d\lambda z\). Thus the
   retained prior cost is at least \(3/8-z\).

Now \(F_a=(1-1/\rho)F_0+F_{a'}/\rho\). The main proof of the bound on
\(\mathbb E F_{a'}\) uses the **actual** posterior means, including
the estimate for the probability of choosing \(j\). It incurs a
factor \(\rho^2\) on the squares. With \(D/d=A+D_*/d+\lambda z\)
this gives
\[
 \begin{split}
 (1+\rho\cdot.68\cdot1.14\,\lambda V)A
 \ \ge\ &(1-1/\rho)\mathbb E F_0\\
 &+V\left[\frac38-z-\rho\left(
 \frac{.12\cdot1.14}{1-4/d}+.12+
             .68\cdot1.14(2/d+\lambda z)\right)\right].
 \end{split}
\]
Using \(V\le\max_i a_i<.14,\ \lambda<1/4,\ z\le .001/4.29\)
gives \(A\ge V/12+\mathbb E F_0/420\). Apply (4) for (1).

For \(y<1/2\) and \(C>C_*\) the unweighted transfer derivative
is \(\sum b(u_i)-D_*/d\ge .5-2/d>.47\) all the way to the join.
As \(F_0\ge0\) there, the probability of this event is at most
\(420A/[.47(Q-Q_*)]\). Charge the maximal squared distance 4
on that event, and use \(\|u-r\|_1^2\le2T(u,r)\) elsewhere for (2).

## Reduction for every point on the straight line

Take \(l=l_*\). At uniform prior the loss identity reads
\(A=\mathbb E F_0\), so (4) suffices. For arbitrary priors,
set \(f=(g-m)/\lambda_*\). This vanishes at every coordinate of
\(r\), including \(1/d\). For \(t\in[0,1]\) and
\(w\in\{v,l,1/d\}\),
\[
                 |f(t)|\le 4(\log d)|t-w|.
\]
Indeed the secant slopes of \(t\log t\) through \(w\) lie
between \(\log w\) and 1, and \(Q_*\le1.014\log d\),
\(\theta Q_*<.06,\ |\log l|<2\log d\).
As \(r_i\le 2u_i+1/d\),
\(\mathbb E\sum_i a_i^2(u_i+r_i)\le(3X+1)V\).
Apply Cauchy to \(\mathbb E\sum_i a_i f(u_i)\) and use (4).
The prior cost is at least \(-1.18-\log d\) per unit of \(V\)
by \(H\ge-1,\ D_i\ge0\). Therefore
\[
 A\ge \mathbb E T/16
   -4\log d\sqrt{(3X+1)V\mathbb E T}-(1.18+\log d)V.
\]
Young's inequality gives the first estimate in (3).

## Recovering the weights and the transport bound

Let \(q_j=\Pr(r=s_j),\ q=\sum q_j,\ L=\mathbb E\|u-r\|_1
\le\sqrt{2\mathbb E T}\). First transport \(u\) to \(r\).
Since \(\mathbb E u=p\) and
\(\mathbb E r-\pi=(v-l)(q_j-q/d)_j\), the cost to rebalance
the informative types to equal weights with total \(q\) is
at most \(L+\sqrt V\). Changing the resulting informative mass
to \(\tau\) costs at most \(2|q-\tau|\).

For any distributions \(u,r\) here the entropy difference obeys
\[
       |H_{\rm ent}(u)-H_{\rm ent}(r)|
                 \le 2(\log d)\sqrt{T(u,r)} .
\]
To see this, the absolute coordinate secant slope is bounded
by \(\max(1,-\log\max(u_i,r_i))\). For any law \(p\),
\(\sum p_i(\log p_i)^2\le(\log d)^2+2\log d+2\) by integrating
the tail bound \(\Pr(-\log p_X>s)\le\min(1,de^{-s})\).
Cauchy gives the coefficient
\(\sqrt{2[(\log d)^2+2\log d+3]}\le2\log d\).
Now \(\mathbb E H_{\rm ent}(r)=\log d-qC_0\), whereas
\(\mathbb E H_{\rm ent}(u)=\log d-C-D(p\Vert\pi)\).
Here \(D(p\Vert\pi)\le\log(1+V)\le\sqrt V\), the latter by
differentiation. Since \(C_0\ge C_*\ge .96\log d>4\),
\[
  W_1(\mathcal L(u),\nu_C)\le2L+\sqrt V+
       2(\sqrt V+2\log d\sqrt{\mathbb E T})/C_0
        \le7.1\sqrt{\mathbb E T}+1.5\sqrt V .
\]
This proves the remaining assertions.

## The square root at the join cannot be removed

For fixed \(0<C\le C_*\), erase the output of the symmetric
channel at \(C_*+h\) independently, retaining the output with
probability \(C/(C_*+h)\). This has uniform optimal prior and
capacity \(C\). Its moment deficit is
\[
 \frac C{C_*+h}\big[1+B_d(C_*+h)-M_s(C_*+h)\big]=\Theta(h^2)
\]
by the matching derivative and strictly negative finite second
derivative of the arc at the join. The uniform posterior has
excess mass \(\Theta(h)\), which must move a fixed positive
distance. Thus \(W_1=\Omega(\sqrt A)\) even at uniform prior.
At the join this also precludes an \(O(A)\) estimate for expected
squared distance to the informative types alone.

The constants are deliberately rounded. Run the existing three
scalar checks of the upper arc and then the adjacent posterior.py.
