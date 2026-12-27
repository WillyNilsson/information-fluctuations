# An explicit wider interval in every dimension

Use [the high-capacity theorem](highcap.tex) for notation. This note
improves its sufficient condition without a large-dimension qualifier.
The [full-curve argument](transition.tex) goes farther for all sufficiently
large input alphabets. Neither extension requires the other.

**Claim.** With \(d\ge3,\ 0<l<1/d\), it suffices to assume
\[
             L=\log(1/l)\ge8,\qquad d^2 l\le 1/64.               \tag{W1}
\]
The sharp moment and equality cases are the same as in the
high-capacity theorem. In the input-bounded case, padding missing
input masses by zero,
\[
       M_s-M\ \ge\ \frac{\lambda}{100}\sum_i(dp_i-1)^2,\qquad
       M_s=d[v^2+(d-1)l^2].                                     \tag{W2}
\]
One should keep the larger penalty from the original argument when
its hypotheses hold.

For \(d\ge5\), this covers at least
\[
       \log d-\frac{\log d}{32d}\le C\le\log d .
\]
Indeed \(l_0=\min(e^{-8},1/(64d^2))\) is admissible and \(\delta\)
increases in \(l\). At the second boundary
\((d-1)l_0 L\ge(\log d)/(32d)\) by
\((d-1)\log 64\ge 2\log d\). At the first boundary the comparison
is \(8(d-1)e^{-8}\ge\log d/(32d)\), valid from \(d=5\)
by the check at 5 and monotonicity of the two sides. Condition (W1)
includes the original interval for every \(d\), including 3 and 4.

## Controlling unusually small masses

Use \(u_i=P(X=i\mid Y)\), \(x_i=dp_i,\ a_i=x_i-1,\ S=\sum a_i^2\),
\(v=1-(d-1)l,\ \eta=1-v,\ \lambda=2(v-l)/\log(v/l)\) and
\(\delta=h(v)+(d-1)h(l)\), with \(h(t)=-t\log t,\ b(t)=t(1-t)\).
Write \(P=e^\delta-1\). As in the original proof
\(x_i\le1+P\). The estimates below follow from (W1).
\[
\begin{gathered}
 dl\le e^{-L/2}/8,\quad \log d\le L/2-\log 8,\qquad
 1.99/L\le\lambda\le2/L,\\
 P\le1.03\,dl(L+1)<.022,\qquad
 dP\le.0182 L,\qquad P/\lambda\le.086,\\
 R=e^{.027 L},\qquad Rdl/\lambda<.0115 .                       \tag{W3}
\end{gathered}
\]
For the lower bound on \(\lambda\) use \(v-l=1-dl\). For the
upper bound use \(-\log v\le\eta/v\le dl L\).
For \(P\) use \(\delta\le dl(L+1)\) and
\(e^\delta-1\le\delta/(1-\delta)\).
All upper bounds with a decaying exponential here take their largest
values at \(L=8\).

Assume \(D=d-M\le d-M_s+\lambda S/100\).
Since the positive and negative deviations have equal totals at most
\(dP\), \(S\le(1+P)dP\). Thus
\[
 D\le2d^2l+\lambda S/100<.032.
\]
Every row is active since \(M\) cannot exceed the active row count.
Put \(D_i=\mathbb E_i(1-u_i)\) where \(\mathbb E_i\) is expectation
given input \(i\). We have \(D=\sum D_i\). Whenever \(x_i<1\), put
\(w=-\log x_i>0\). The row identity gives
\[
 w+\delta=\mathbb E_i\log(1/u_i)
             \le D_i(1+\log d+w-\log D_i).
\]
To see this use \(u_i\log(1/u_i)\le1-u_i\) and apply Jensen to the
remaining term with weights \((1-u_i)/D_i\), observing that
\(\mathbb E_i(1/u_i)\le1/p_i\). The right side increases in \(D_i\).
Consequently
\[
 w\le\frac{.032}{.968}(1+\log d-\log .032)\le .027L,\qquad
                    B_i:=1/x_i\le R .                         \tag{W4}
\]
This is the step that allows \(dP\) to grow with \(L\).

## A modified entropy weight

Put
\[
 \alpha=3/5,\quad \mu=2\alpha-1=1/5,\quad r_i=B_i-1,\quad
 H_i=1+\alpha r_i,\quad \theta=dl+\lambda\log v,\quad
 \theta_f=(1-\alpha)(d-2)l+\alpha\theta.
\]
Both \(\theta,\theta_f\) lie in \([0,dl]\) by (W3).
Use
\[
 g(t)=b(t)-\lambda h(t)-\theta t,\qquad
 f(t)=b(t)-\alpha\lambda h(t)-\theta_f t,\qquad
 g_i(t)=g(t)+r_i f(t).
\]
Thus \(g_i\) has collision coefficient \(B_i\) and entropy
coefficient \(-\lambda H_i\). Since
\(f=\alpha g+(1-\alpha)[b-(d-2)l t]\), one has
\[
 g(v)=g(l)=m=-vl,\qquad f(v)=f(l)=m_f=-\mu vl.
\]
The derivatives of \(g\) at the two points agree. Write
\[
 f'(l)=-A,\quad f'(v)=-B,\qquad
 A=\mu v+l-\alpha\lambda,\quad B=v+\mu l-\alpha\lambda.
\]
Equation (W3) gives \(0<A<\mu,\ 0<B<1\).
We prove
\[
 \mathbb E\sum_i g_i(u_i)\ \ge\
       dm+m_f\sum_i r_i-.073\,(\lambda/d)S .                   \tag{W5}
\]

### Away from a vertex

Let \(j\) maximize \(u_i\) and \(\epsilon=1-u_j\).
Suppose \(\epsilon\ge\epsilon_0:=\lambda/(19R)\).
One has
\[
   -dl-\alpha\lambda e^{-1-2L/3}\le f(t)\le b(t)
          \quad(0\le t\le1).
\]
For \(t\le1/5\) minimize \(.8t+\alpha\lambda t\log t\) on
the nonnegative ray. For \(t\ge1/5\) use
\(h(t)\le1-t\) and \(\alpha\lambda\le.15\).
The negative \(r_i\) have magnitude at most \(P\) and the
positive \(r_i\) sum to at most \(RdP\). Hence
\[
 \sum g_i(u_i)-dm
 \ge \epsilon F(\epsilon)
   -RdP(dl+\alpha\lambda e^{-1-2L/3}),\qquad
 F(z)=(1-P)\max(1,2(1-z))-\lambda[1+\log(d/z)].
\]
Here \(-\theta-dm\ge0\), and we used
\(\sum b(u_i)\ge\epsilon\max(1,2(1-\epsilon))\) and
\(\sum h(u_i)\le\epsilon[1+\log(d/\epsilon)]\).

For \(z\ge1/2\),
\(F(z)/\lambda\ge\log8-1-\log2-.086>.24\).
On the lower interval \(F\) is concave, and
\[
 F(\epsilon_0)/\lambda\ge .473L+\log8-1-.172-2/19
                         -\log(19L/1.99)>.24 .
\]
The last expression increases from \(L=8\). Also
\[
 \frac{R^2dP}{\lambda^2}(dl+\alpha\lambda e^{-1-2L/3})
 \le .0182 L e^{.054L}
 \left[\frac{L^2 e^{-L/2}}{8(1.99)^2}
       +\frac{\alpha L e^{-1-2L/3}}{1.99}\right]<.010<.24/19 .
\]
Both terms decrease from 8. This proves strict positivity above
\(dm\), which suffices since
\(\sum r_i=\sum a_i^2/x_i\ge0\) and \(m_f<0\).

### Near a vertex

Now take \(\epsilon\le\epsilon_0\). Put \(w_j=v,\ w_i=l\)
otherwise, \(\Delta_i=u_i-w_i\) and
\(J_i=u_i\log(u_i/w_i)-u_i+w_i\).
The exact remainder after the linear term in \(g_i\) is
\(\lambda H_iJ_i-B_i\Delta_i^2\).
Use \(\Delta_i^2\le2\max(u_i,w_i)J_i\) and Cauchy on
\(\Delta_j=-\sum_{i\ne j}\Delta_i\) as in the original proof.
Since \(l\le\eta\le\epsilon_0\),
\[
 \sum_i B_i\Delta_i^2\le R(4\epsilon_0+2\eta)\sum_{i\ne j}J_i .
\]
The coefficient is below \(\lambda(1-\alpha P)/4\) by (W3)
and \(H_i\ge1-\alpha P\).
Writing \(Q_i=3\lambda H_i/4\), the retained estimate is
\[
 \sum g_i(u_i)-dm-m_f\sum r_i\ge
    \sum_{i\ne j}\{Q_i J_i+(B r_j-A r_i)\Delta_i\}.             \tag{W6}
\]

Set \(z_i=A r_i/Q_i,\ y_i=-B r_j/Q_i\) and
\(\Psi(z)=e^z-1-z\). Minimizing each summand in (W6) over
\(u_i\ge0\) gives \(-lQ_i\Psi(z_i+y_i)\). With \(z_+=\max(z,0)\),
\[
 \Psi(z+y)=e^y\Psi(z)+\Psi(y)+z(e^y-1)
   \le \tfrac12e^{y_+}\big[3z^2 e^{z_+}+\tfrac32 y^2\big].
\]
This follows from Taylor's formula and
\(2|zy|\le2z^2+y^2/2\). The distinct one-sided exponents matter.
In particular \(e^{(y_i)_+}<1.125\) by
\(P/\lambda\le.086\) and \(H_i\ge1-\alpha P\).
Since \(r_i/H_i\le1/\alpha\), one has
\[
       e^{(z_i)_+}\le T(L),\qquad
       T(L)=
       \begin{cases}
           1.36 & 8\le L\le10,\\
           e^{.224L} & L>10 .
       \end{cases}
\]
The first bound uses \(dP\le.182\) in this range, hence
\((r_i)_+\le.182/.818\) and \(H_i\ge1\) for \(r_i\ge0\).

Use \(r_i^2/H_i\le R a_i^2/\alpha\).
The probability of this case with high index \(j\) is at most
\(p_j/(1-\epsilon_0)\), and \(\sum_j x_jr_j^2\le RS\).
Thus the expected loss in (W6), divided by \((\lambda/d)S\)
when \(S>0\), is at most
\[
 \frac{1.125\,dl R}{1.5\lambda^2}
 \left[\frac{3\mu^2 T(L)}{\alpha}
 +\frac{1.5}{(1-\alpha P)(1-\epsilon_0)}\right]
 \le\frac{.75 L^2e^{-.473L}}{8(1.99)^2}
        [.2T(L)+1.56]<.073 .
\]
The right side decreases on the two separate ranges.
Test 8 and the right limit at 10. This proves (W5).
For \(S=0\) the linear terms in (W6) vanish and equality
requires all \(J_i=0\) for \(i\ne j\), hence \(u=w\).

## The prior penalty

By the mean and row identities,
\[
 \begin{split}
 \frac Dd
 &=\mathbb E\sum_i g_i(u_i)+\theta+
    \lambda\delta-\frac{\lambda}{d}\sum_i F(x_i),\\
 F(x)&=[(1-\alpha)x+\alpha]\log x .
 \end{split}
\]
Indeed \(\sum p_i r_i=0\) and
\(x_i H_i=(1-\alpha)x_i+\alpha\).
As \(x\le1.022\),
\[
 F''(x)=\frac{(1-\alpha)x-\alpha}{x^2}<-.182.
\]
Thus \(\sum F(x_i)\le-.091 S\) by Taylor and
\(\sum a_i=0\). Using (W5), \(\sum r_i\le RS\),
\(dm+\theta+\lambda\delta=(d-M_s)/d\) and (W3),
\[
 D-(d-M_s)\ge\lambda S[.091-.073-\mu\,dlR/\lambda]
                         >.01\lambda S
   \qquad(S>0).
\]
This contradicts the contender assumption if the prior is unequal.
At a uniform prior the strict far comparison and equality cases in
(W6) force the symmetric posterior columns exactly. Their mean fixes
each group's probability at \(1/d\). The output-only extension and
the endpoint \(C=\log d\) follow as in the original proof.

The elementary constants can be checked with `python3 -B window.py`.
The comparisons use rational arithmetic and exponential Taylor bounds.
This is a written proof with no search over channels.
