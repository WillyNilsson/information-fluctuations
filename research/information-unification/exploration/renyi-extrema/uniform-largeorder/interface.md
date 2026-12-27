# Independent checks on the contact location and the middle-order coordinates

This note supplies two calculus steps for the companion middle-order comparison. Notation follows [lower.md](lower.md) except for the capital functions explicitly defined here.

## The contact moves monotonically

Take orders \(1+t_2>1+t_1\) with \(t_1>2\), and write \(F_j(z)=1-z^{1+t_j}-(1-z)^{1+t_j}\). On \(0<z<1/2\) the ratio \(F_2/F_1\) decreases strictly. Indeed \(F'_j\) is a positive constant times the integral of \(y^{t_j-1}\) from \(z\) to \(1-z\). Pair \(y\) with \(1-y\). Parametrize the two points in a pair as \(e^{\pm u}/(2\cosh u)\) and put \(n_j=t_j-1>1\). The derivative with respect to \(u\) of the logarithm of the ratio of the two pair sums is
\[
 n_2[\tanh(n_2u)-\tanh u]-n_1[\tanh(n_1u)-\tanh u]>0\qquad(u>0).
\]
Thus as \(z\) increases, shrinking that symmetric interval removes the largest ratios, so \(F'_2/F'_1\) strictly decreases. Integrating once from zero proves the same for \(F_2/F_1\) and gives \((F_2/F_1)'<0\).

On the order range above the erasure cutoff the individual ratios \(F_j/H\) have a unique interior maximum. At the maximum of \(F_1/H\) the derivative of \(F_2/H=(F_2/F_1)(F_1/H)\) is strictly negative. Consequently the maximizing \(z_*\) decreases strictly with \(t\), and \(1-2z_*\) increases strictly. This justifies enclosing the contact location on an order interval by the respective endpoint enclosures. Extend \(1-2z_*\) by zero at the erasure cutoff.

## Tilting by a centered posterior

Let \(p=(1-m)/2,\ q=(1+m)/2\), posterior \(X=(1+s)/2\), and
\[
    v=\frac{s+m}{1+sm},\quad w=mv,\quad U=1-w,\quad
    P=\frac{1+v}2,\quad Q=\frac{1-v}2 .
\]
Then the two likelihood ratios are \(r_+=2P/U,\ r_-=2Q/U\). Put
\[
 \mathcal F=P^{t+1}+Q^{t+1},\quad
 \mathcal G=\frac{P^{t+1}-Q^{t+1}}v,\quad
 \mathcal W=\frac{P\log P-Q\log Q}v,\qquad
 \mathcal H=-P\log P-Q\log Q .
\]
Take continuous values at zero. These functions are even in \(v\). The three conditional quantities
\[
 \mathcal M=2^{-t}[p r_+^{t+1}+q r_-^{t+1}],\quad
 c=p\varphi(r_+)+q\varphi(r_-),\quad
 g=\varphi(r_+)-\varphi(r_-)
\]
satisfy
\[
 U\mathcal M=(\mathcal F-w\mathcal G)U^{-t},\qquad
 Uc=L-\mathcal H-w[L+\mathcal W]-U\log U,\qquad
 Ug=2v[\mathcal W+L-1-\log U].
\]
The two zero-mean terms under the output law are \(g\) and \(w/U=m(s+m)/(1-m^2)\). The latter normalization matters if the linear coefficient is fixed independently of \(m\).

Write \(u=1-2z_*,\ a=F(z_*)/H(z_*)\) as in the main estimate and put
\[
 K=\frac{t-1-t\mathcal F(u)+\mathcal G(u)}{\mathcal W(u)},\qquad
 A=(K-a)/2,\qquad B=t-a-2A(1-L).
\]
Direct substitution gives the exact identity
\[
 U[\mathcal M-ac-(1-aL)+mAg-Bw/U]
        =P_0+wR+w^2Q_0 ,
\]
where
\[
 P_0=\mathcal F+a\mathcal H-1,\qquad
 R=t\mathcal F-\mathcal G-(t-1)+K\mathcal W ,
\]
\[
 w^2Q_0=
   (\mathcal F-w\mathcal G)(1-w)^{-t}-\mathcal F-w(t\mathcal F-\mathcal G)
   +a[(1-w)\log(1-w)+w]-(K-a)w\log(1-w).
\]
Thus nonnegativity on the right pointwise proves the supporting line for every prior by dividing by \(U\) before taking expectations. Both \(P_0\) and \(R\) vanish at \(v=u\) and at \(v=1\). At the former \(P_0\) is stationary in \(v^2\), by tangency.

For \(|w|\le b<1\) the second derivative in \(w\) of the power term is
\[
  \frac{t[(t+1)\mathcal F-(2+(t-1)w)\mathcal G]}{(1-w)^{t+2}} .
\]
A lower bound for its Taylor remainder divided by \(w^2\) is the lesser of zero and the expression at \(w=b\) divided by two. This follows by separate monotonicity of the bracket and the denominator when the bracket is negative. The other two terms give the lower bound \(a/[2(1+b)]+(K-a)(1-b/2)\) when \(K\ge a>0\). Use the second derivative of \((1-w)\log(1-w)+w\) and \(-\log(1-w)/w\ge1-b/2\).
