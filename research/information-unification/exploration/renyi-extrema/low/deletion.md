# A scalar inequality for deleting a column

Let \(\varphi(r)=r\log r-r+1\), with \(0\log0=0\), and \(h(r)=(r-1)^2-2\varphi(r)\). All finite decimals below are exact rationals.

**Claim.** Suppose
\[
 0<x\le1.73,\qquad 0<z\le\min(1,x),\qquad 0<\lambda\le x^2/3,
 \qquad \varphi(1+x)-\varphi(1-z)\le .009x^3.
\]
Then
\[
 h(1-z)+(z+.54\lambda)\frac{h(1+x)}x<-.002x^4 .
\]
In particular this holds with a cost difference between zero and \(.007x^3\). The coefficient .54 may be replaced by any smaller value, including \(I/p_0\le.54\) for \(p_0>0\), since \(h(1+x)>0\).

## Proof

Set
\[
 a=.35+.027x^2,\qquad r=\frac1{1+ax},\qquad q=xr,\qquad
 C=\frac{1-r^2}{x}=a(r+r^2).
\]
The explicit lower comparison \(q\) will allow us to eliminate \(z\). To keep strict margins as \(x\) approaches zero, define
\[
 \begin{aligned}
 P(x)&=\frac{h(1+x)}{x^3}=2\int_0^1\frac{t(1-t)}{1+xt}\,dt,&
 Q(x)&=\frac{1/3-P(x)}x=2\int_0^1\frac{t^2(1-t)}{1+xt}\,dt,\\
 N(y)&=-\frac{h(1-y)}{y^3}=2\int_0^1\frac{t(1-t)}{1-yt}\,dt,&
 R(y)&=\frac{N(y)-1/3}{y}=2\int_0^1\frac{t^2(1-t)}{1-yt}\,dt .
 \end{aligned}
\]
These follow by integrating \(\varphi''(u)=1/u\) twice from one. The integrals define the functions at zero, with \(P(0)=N(0)=1/3\) and \(Q(0)=R(0)=1/6\). They are positive. As their arguments increase, \(P,Q\) decrease and \(N,R\) increase. Also \(r\) decreases and \(q\) increases since \(q'=r^2(1-.054x^3)>0\). We have \(q(1.73)<1\).

Write \(P,Q\) at \(x\) and \(N,R\) at \(q\). The rational check below shows that throughout the interval
\[
 \frac{C-P-r^3 N}{2}>.009,\qquad
 r^2-P>.14,\qquad
 r^3(Q+rR)-(rC+.18)P>.002. \tag{1}
\]
The first left side equals \((\varphi(1+x)-\varphi(1-q))/x^3\). The hypothesis and strict increase of \(\varphi(1-z)\) in \(z\) imply \(z>q\).

Since \(.54\lambda\le.18x^2\), the quantity to be bounded is at most \(F(z)=h(1-z)+(z+.18x^2)x^2 P\). On \(q\le z<1\) the second inequality gives
\[
 F'(z)=2(z+\log(1-z))+x^2 P
 \le -z^2+x^2 P\le -x^2(r^2-P)<0.
\]
The endpoint \(z=1\) follows by continuity. Finally \(N-P=x(Q+rR)\), so
\[
 F(q)=x^3\big[(r+.18x)P-r^3N\big]
     =-x^4\big[r^3(Q+rR)-(rC+.18)P\big]<-.002x^4
\]
by the third inequality. This proves the claim.

## Rational verification of (1)

The standalone script [deletion.py](deletion.py) divides \([0,1.73]\) into 100 closed intervals of equal length. On each \([u,v]\), put \(r_-=r(v)\), \(r_+=r(u)\), \(C_-=a(u)(r_-+r_-^2)\), \(C_+=a(v)(r_++r_+^2)\). By monotonicity we may use the three lower bounds
\[
 \begin{aligned}
 &\tfrac12\big[C_- -P(u)-r_+^3N(q(v))\big]-.007,\\
 &r_-^2-P(u),\\
 &r_-^3\big[Q(v)+r_-R(q(u))\big]-(r_+ C_++ .18)P(u).
 \end{aligned}
\]
The first line subtracts the original cost allowance, so a lower bound greater than .002 proves the first inequality in (1). All endpoint calculations use fractions. For a logarithm, write the argument as \(2^k b\) with \(1\le b\le2\). For \(w=(b-1)/(b+1)\), use
\[
 0\le\log b-2\sum_{j=0}^{29}\frac{w^{2j+1}}{2j+1}
    \le\frac{2w^{61}}{61(1-w^2)}.
\]
The same bounds at two are multiplied by \(k\) with the endpoints exchanged for negative \(k\). The program uses upper bounds for \(P,N\) and lower bounds for \(Q,R\), including the exact values at zero.

Run **python3 -B deletion.py** from this directory. The floors of the three minimum certified lower bounds, in units of \(10^{-10}\), are respectively \(22\,983\,482\), \(1\,402\,934\,599\), and \(21\,731\,096\). Thus the comparisons with \(.002,.14,.002\) are strict.
