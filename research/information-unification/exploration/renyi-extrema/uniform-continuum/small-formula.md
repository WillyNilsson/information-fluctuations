# Small argument chart and matching formula

Use the notation of [order four](../uniform-fourth/fourth.tex) with order \(1+t,\ 5/3\le t\le3\). Goal for all \(W=w^2,\ 0\le B=h^2\le W\le1\) prove
\[
  D=0\implies D_B \mathcal E_W-D_W\mathcal E_B>0.
\]
At \(W=0\) the displayed smooth expressions continue through zero.
For an analytic even function of a length \(s\) write its argument as \(x=s^2\). Define
\[
 V_a(x)=\operatorname{sinhc}(a\sqrt{x}/2),\qquad C_a(x)=\cosh(a\sqrt{x}/2),\qquad
 R(x)=C_1(x)/V_1(x)-1=xL(x),
\]
\[
 U(x)=V_{1+t}(x)/V_1(x),\qquad P(x)=(U(x)-V_t(x))/x,\qquad
 A(x)=V_1(x)e^{-R(x)}.
\]
Use continuous limits. For a pair \(J_\pm=J_e\pm k J_o\), compute even and odd parts with multiplication rule \(k^2\).

First form pairs \(R,U,A\) evaluated at \((w\pm h)^2=W+B\pm2wh\) with \(k=wh\). Then \(d=2 R_o\), \(\delta=whd=R((w+h)^2)-R((w-h)^2)\), and
\[
             \mathcal E=e^C=(A_e+B A_o)/A(4W).
\]


Next make the pairs \(F_\pm=(1\pm h d)^2 P(W(1\pm h d)^2)\), \(G_\pm=(1\pm h d)L(W(1\pm h d)^2)\), with \(k=h\). Then the exact normalized derivative is
\[
  D=t[C_t(B) F_o-(t/2)V_t(B) F_e]
      + 2 G_e [C_t(W B d^2) U_o-(td/2)V_t(W B d^2)U_e].
\]
The goal needs positive determinant only at zeros, and \(\partial_W D>0\) at diagonal zeros with \(B=0\) if easy (unneeded if phase theorem invoked). It suffices to check \(D>0\) on the face \(t=5/3\), \(W>0\), if needed for interpolation, but this is optional.

Matching to the separated chart. Put \(r=w+h,z=w-h,\xi=w-\delta,\rho=w+\delta,\tau=h-\delta=a(z)-a(r)\) with \(a(s)=s/(e^s-1)\) as usual and \(b(s)=sL(s^2)\).
Let \(E(s)=e^{-ts/2}U(s^2)=(1-e^{-(1+t)s})/((1+t)(1-e^{-s}))\),
\(F(s)=t e^{-ts/2}(U(s^2)-V_t(s^2))=t(1-e^{-ts})(b(ts)+b(s))/(1+t)\).
Then
\[
   2hW D=e^{t(w+\tau)/2}\left[
    e^{-t\tau} F(\rho)-F(\xi)+(b(\rho)+b(\xi))(E(r)-e^{-t\tau}E(z))
   \right].
\]

