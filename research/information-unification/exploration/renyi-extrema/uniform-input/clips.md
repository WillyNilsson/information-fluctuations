# Bounding the exceptional mass by the ordinary multipliers

Use [the exceptional-row notation](exceptional.md). Let \(0<\sigma<2\), \(s_i=2+x_i\) for ordinary rows \(i>0\). We obtain a mass upper bound
\[
                  p_0 < \sum_{i>0}\frac{2 p_i}{x_i+k}            \tag{1}
\]
in the following three situations. Each assertion needs just the indicated column, with dual contact. None requires varying the masses.

* At an exceptional high (row 0 above one), take \(k=\sqrt{2\sigma}\).
* In a nonpositive column with all ordinary entries weak, use the middle column of the table.
* In **any** nonpositive column, including an ordinary strong high, use the right column of the table.

The left column is a lower bound on \(\sigma\).

| \(\sigma\) at least | All weak | General |
| --- | --- | --- |
| 1 | .55 | |
| 1.1 | .75 | |
| 1.2 | .93 | |
| 1.25 | 1.01 | .12 |
| 1.28125 | 1.06 | .1875 |
| 1.3 | 1.10 | .27 |
| 1.3125 | 1.12 | .3125 |
| 1.375 | 1.20 | .5 |
| 1.4 | 1.25 | .56 |
| 1.5 | 1.40 | .84 |
| 1.6 | 1.53 | 1.09 |
| 1.7 | 1.66 | 1.34 |
| 1.8 | 1.78 | 1.57 |
| 1.85 | 1.83 | 1.68 |
| 1.9 | 1.89 | 1.79 |
| 1.95 | 1.94 | 1.89 |
| 1.98 | 1.97 | 1.95 |

## Proof

Use
\[
 \psi(y)=(1+y/2)\log(1+y)/y-1,
 \qquad \frac{y^2}{3(2+y)^2}\le\psi(y)\le\frac{\log^2(1+y)}{12}
                                                        \tag{2}
\]
for \(-1<y<\infty\) with continuity at zero. The first bound is the second term of the atanh series in \(y/(2+y)\). For the second, put \(w=\tfrac12\log(1+y)\) and use \(w\coth w-1\le w^2/3\), immediate from the series after multiplying by \(\sinh w\) for positive \(w\), then by evenness.

Write the exceptional entry \(1\pm r\) and the ordinary entries \(1\mp y_i\), with \(r>0, y_i\ge0\). The upper signs refer to a high on row 0. Put \(\gamma_i=p_i y_i/(p_0 r)\). Balance gives a probability law. Section 1 of the exceptional-row note gives
\[
           E_\gamma s_i\psi(\mp y_i)=\sigma\psi(\pm r).          \tag{3}
\]
It suffices to show \(E_\gamma[(x_i+k)y_i]<2r\) by the reciprocal Jensen inequality, dropping possible zero \(y_i\) from the sum in (1).

At a high on row 0, (2) and (3) give \(E_\gamma y_i\le\sqrt{\sigma/2}\log(1+r)\), since \(s_i\ge2\). Also \(x_i y_i<\lambda=2r-\sigma\log(1+r)\) on all positive \(y_i\). This proves the claimed bound directly.

Now let \(\lambda=-c\le0\), \(v=-\log(1-r)\), and define \(T>1\) by \(\varphi(T)=q=\varphi(\sigma/2)\). We have \(0\le c=2r-\sigma v\le 2q\). In the weak case, \(1+y_i\le T\) by evaluating \(c\ge 2\varphi(1+y_i)\) on that branch. At a strong high \(s_i/2<T\) by Section 2 of the exceptional-row note. Thus \(1+y_i\le T^2\), since \(s_i\ge 2y_i/\log(1+y_i)\ge2\sqrt{1+y_i}\).

Take \(b=T\) in the all-weak case, \(b=T^2\) in general. By (2) we have
\[
 s_i\psi(y_i)\ge\frac{2T y_i^2}{3(1+b)^2}.
\]
In the weak case use \(s_i\ge2(1+y_i)\) and monotonicity of \((1+y)/(2+y)^2\). In general use the square root lower bound on \(s_i\) and monotonicity of \(\sqrt{1+y}/(2+y)^2\). Thus \(E_\gamma y_i^2\le\eta^2 v^2\), where \(\eta^2=\sigma(1+b)^2/(8T)\). The price relation and \(\log(1+y)\ge 2y/(2+y)\) give
\[
 x_i y_i\le c+(c/2)y_i+y_i^2.
\]
Consequently it suffices to take
\[
                    k < \sigma/\eta -q -\eta v.                \tag{4}
\]

An upper bound on \(v\) is the positive root of \(2(1-e^{-v})=\sigma v\). In the all-weak case we improve this to \(v\le2\operatorname{atanh}((T-1)/\sqrt{2\sigma})\) on the indicated range. Indeed \(s_i\psi(y_i)=(2y_i+c)\psi(y_i)/\log(1+y_i)\), increasing in \(y_i\) because \(\coth w-1/w\) increases. At \(y_i=T-1, c=2q\) its value is
\(
 2T\psi(T-1)\le T\log^2(T)/6\le(T-1)^2/6
\)
by (2) and \(\sinh w\ge w\). Now (2), (3) give the bound using \(r/(2-r)=\tanh(v/2)\).

For either upper bound on \(v\), (4) need only be tested at each lower endpoint of the table. Both bounds decrease with \(\sigma\), and so do \(q\) and \(N=\eta/\sqrt{\sigma}\). Therefore \(\sqrt{\sigma}(1/N-Nv)-q\) with either upper bound inserted increases wherever it is positive.

Run [clips.py](clips.py) with Python 3 to verify the table. It encloses logarithms by [the same rational series](low-check.py), checks proposals for \(T\) and both upper bounds on \(v\), and verifies (4) by squaring with positive sign. Root and square root proposals rely only on rational sign checks. All 17 rows passed.
