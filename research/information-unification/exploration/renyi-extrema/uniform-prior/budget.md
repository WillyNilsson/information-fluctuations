# A uniform row budget from dimension 74

Let \(d\ge74,\ 0< l\le 1/(d(d-1))\).
Use \(v=1-(d-1)l,\ b=v-l,\ T=\log(v/l),\
\lambda=2b/T,\ \delta=-\log v+(d-1)lT\) and
\(\theta=dl+\lambda\log v\) as in the
[high-capacity proof](../uniform-highcap/highcap.tex).
Set
\[
 S=\delta+\theta/\lambda=(d-1)l T+\frac{dlT}{2b},\qquad
 H(a)=\frac{a-(1-a^2)\log(1+a)}{a^2},
\]
with \(H(0)=1/2,\ H(-1)=-1\).

**Lemma.** For \(0\le x=dp_i\le e^\delta\), put \(a=x-1\).
At an absent row use \(D_i=1\). Otherwise put \(w=-\log x\)
and use the conditional posterior error \(D_i=\mathbb E_i(1-u_i)\)
of the [full-curve proof](../uniform-highcap/transition.tex). Then
\[
                  H(a)-S+D_i/\lambda\ \ge\ 3/8 .                 \tag{1}
\]
If one only assumes \(D_i\ge0\) and the original row inequality
\[
        \delta+w\le D_i(1+\log d+w-\log D_i)
                   \qquad(0<x<1),                              \tag{2}
\]
the same conclusion holds with **.324** on the right, already
enough for a .32 budget.

The proofs share a monotonicity reduction to \(d=74\) and its
right endpoint \(l=1/(74\cdot73)\). The last comparison is a
short power-series argument with rational coefficients. To verify
the elementary constants run `python3 -B budget.py`.
The script checks exact rational bounds without sampling \(d,l,x\).

## The row estimate

For the improved bound use the row identities
\[
  \mathbb E_i[-\log u_i]=\delta+w,\qquad
  \mathbb E_i(1/u_i)\le d/x .
\]
They hold at every active row, including \(x\ge1\). In fact
\(u_i>0\) almost surely conditional on \(X=i\). The function
\[
              f(y)=\frac{y\log y}{y-1}
                   =\int_0^1\frac{y}{1+t(y-1)}\,dt
\]
is increasing and concave on \(y\ge1\). Apply Jensen to
\(1/u_i\) under weights \((1-u_i)/D_i\) to obtain
\[
     \delta+w\le D_i f((d/x-1)/D_i).                            \tag{3}
\]
At \(D_i=0\) take the continuous limit. For \(D_i\le .36\)
the argument is at least 177, since \(e^\delta<1.14\) below.
Thus \(\log y/(y-1)<.03\), and (3) implies
\[
       \delta+w\le D_i(.03+\log d+w-\log D_i).                  \tag{4}
\]
This change from 1 to .03 in (2) is the reason for the stronger
constant. Use the pairs
\[
        (\kappa,c)=(.324,1)\quad\text{or}\quad(3/8,.03),
\]
where \(c\) is the additive constant inside the parentheses.

## Parameter bounds

For \(x>0\),
\[
 H'(a)=2\int_0^1 \frac{t^2}{1+at}\,dt,\qquad
 H(e^{-w}-1)\ \ge\ \tfrac12-\tfrac23w .                        \tag{5}
\]
Indeed \(e^{-w}H'(e^{-w}-1)\) is at most \(2/3\) for \(w\ge0\)
and at least \(2/3\) on the other side. Integrate from zero.
Also \(H\ge-1\), and \(H\ge1/2\) at \(x\ge1\).

Write \(l_*=1/(d(d-1)),\ n=d-1,\ t=\log n\). At \(l_*\),
\[
 \lambda_*=(1-1/n)/t,\qquad
 S_*=\frac{2t}{n+1}+\frac{t}{n-1},\qquad
 \delta_*=\log(1+1/n)+\frac{2t}{n+1}.                           \tag{6}
\]
All three decrease with \(n\ge73\). They increase in \(l\) up
to this endpoint. For \(\delta\) use \(\delta'=(d-1)T\).
For \(\lambda\) use \(b>d l v T\), since
\(d l T\le 2\log d/(d-1)<.12\) by monotonicity of
\(l\log(1/l)\) and \(b\ge72/73\).
For \(S\), write \(r=d/(d-1)\). Then
\[
 \frac{\lambda S'}{\delta'}
   =\frac{2b+r/b}{T}-\frac{2b+r}{vT^2}
   \ge\frac{3}{T}\left(1-\frac{74}{73T}\right)>0.              \tag{7}
\]
Here \(T'=-1/(vl)\) and \(2b+r/b\ge3\), since the minimum
is at \(b=(d-2)/(d-1)\).

In particular \(\lambda<.23,\ S<.17555,\ \delta<.13\),
and \(\delta_*(74)>.1295\), using \(4.29<\log73<4.2905\).
For the lower bound on \(\delta_*(74)\) use
\(\log(1+1/73)\ge 1/73-1/(2\cdot73^2)\).
The absent row satisfies (1) directly. For the weaker constant,
\(x\ge1\) is already settled by (5).

## Monotonicity of the trial error

Fix \(w\ge-.13\) and put
\[
     K=\kappa+S-H(e^{-w}-1),\qquad D=\lambda K .
\]
Only \(K>0\) matters. Then \(D<.36\) and
\[
 D\le .23(.051+2w/3)\le(23/150)e^w.
\]
We will show
\[
   F=D(c+\log d+w-\log D)-\delta-w<0 .                          \tag{8}
\]
This suffices since the right side of the row inequality increases
in its error variable through \(D\). Its derivative at \(D\) is
\[
        J=c+\log d+w-\log D-1>\log d+.8,
\]
by \(\log(150/23)>1.8\).

First hold \(d\) fixed. We have
\(F_l=(\lambda'K+\lambda S')J-\delta'>0\).
Here is a split that works even as \(l\downarrow0\). Put
\(\eta=(d-1)l,\ K_0=2\eta T^2\). For \(0<K\le K_0\) we have
\(D\le4\eta T\), so
\[
 J\ge T-\log(4T)-1.10>.4T
\]
by \(\log(d/\eta)\ge T\) and \(T>8\). Hence
\((\lambda S'/\delta')J>1\) by (7), which gives
\(\lambda S'/\delta'>2.5/T\). If \(K>K_0\), the product \(KJ\)
increases in \(K\) up to the trial value since \(J-1>0\).
Thus it suffices to use the other derivative term, with
\[
 \frac{\lambda' K_0}{\delta'}
       =\frac4T\left(\frac bv-dl T\right)>\frac3T
 \quad\text{and}\quad J\big|_{K=K_0}>.4T.
\]
This proves the worst case is \(l=l_*\). During this change \(K\)
remains positive.

At \(l_*\) differentiate in \(t=\log n\) using (6).
A dot denotes this derivative. Then
\[
 \dot F=D\left[\frac{n}{n+1}
                   -\left(\frac1t-\frac1{n-1}\right)J\right]
              +\lambda_*\dot S_* J-\dot\delta_*<0 .
\]
Indeed
\((1/t-1/(n-1))(t+.8)>1\) by \(.8(n-1)>t(t+.8)\),
and \(\lambda_*(t+.8)>1\). Both elementary inequalities
hold at \(n=73\) and persist by differentiation.
Also \(\dot S_*<\dot\delta_*<0\), since
\[
   \dot S_*-\dot\delta_*=
         \frac1{n+1}-\frac{tn/(n-1)-1}{n-1}<0.
\]
Moving down to \(d=74\) increases \(K\) and \(F\).
This proves the claimed reduction over the entire unbounded range.

## The one endpoint

Use the tangent
\(-D\log D\le q-D(1+\log q)\). The following rows satisfy
\[
  U\ge\kappa+S_*(74),\qquad B>c-1+\log(74/q),\qquad
  C_0\le\delta_*(74)-q .
\]

| \(\kappa\) | Range | \(q\) | \(U\) | \(B\) | \(C_0\) |
| --- | --- | ---: | ---: | ---: | ---: |
| .324 | \(w>0\) | .1 | .5 | 6.61 | .029 |
| \(3/8\) | \(w\ge0\) | .048 | .551 | 6.38 | .0815 |
| \(3/8\) | \(-.13\le w\le0\) | .04 | .551 | 6.56 | .0895 |

Since the trial has \(K>0\), it suffices to show
\[
    w+C_0-.23\,[U-H(e^{-w}-1)](w+B)>0 .                        \tag{9}
\]
On the negative interval replace \(H\) by (5).
The resulting concave quadratic is positive at both ends.

For positive \(w\) multiply the left side in (9) by
\((e^w-1)^2\). The identity
\[
 (e^w-1)^2 H(e^{-w}-1)=(2e^w-1)w-e^{2w}+e^w
\]
gives the resulting expression
\[
   (A_1w+A_0)e^{2w}+(B_2 w^2+B_1 w+B_0)e^w
                      +w+C_0-.23(w+B)(w+U),
\]
\[
 \begin{split}
 A_1&=1-.23(1+U),& A_0&=C_0-.23 B(1+U),\\
 B_2&=.46,& B_1&=-2+.23(1+2U+2B),\\
 B_0&=-2C_0+.23 B(1+2U).
 \end{split}
\]
The constant and linear coefficients vanish. For \(j\ge2\)
the coefficient times \(j!\) is
\[
 2^{j-1}(jA_1+2A_0)+j(j-1)B_2+j B_1+B_0-.46\,\mathbf1_{j=2}.
\]
It is positive from \(j=7\) since
\(A_1,7A_1+2A_0,B_2,B_1,B_0\) are all positive.

For the first row the coefficients for \(j=2,\ldots,6\)
multiplied by \(j!\) are
\(.058,.0928,-.5582,.0392,7.4534\).
After division by \(w^2\) a lower bound is
\(.029-.024w^2+.010 w^4>0\).
For the second row, after division by \(w^2\), the lower bound is
\[
                   .0066-.0172w^2+.0115w^4 .
\]
Both lower bounds are positive by their negative discriminants in \(w^2\).
At \(w=0\) the positive constant is also a lower bound on
the continuous expression in (9). This establishes (8)
and finishes both proofs.

## Linking to the posterior inequality

The exact identity in the question follows from
\(1/x_i=1-a_i+a_i^2/x_i\) on active rows, and
\(\mathbb E b(u_i)=p_iD_i\). Including absent rows by the same
conventions gives
\[
\begin{split}
 D_{\rm tot}-D_*={}&d\,\mathbb E\sum_i(1-a_i)(g(u_i)-m)\\
 &+\sum_i a_i^2\{\lambda[H(a_i)-S]+D_i\},
\end{split}
\]
where \(D_{\rm tot}=d-M,\ D_*=d-M_s\).
Indeed the missing row contributes one to \(D_{\rm tot}\) via
\(a_i^2D_i=1\) and its posterior is identically zero. The expression
\((1-a_i^2)\log x_i\) tends to zero there. This is a rowwise budget,
independent of how the weighted posterior remainder is controlled.
