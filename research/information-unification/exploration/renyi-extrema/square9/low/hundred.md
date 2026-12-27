# An explicit near-full line for $\log(d-2)\ge100$

This proof strengthens the starting dimension in [thousand.md](thousand.md). It uses the notation of [near-full.md](near-full.md), especially its posterior inequality (7), but recalculates the numerical bounds. Its only interval computation beyond the cited inputs is [hundred.cpp](hundred.cpp). These are written arguments with directed arithmetic, outside Lean.

**Theorem.** For $k=d-2,\ L=\log k\ge100,\ B=(k-1/k)/L$, and
$$0<C\le L(1-2e^{-.30L}),$$
the unrestricted optimum of the square-channel moment under a capacity-achieving prior equals $1+BC$. The optimizer is the permutation channel with independent erasure described in [transfer.md](transfer.md), up to relabeling, duplicate rows and inactive inputs. This includes the range through $L-.25$.

## 1. Normalization and deletion

The range through $3L/19$ is [sixth.md](sixth.md). As in Section 1 of near-full.md, take a contender beyond that interval reaching the line and write $a_j=q_j/C$, $r_j$ for likelihoods under the optimal input law, $E r_j=1$, $\sum_j a_j\phi(r_j)=1$ on every active input, and $\phi(t)=t\log t-t+1$. Pad unused outputs with zero scale and likelihood one. Use
$$
 x_j=La_j,\quad z_j=kx_j,\quad w_j=x_j r_j,\quad Y_j=E[r_j w_j],\qquad
 \langle f\rangle_I=k^{-1}\sum_{j\in I}f_j .
$$
Each $Y_j\le L/C\le19/3$ and $\sum Y_j\ge L/C+k-1/k$. Select $n=k+1$ columns by deleting any pair at the shift $h_*(L)=e^{L/2}/(2L^{3/2})$ from [root-shift.md](root-shift.md). Each selected maximum $H_j$ satisfies $u_j=\log H_j-1>.45L$, by $e^{.05L}>2e\sqrt L/.45$. The second deletion with $m=\lceil L^2\rceil$ gives a regular set $J$ of $n-m$ selected columns, as in near-full.md. Indeed $(1-2/L^2)(1-1/(L-.001))\ge\beta=1-1.03/L$ and $L'=\log(k+2-m)>L-.001$. The $m$ omitted selected columns have total $x_j$ below $m e^{-1-.45L}/.45<e^{-.31L}$.

Write $p_j=\min(1,u_j/L)$ for numerical weights unrelated to the prior. As in (3)–(4) there, we have on $J$
$$
 \beta\le Y_j\le x_j H_j\le1/p_j,\qquad
 z_j>.125,\quad u_j\ge L-1+\log\beta-\log z_j,\qquad
 \sum_{j\in J} x_jp_j^2\le1/\beta.
$$
For the lower bound on $z_j$ use $u_j\le L/\beta<L+1.041$. Split $J$ into $G$ at $z_j\le20$ and $D$ at $z_j>20$. Put
$$
 X_G=\langle z\rangle_G,\quad T=\langle z\rangle_D,\quad X=X_G+T,\qquad \nu=\langle1\rangle_J.
$$
We have $X<5$ by $p_j>.45$. On $G$ we have $p_j>.9599$, $Y_j<1.042$ and $X_G<1.098$. On $D$ we have $z_jp_j^2\ge20(.9599)^2$, since $z[1-(1-\log\beta+\log z)/L]^2$ increases until the bracket reaches $.45$, after which $z(.45)^2$ increases. Hence $\nu_D=\langle1\rangle_D<.055$.

Write $\psi(r)=(1-\phi(r))_+$, $v_j=r_j{\bf1}_{r_j\le e}$, $b(v)=v(1-\log v)$, $b(0)=0$. Then $\psi(r_j)=b(v_j)$ and $\chi(r_j)=1-\psi(r_j)=\phi(v_j)$. Use
$$
 R_G=\langle r_j\rangle_G,\qquad D_G=\sum_G x_j\psi(r_j),\qquad S=\sum_D x_j\chi(r_j).
$$
On every regular column the same argument as (6) in near-full.md gives
$$ E v_j\le (1-\beta p_j)/(1-e/H_j)\le(1-.9897p_j)/(1-10^{-8}). $$
In particular $E v_j<.0501$ on $G$.

## 2. A comparison in terms of two losses

Write $\Psi(y,z)=y\log(y/z)-y+z$, $g=\langle\Psi(Y,z)\rangle_G$, and $\tau=L(\langle Y\rangle_J-\nu)_+$. Call a cell small if $r_j<e^{.9L}$ and use $\sharp$ for the complementary event. Define
$$
 \eta=\langle E[r_j{\bf1}_{\rm small}]\rangle_G,\quad
 W^\sharp=\langle z_j r_j{\bf1}_\sharp\rangle_G\le L/(.9L-1)\le1.124,\qquad
 R_Y=\langle Y_j r_j{\bf1}_\sharp\rangle_G .
$$
We have $M'=E R_Y>.887$. Indeed the small posterior mass on each column of $G$ is at most $(1-\beta p_j)/(1-e^{.9L}/H_j)\le(1-.9897(.9599))/(1-e^{-6.99})$ by the second moment bound. Use $Y_j\ge\beta$ and $\langle1\rangle_G\ge1-.055-10^{-8}$.

The row inequality from (7) of near-full.md is
$$ L(w_j-1)\le w_j(1+\log z_j-\log w_j)-X+D_G+T-S .$$
It follows by discarding nonnegative entropy costs outside $J$ and retaining $r_j(\log r_j-1)$ alongside the baseline $\chi(r_j)$ on column $j$. For small cells of $G$ it has slack at least $.948L$ by $X<5$ and $w_j\le20e^{-.1L}$. Multiply by $r_j$ and take expectations, bounding the concave term by $z_j-\Psi(Y_j,z_j)$. Summing over $J$ and dividing by $k$ gives
$$
 \tau+g+.948L\eta+E[R_G S]\le E[R_G D_G]+\sum_D x_j K_j+e^{-.80L},\qquad
 K_j=\frac{Y_j(1+\log z_j-\log Y_j)+X_G}{z_j}. \tag{17}
$$
In detail, in the terms with $R_D=\langle r_j\rangle_D$ use $D_G+T-S\le X$. This costs $\nu_D X$. The $T$ part with $R_G$ costs $(\nu-\nu_D)T$, so before subtracting $\langle\Psi(Y,z)\rangle_D$ the total debit is at most $T+\nu_D X_G$. The omitted-column error is bounded by
$$ (1-\nu)X+L(\nu-\langle Y\rangle_J)_+\le [5(m-1)+L(1/k+(m+1)19/3)]/k<e^{-.80L}. $$

## 3. Upper bound on the central loss

By entropy duality, $d'\le\frac12\Psi(Y,z)+\frac12z(e^{2d'/Y}-1)$. Apply this to $d'=D_G$ on the $\sharp$ cells of $G$, multiplying by $r_j$ and then summing as before. Use $W^\sharp\le1.124$ pointwise. Since $D_G=\sum_G x_j b(v_j)$ and $\sum_G x_j<1.098$, Jensen for the exponential, padding with zero, gives
$$
 E[R_G D_G]\le .5g+1.098\eta+\sum_G x_j E f(v_j),\qquad
 f(v)=\frac{1.124}{2(1.098)}[\exp(2(1.098)b(v)/.9897)-1].
$$
The following estimates are scalar.
$$
 f(v)\le 5.8v+.011\quad(0\le v\le e),\qquad
 f(v)\le\begin{cases}1.21 b(v)&v\le.01,\\ 4.2 b(v)&v\ge.01.\end{cases} \tag{18}
$$
The last two follow by secants of the exponential. For the first estimate up to $.01$ use $1.21e^{-5.8/1.21}<.011$. On $[.01,1]$ use increase of $f$ and test $f(v_{\rm hi})-5.8v_{\rm lo}$ on closed subintervals as in hundred.cpp. Above one $f$ decreases.

We spend $.91 L\eta$ on the last sum. Thus subtract $t_j v_j$ at $t_j=.91L/z_j$, since $v_j$ is supported on small cells.
* For $z_j\le2$, $t_j\ge45.5$. At $v\ge.01$, $4.2 b(v)\le4.2(1+\log100)v<45.5 v$. Below $.01$ the loss is at most $1.21 e^{-t_j/1.21}$ by the entropy tangent. Up to $z_j=1.1$ the sum of these losses with weights $x_j$ is at most $1.1(1.21)e^{-.68L}$. On $1.1<z_j\le2$ each is below $.12\phi(1.042/1.1)$.
* For $2<z_j\le10$ the loss is at most $.011<.12\phi(1.042/2)$. Above 10, $t_j\ge4.55$ and the mean loss is at most $.011+1.25(.0501)<.12\phi(1.042/10)$.

Since $\Psi(Y,z)=z\phi(Y/z)$, this proves
$$ E[R_G D_G]\le .62g+.922L\eta+1.34 e^{-.68L}. \tag{19} $$

## 4. A separate exponential tilt for each group of large columns

We show
$$ .35g+E[R_G S]\ge\sum_D x_j(K_j+.0025). \tag{20}$$
For any measurable $v$ on the input rows with $0\le v\le1$ and any $t>0$, apply $\Psi(Y,z)\ge t vY-z(e^{tv}-1)$ on the $\sharp$ cells of $G$. Multiplication by $r_j$ and averaging, with $e^{tv}-1\le v(e^t-1)$, gives
$$ t E[R_Y v]\le g+1.124(e^t-1)E v.$$
Fix a column $j\in D$, write $v=\min(1,v_j)$, and choose positive $t,b_0$. The tangent $\chi(r_j)=\phi(v_j)\ge\phi(v)\ge1-e^{-b_0t}-b_0t v$ yields
$$
 1.042 E[R_G\chi(r_j)]+b_0 g
 \ge .887(1-e^{-b_0t})-1.124 b_0(e^t-1)E v_j .
$$
Use the following table with $p_0\le p_j,\ Z\le z_j$ and $b_0=.35(1.042)(.9897)p_0^2$.

| $p_j$ | $p_0$ | $Z$ | $t$ | right side divided by $1.042$, lower bound | $K_j$, upper bound |
|---|---:|---:|---:|---:|---:|
| $[.95,1]$ | .95 | 20 | 2 | .27330 | .26521 |
| $[.90,.95)$ | .90 | 53 | 1.3 | .17716 | .12492 |
| $[.80,.90)$ | .80 | 7800 | 1.1 | .08701 | .00174 |
| $[.45,.80)$ | .45 | $10^8$ | .25 | .00299 | .000001 |

The lower bounds for $Z$ use (3) of near-full.md. For the right side substitute $(1-.9897p_0)/(1-10^{-8})$ for $E v_j$. For $K_j$ use $[(1+\log Z)/p_0+1.098]/Z$, by monotonicity in $Y_j$ up to $1/p_0<z_j$. Each gap exceeds $.0025$. Multiplying by $x_j/1.042$ and summing now proves (20), since $\sum_D x_j p_j^2\le1/\beta\le1/.9897$.

## 5. Conclusion

Inserting (19) and (20) into (17) gives
$$ \tau+.03g+.02L\eta+.0025T\le2e^{-.68L}. $$
As before, $g\ge\Psi(\langle Y\rangle_G,X_G)$ by convexity, hence
$$ X_G\le1+\tau/L+\sqrt{2(1.098)g}. $$
Including the $m$ omitted selected columns,
$$ L\sum_{\rm selected}a_j<1+13e^{-.34L}+800e^{-.68L}+e^{-.31L}<1+e^{-.30L}. $$

Use Section 5 of near-full.md at $h_0=e^{.30L}$. The deletion shifts of sixth.md exceed $h_0$ by $e^{.20L}>3L^{3/2}$. The shell proof there gives $A<6.05/L$ and therefore $a_j\phi(H)>.38-6.05/L\ge.3195$ for every supported high, even on a repeated column. Thus $H>.319H_j>.86 e^{.45L}$ in the notation of near-full.md. The more demanding negative-row loss inequality is valid since
$$ \frac{16L(1+.45L)e^{-.15L}}{.86(1-e^{-L})}<1$$
at $L=100$ and the left side decreases thereafter. No other change to the ordered proof is required. The remaining output has $q_0\ge e^{-.30L}$ on the specified interval. For $r_0>1$ at $C\ge.95L$ its normalized cost is at most $.30/.95$. For $3L/19\le C<.95L$ we have $q_0>.049$ and $\log(1/.049)/(3L/19)<.20$. All remaining estimates of near-full.md follow unchanged.

## Replay

From this directory with MPFR and GMP installed,
~~~sh
c++ -O2 -std=c++17 -ffp-contract=off -fno-fast-math hundred.cpp \
  $(pkg-config --cflags --libs mpfr gmp) -o /tmp/square9-hundred
/tmp/square9-hundred
~~~
The directed check accepted 204 closed intervals with a reported lower bound above $7.05\cdot10^{-6}$ for the margin in (18), and all four gaps in (20) exceeded $.0025$. The earlier scalar comparisons are separate dependencies.
