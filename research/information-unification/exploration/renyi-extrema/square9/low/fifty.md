# A near-full line for $\log(d-2)\ge50$

This is a further threshold improvement over [hundred.md](hundred.md). The new step distributes the available relative entropy according to the **actual** central scale mass, so the two uses of exponential duality can share it. A cell of small normalized output probability can be charged directly by its row slack.

**Theorem.** Write $k=d-2,\ n=k+1,\ L=\log k,\ B=(k-1/k)/L$. If
$$ L\ge50,\qquad 0<C\le L(1-2e^{-.19L}), $$
the unrestricted maximum in the square problem under a capacity-achieving prior equals $1+BC$. The optimizer is the permutation channel with independent erasure described in [transfer.md](transfer.md), up to relabeling, duplicate rows and inactive inputs. This includes $C\le L-.25$.

This working proof uses the earlier shifted and ordered scalar comparisons, support results and profile classification. Its own directed checks are in [fifty.cpp](fifty.cpp), outside Lean.

## 1. Deletion inputs

Use the notation of hundred.md, Section 1. The range through $3L/19$ is [sixth.md](sixth.md). As before a square-channel contender past that point reaching the line has $a_j=q_j/C,\ x_j=L a_j,\ z_j=k x_j,\ w_j=x_j r_j,\ Y_j=E[r_j w_j]$ for likelihoods $r_j$ under the input law. The means equal one and $\sum a_j\phi(r_j)=1$ on every active input, where $\phi(t)=t\log t-t+1$. We use $\langle f\rangle_I=k^{-1}\sum_{j\in I} f_j$.

The $n$ selected columns of sixth.md have total $x_j$ below $6.05$ and maxima $H_j$ with $u_j=\log H_j-1>.4L$ by $e^{.1L}>2e\sqrt L/.4$. Use the enlarged shift from [root-shift.md](root-shift.md). Take $m=\lceil L^2\rceil$ and retain the regular set $J$ of $n-m$ columns as in hundred.md. In the second deletion, keep the full $.6/L'$ term at $L'=\log(k+2-m)>L-.001$. The mean gain on the $m$ removed columns in units of $1/L$ exceeds
$$ (1-2/m)(1-1/(L-.001))+.6/m\ge\beta=1-1.03/L .$$
For the last inequality bound the loss by $1/(L-.001)+1.4/L^2$. The omitted $m$ selected columns have total $x_j$ below $m e^{-1-.4L}/.4<e^{-.24L}$.

Write $\beta_0=.9794$ and $p_j=\min(1,u_j/L)$, so $p_j>.4$. We have
$$
 \beta_0\le\beta\le Y_j\le x_j H_j\le1/p_j,\qquad
 z_j>.125,\quad u_j\ge L-1+\log\beta-\log z_j,\qquad
 \sum_{j\in J} x_jp_j^2\le1/\beta_0 .
$$
These are the estimates in hundred.md, using $u_j\le L/\beta<L+1.052$. Keep the central set $G=\{j\in J:z_j\le20\}$ and $D=J\setminus G$. Write $X_G=\sum_G x_j$, $T=\sum_D x_j$, $\nu_I=|I|/k$. On $G$,
$$ p_j\ge p_*=.9196,\qquad Y_j<1.088,\qquad X_G<1.208 .$$
The argument of hundred.md gives $z_jp_j^2\ge20p_*^2$ on $D$, hence $\nu_G>.9395$.

Use $\psi(r)=(1-\phi(r))_+$, $v_j=r_j{\bf1}_{r_j\le e}$, $b(v)=v(1-\log v)$, $b(0)=0$, so $\psi(r_j)=b(v_j)$ and $\chi(r_j)=1-\psi(r_j)=\phi(v_j)$. By (6) in near-full.md,
$$ E v_j\le(1-\beta p_j)/(1-e/H_j)\le(1-\beta_0 p_j)/(1-10^{-8}), $$
and in particular $E v_j<.0994$ on $G$.

## 2. Spending the full slack on small cells

Let $\Psi(y,z)=y\log(y/z)-y+z$, $g=\langle\Psi(Y,z)\rangle_G$, $\tau=L(\langle Y\rangle_J-\nu_J)_+$ and
$$ D_G=\sum_G x_j\psi(r_j),\qquad S=\sum_D x_j\chi(r_j). $$
Use $\sharp$ for the event $w_j\ge.7$ on $G$ and set
$$
 R^\sharp=\langle r_j{\bf1}_\sharp\rangle_G,\qquad
 W^\sharp=\langle z_j r_j{\bf1}_\sharp\rangle_G
 \le\frac{L}{L-1-\log(20/.7)}<1.096,
 \qquad
 \eta=\nu_G-E R^\sharp,\qquad \eta_0=\langle E v_j\rangle_G .
$$
The bound on $W^\sharp$ uses $r_j\ge .7k/20$ on these cells and the row budget.

Use the derivation of (17) in hundred.md, keeping the entire slack on $G$ off $\sharp$. In detail, the row inequality is
$$ L(w_j-1)\le w_j(1+\log z_j-\log w_j)-X_G+D_G-S. $$
Thus off $\sharp$ the right-hand corrections $D_G-S$ cancel when we keep the exact slack. The remaining credit is
$$ L(1-w_j)+w_j(1+\log z_j-\log w_j)-X_G \ge .9+.955L\,{\bf1}_{r_j\le e} .$$
For the constant bound use $w_j<.7,\ z_j>.125$, and for $r_j\le e$ use $w_j\le20e/k$. Consequently the comparison after multiplying by $r_j$ and summing is
$$
 \tau+g+.9\eta+.955L\eta_0+E[R^\sharp S]
 \le E[R^\sharp D_G]+\sum_D x_j K_j+e^{-.72L},\qquad
 K_j=\frac{Y_j(1+\log z_j-\log Y_j)+X_G}{z_j}. \tag{21}
$$
The same upper bound on the omitted-column error uses $[6.05(m-1)+L(1/k+(m+1)19/3)]/k<e^{-.72L}$. As in hundred.md the concave term is bounded by $z_j-\Psi(Y_j,z_j)$ on the full posterior law.

## 3. Central columns

Set $a=.60\beta_0 p_*^2$ and $\theta=a X_G$. Apply $d'\le\theta\Psi(Y,z)+\theta z(e^{d'/(\theta Y)}-1)$ to $d'=D_G$ on the $\sharp$ cells of $G$. Multiply by $r_j$ and average. Jensen with weights $x_j/X_G$ gives
$$
 E[R^\sharp D_G]\le\theta g+\sum_G x_j E f(v_j),\qquad
 f(v)=1.096 a\,[\exp(b(v)/(a\beta_0))-1] .
$$
Use the scalar bounds
$$ f(v)\le5.2v+.0185,\qquad
 f(v)\le\begin{cases}1.187 b(v)&v\le.01,\\ 3.706 b(v)&v\ge.01 .\end{cases} $$
They follow by the same method as (18) in hundred.md. The secant bounds on the exponential are tested at $v=.01,1$, respectively. For the first bound below $.01$ use $1.187e^{-5.2/1.187}<.0185$. On $[.01,1]$ use the directed bound on $f(v_{\rm hi})-5.2v_{\rm lo}$, and above one use decrease of $f$.

Subtract $t_j v_j$ with $t_j=.955 L/z_j$ from $f(v_j)$, spending $.955L\eta_0$ in (21).
* For $z_j\le2$, $t_j\ge23.875>3.706(1+\log100)$. Thus the remaining debit is at most $1.187e^{-t_j/1.187}$, using the entropy tangent below $.01$ and nonpositivity thereafter. Up to $z_j=1.1$ the weighted sum is at most $1.31e^{-.73L}$. On $1.1<z_j\le2$ each loss is below $.385\phi(1.088/1.1)$.
* For $2<z_j\le9$ use $.0185<.385\phi(1.088/2)$. Above 9 use
$$ .0185+.0994(5.2-47.75/z_j)_+\le .385\phi(1.088/z_j). $$
The constant case is immediate. Once the positive part is active the right side minus the left has negative derivative since $.385(1.088)\log(20/1.088)<.0994(47.75)$. The endpoint test at 20 therefore suffices.

As $\Psi(Y,z)=z\phi(Y/z)$ we have shown
$$ E[R^\sharp D_G]\le(\theta+.385)g+.955L\eta_0+1.31e^{-.73L}. \tag{22}$$

## 4. Large columns

For $0\le v\le1$, use $\Psi(Y,z)\ge t vY-z(e^{tv}-1)$ on the same $\sharp$ cells of $G$. As in hundred.md,
$$ t\beta_0 E[R^\sharp v]\le g+1.096(e^t-1)E v. $$
Fix $j\in D$, set $v=\min(1,v_j)$, and choose $t,b_0>0$. By the tangent at $e^{-b_0 t}$,
$$ E[R^\sharp\chi(r_j)]+\frac{b_0}{\beta_0}g+\eta(1-e^{-b_0t})
 \ge .9395(1-e^{-b_0t})-\frac{1.096 b_0}{\beta_0}(e^t-1) E v_j .$$

Take $b_0=.60\beta_0^2 p_0^2$ and the table below. As in hundred.md use $z_j\ge Z$, $p_j\ge p_0$, and $K_j\le[(1+\log Z)/p_0+1.208]/Z$.

| $p_j$ | $p_0$ | $Z$ | $t$ | right side, lower bound | $K_j$, upper bound |
|---|---:|---:|---:|---:|---:|
| $[.915,1]$ | .915 | 20 | 1.4 | .28986 | .27875 |
| $[.90,.915)$ | .90 | 25 | 1.35 | .26209 | .23583 |
| $[.85,.90)$ | .85 | 53 | 1.15 | .18887 | .13313 |
| $[.70,.85)$ | .70 | 650 | .75 | .06826 | .01830 |
| $[.40,.70)$ | .40 | $10^6$ | .30 | .00367 | .000039 |

The gap is always larger than $.003$. Multiplying by $x_j$ and summing uses at most $.9\eta$ since $t\le1.4$ and $1-e^{-b_0t}\le b_0t$. Most importantly the two charges against $g$ together have coefficient
$$
 \theta+\sum_D x_j b_0/\beta_0
 \le .60\beta_0\sum_J x_jp_j^2\le.60 .
$$

## 5. Conclusion

Inserting the table bounds and (22) into (21) gives
$$ \tau+.015g+.003 T\le3e^{-.72L}. $$
As in hundred.md, $X_G\le1+\tau/L+\sqrt{2(1.208)g}$. Including all omitted selected columns we have
$$ L\sum_{\rm selected}a_j<1+23e^{-.36L}+1000e^{-.72L}+e^{-.24L}<1+e^{-.23L}. $$

Use Section 5 of near-full.md with $h_0=e^{.19L}$. The deletion shifts of sixth.md exceed $h_0$. Every supported high on a shell maximizer satisfies $a_j\phi(H)>.38-6.05/L\ge.259$, hence $H>.259H_j>.70 e^{.4L}$ including the repeated column. The negative-row loss inequality holds since
$$ \frac{16L(1+.4L)e^{-.21L}}{.70(1-e^{-L})}<1 $$
at 50 and decreases thereafter. Thus the same shell estimate applies. At the stated capacities the unselected output has $q_0\ge e^{-.19L}$. At $C\ge.95L$ its normalized cost for $r_0>1$ is at most $.19/.95$. For $3L/19\le C<.95L$ one has $q_0>.049$ and $\log(1/.049)/(3L/19)<.4$. The rest of the transfer and equality argument is unchanged.

## Replay

~~~sh
c++ -O2 -std=c++17 -ffp-contract=off -fno-fast-math fifty.cpp \
  $(pkg-config --cflags --libs mpfr gmp) -o /tmp/square9-fifty
/tmp/square9-fifty
~~~
The directed check accepted 1,253 closed intervals for the scalar estimate, with reported lower margin above $2.36\cdot10^{-7}$. All five large-column tests passed. The earlier component checks are separate dependencies.
