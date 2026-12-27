# An explicit line up to an exponentially short distance from full capacity

Here $k=d-2,\ n=k+1,\ L=\log k,\ B=(k-1/k)/L$ and all logarithms are natural. This is a working mathematical argument conditional on the cited scalar comparisons and profile theorem, with no Lean verification of the new argument.

**Theorem.** Suppose $L\ge10^6$. Then for
$$0<C\le L(1-2e^{-.44L})$$
the maximum square-channel moment under a Shannon-capacity-achieving prior equals $1+BC$. The optimizer is the permutation channel with independent erasure described in [transfer.md](transfer.md), up to relabeling, duplicate rows and inactive inputs. There is no condition on the marginals. This in particular covers $C\le L-.25$.

The proof below quantitatively replaces the two limiting steps of [the middle comparison](../../square4/middle.md). Its main estimate is the following. Choose a contender with $1+BC$ or more and $C\ge3L/19$. Of its $d$ output columns, $d-1$ have total probability at most
$$\frac{C}{L}(1+e^{-.44L}). \tag{1}$$
The key new point is a large **positive** slack in the row logarithm inequality on entries whose likelihood is much smaller than $k$. It is integrated against the posterior of each output. This slack pays for the loss in replacing the costs of small entries by their values at zero.

## 1. Deletion and normalization

Use the notation of [sixth.md](sixth.md), which handles $0<C\le3L/19$. For the rest put $a_j=q_j/C$ and let $r_j$ be the likelihood on output $j$ of a random active input drawn from the optimal prior. Pad unused output columns with zero scale and likelihood one. All expectations $E$ are under this prior unless indicated. Then
$$ E r_j=1,\quad \sum a_j\phi(r_j)=1,\quad
 M=C\sum a_j E r_j^2\ge1+BC,\qquad \phi(t)=t\log t-t+1 . $$
The cost equality holds on every active input. Introduce
$$ x_j=La_j,\quad z_j=kx_j,\quad w_j=x_j r_j,\quad Y_j=x_j E r_j^2. $$
In particular $E[r_j w_j]=Y_j$, $\sum x_j=L/C\le19/3$, and each $Y_j\le L/C$ since each $q_jr_j\le1$. For any set of columns $J$ write $\langle f\rangle_J=k^{-1}\sum_{j\in J}f_j$, always dividing by $k$, even for a strict subset.

Select $n$ columns as in sixth.md by deleting any pair at $h_*(L)=e^{L/2}/(2L^{3/2})$. Their total $x_j$ is less than $6.05$ by that note. On every selected column
$$ H_j=\max r_j,\qquad u_j=\log H_j-1>.49L. $$
In fact the ratio of squared deviation to entropy cost at $\exp(1+.49 L)$ is at most $e^{1+.49 L}/(.49 L)<h_*(L)$. Thus $x_j\le L/(H_j u_j)$ on all selected columns by the cost budget.

Let $m=\lceil L^2\rceil$ and now delete any $m$ columns from the original law, using [the deletion estimate](root-shift.md) at $k'=k+2-m,\ L'=\log k'$. As in sixth.md, the sum of removed shifted gains at $h_*(L')$ exceeds $(m-2)(1-1/L')/L$. Since $L'>L-.001$, the average exceeds $\beta/L$ with
$$\beta=1-1.03/L.$$
Thus at most $m-1$ of the $n$ selected columns have lower or equal gain. Retain the other selected columns, discarding more if necessary to leave a set $J$ of exactly $n-m$. The selected columns outside $J$ have total $x_j$ at most
$$ m e^{-1-.49L}/.49 < e^{-.48L}. \tag{2}$$

On $J$ we have
$$
 x_j E(r_j-1)^2\ge\beta,\qquad
 \beta\le Y_j\le x_j H_j\le L/u_j<2.05 .
$$
Consequently $u_j\le L/\beta<L+1.04$ and
$$ z_j\ge\beta k/H_j>.125,\qquad
 u_j\ge L-1+\log\beta-\log z_j. \tag{3}$$
The cost $c_j=a_j E\phi(r_j)$ satisfies
$$ c_j\ge \beta(u_j/L)^2 x_j. \tag{4}$$
Indeed by the increasing ratio of squared deviation to entropy, $c_j\ge\beta u_j/(L H_j)$, while $x_j\le L/(H_j u_j)$.

Split $J=G\cup D$ into $z_j\le5000$ and $z_j>5000$, respectively. Call the two sets central and large. Put
$$ X_G=\langle z\rangle_G,\quad T=\langle z\rangle_D,\quad X=X_G+T<6.05,\qquad \nu=\langle1\rangle_J.$$
On $G$, $u_j>L-9.52$ by (3), so $Y_j<1.00001$. Using (4) and $\sum c_j=1$ gives
$$ .99997 X_G+.24T\le1,\qquad X_G<1.00004 . \tag{5}$$

## 2. A deficit charged to the posterior

Write $\psi(r)=(1-\phi(r))_+$ and $\chi(r)=1-\psi(r)$. Thus $\psi(r)=b(v)$ with $b(v)=v(1-\log v)$, $b(0)=0$ and $v=r{\bf1}_{r\le e}$. For $i=G,D$ put
$$ D_i=\langle z_j \psi(r_j)\rangle_i,\quad R_i=\langle r_j\rangle_i,\qquad S=T-D_D=\langle z_j\chi(r_j)\rangle_D .$$
In particular $0\le S\le T$. For $j\in J$ we have
$$ E v_j \le\frac{1-Y_j/(x_j H_j)}{1-e/H_j}
 \le\frac{1-\beta u_j/L}{1-e/H_j}
 \le\begin{cases}.000011& j\in G,\\ .511& j\in D.\end{cases} \tag{6}$$
The first bound uses $E[r_j(1-r_j/H_j)]=1-Y_j/(x_jH_j)$.

For any $j\in J$ the budget gives
$$ L(w_j-1)\le w_j(1+\log z_j-\log w_j)-X+D_G+D_D . \tag{7}$$
To see this, $\phi(r)=1-\psi(r)+[r(\log r-1)]_+$, so $w_j(\log r_j-1)\le L-X+D_G+D_D$. Use $r_j=k w_j/z_j$, with the usual zero convention.

Call a cell small if $r_j<e^{.999L}$ and use $\sharp$ to denote its complementary event, which depends on the column. On each small cell in $G$, (7) has slack at least $.999L$. Indeed $w_j\le5000 e^{-.001L}$, $w_j(1+\log z_j-\log w_j)\ge0$ and $X<6.05$. Put
$$ \eta=\langle E[r_j{\bf1}_{\rm small}]\rangle_G,\quad
 g=\langle\Psi(Y_j,z_j)\rangle_G,\quad
 \Psi(y,z)=y\log(y/z)-y+z,\quad
 \tau=L(\langle Y\rangle_J-\nu)_+ .$$

Average (7) on each column with posterior density $r_j$, using concavity in $w_j$, then sum over $J$ dividing by $k$. The concave term contributes at most $X-\langle\Psi(Y,z)\rangle_J$. Moreover
$$\langle Y\rangle_J\ge1-k^{-2}-(m+1)(19/3)/k$$
by $M\ge1+BC$ and the bound on any omitted $Y_j$. Therefore
$$
 \tau+\langle\Psi(Y,z)\rangle_J+.999 L\eta
 \le E[(R_G+R_D)(D_G+D_D)]+e^{-.98L}.
$$
Here $(1-\nu)X$ and the negative part of $L(\langle Y\rangle_J-\nu)$ have both been paid from $e^{-.98L}$.

For $j\in D$, $\Psi(Y_j,z_j)\ge(1-.004)z_j$ by $Y_j\le2.05$, $2.05(1+\log 5000)/5000<.004$ and monotonicity. On the right the terms with $R_D$ cost at most $6.05T/5000$, while $E[R_G D_D]\le T-E[R_G S]$. Thus
$$
 \tau+g+.999 L\eta+E[R_G S]
 \le E[R_G D_G]+.0053T+e^{-.98L}. \tag{8}
$$

## 3. Establishing a positive cost on the large columns

Let $W^\sharp=\langle z_j r_j{\bf1}_{\sharp}\rangle_G$, $R^\sharp=\langle r_j{\bf1}_{\sharp}\rangle_G$. Pointwise
$$ W^\sharp\le L/(.999 L-1)\le1.002,\qquad R^\sharp\le8 W^\sharp<9. $$
Indeed each complementary cell uses cost at least $a_j r_j(.999 L-1)$, and (3) bounds the reciprocal of $z_j$. Hence
$$ E[R_G D_G]\le9 E D_G+1.00004\eta . $$
By concavity, $b(v)\le t v+e^{-t}$ for every positive $t$. Taking $t=.97 L/(9\cdot5000)$ and using $\langle z_j E v_j\rangle_G\le5000\eta$ gives $9 E D_G\le.97 L\eta+9 X_G e^{-t}$. We obtain
$$ \tau+g+.02L\eta+E[R_G S]\le.0053T+4\cdot10^{-9}. \tag{9}$$

Since $T<6.05$, this gives $g<.0321$ and $\eta<.00000161$. Also $\langle Y\rangle_G\ge\beta(\nu-T/5000)>.9986$. Convexity, or the log-sum inequality, gives $g\ge\Psi(\langle Y\rangle_G,X_G)$. Using $\Psi(y,z)\ge(y-z)^2/(2\max(y,z))$ yields $X_G>.74$. Consequently $T<1.2$ by (5), and
$$ \Xi=E W^\sharp\ge X_G-5000\eta>.70.$$
For every $j\in D$ we have $E[W^\sharp v_j]\le1.002(.511)<.513$. By Jensen in the $W^\sharp$-weighted law, using increase of $b$ through one,
$$ E[W^\sharp\chi(r_j)]\ge\Xi\phi(.513/\Xi)>.025 . $$
This uses decrease of $\phi$ on $[0,1]$ and the value at $\Xi=.70$. Summing gives $E[W^\sharp S]>.025T$ if $T>0$.

Transfer this bound to $R_G$ by the triangle inequality in the square norm with weights $r_j{\bf1}_{\sharp} S/k$ integrated over inputs and summed over $j\in G$. Use $\sqrt z=\sqrt Y+(\sqrt z-\sqrt Y)$ and $(\sqrt z-\sqrt Y)^2\le\Psi(Y,z)$. It gives
$$
 \sqrt{.025T}\le\sqrt{1.00001 E[R_G S]}+\sqrt{T g}. \tag{10}
$$
This holds also when $T=0$. By Cauchy and $T<1.2$, $g+E[R_G S]\ge.025T/(1.00001+1.2)$. Inserting this into (9) gives $T<7\cdot10^{-7}$ and $g<8\cdot10^{-9}$. Returning to (10) gives the crucial bound
$$ E[R_G S]\ge.022 T. \tag{11}$$
Thus the large columns pay more than the debit in (8). This argument has not introduced an additive constant in that comparison.


## 4. Recovering an exponential remainder

We next replace the crude factor nine in front of $E D_G$. For $d'=D_G$ and $j\in G$, exponential duality gives
$$
 d'\le .9\Psi(Y_j,z_j)+.9 z_j\big[\exp(d'/(.9Y_j))-1\big].
$$
Indeed $\Psi(y,z)=\sup_t[yt-z(e^t-1)]$. Here $0\le d'\le1.00004$ and $Y_j\ge.99999$, so
$$
 .9[\exp(d'/(.9Y_j))-1]\le1.00002 d'+(d')^2 .
$$
For the linear term take the derivative at zero with $Y_j=.99999$. For the remainder divided by $(d')^2$ the exponential series gives monotonicity, so the upper endpoint suffices. Multiply by $r_j{\bf1}_{\sharp}$, sum on $G$ dividing by $k$, and take expectations. With the small cells paid directly as before this gives
$$
 E[R_G D_G]\le.9g+1.003 E D_G+1.002 E D_G^2+1.00004\eta .
$$
The second moment satisfies $E D_G^2\le7501\eta$ by Cauchy, (5), $z_j\le5000$, and $b(v)^2\le(4/e)v$ on $[0,e]$.

To bound $E D_G$, split at $z_j=1.1$. On $z_j>1.1$, (6) and Jensen give $E\psi(r_j)\le b(.000011)<.00014$. Meanwhile $\Psi(Y_j,z_j)/z_j=\phi(Y_j/z_j)\ge\phi(1.00001/1.1)>.004$. Hence these terms cost at most $.04g$. On $z_j\le1.1$ use $b(v)\le .89 L v+e^{-.89 L}$ and $\langle1\rangle_G\le1$. Altogether
$$ E D_G\le .04g+1.1(.89L\eta+e^{-.89L}). $$
Using (8) and (11), we conclude
$$
 \tau+.05g+.009 L\eta+.016 T\le1.11 e^{-.89L}. \tag{12}
$$
In particular $X_G\le\langle Y\rangle_G+\sqrt{2(1.00004)g}\le1+\tau/L+\sqrt{2(1.00004)g}$. Adding $T$ and (2) gives
$$ L\sum_{\rm selected}a_j\le1+e^{-.44L} . $$
This proves (1).

## 5. The remaining output

We use a high shift in the shell objective, different from the shift used for deletion. Put $h_0=e^{.44L}$. The shell has lower row cost $.38$ as in sixth.md. We claim its extremum is still
$$ h_0+E(G-h_0 F)\le B $$
with the same equality statement. In fact $h_*(L')>h_0$ for every deletion used in the scale argument in sixth.md. Thus the same proof there gives $A=\sum a_j<6.05/L$ and $a_j\le1/\phi(H_j)$ with $H_j>e^{1+.49L}$ on **every** column of a shell maximizer. Compactness, support, signs, the ordered count and the equality argument are as in sixth.md. The following details replace only its small-first-row estimate.

Every supported high $H$ satisfies $a_j\phi(H)\ge.38-A>.37$ since all its other entries are low. This holds even in a repeated column. Since $a_j\phi(H_j)\le1$ and $\phi(x)/x$ increases above one, $H\ge.37H_j>e^{.49L}$. Consequently on $s\le h_0$ one may take $f=4h_0$ and $\alpha=0$. On $h_0<s$ use exactly the formulas of sixth.md, with clipping at $.30$ in the presence of a negative row. On all nonnegative rows with $s\le h_0$ and all $j$ in the column-shift notation of [the ordered count](../../uniform-high/dual.md),
$$
 d_s=\frac{16h_0^2}{cX'(A_H+j)}<.30,\quad
 d_s(W_t+j z_t)\le\frac{16h_0^2}{cX'}\,3<h_0\quad(t\ge0),
$$
where $c=(1-e^{-L})/L,\ X'=H-U_s\ge H-1,\ A_H=H+U_s-s\ge H-h_0$ and $W_t\le\lambda+1\le 2H$. The negative partner test follows by clipping. For $s=-w<0$ the loss on every admissible partner, including the negative self-partner, is at most
$$
 \frac{16 h_0^2}{c}\frac{2H+w(1+\log H)+j}{H(H+w+j)}
 \le \frac{16 h_0^2}{c}\frac{1+\log H}{H}<h_0 ,
$$
since $H>e^{.49L}$. The intercept $2f-s-P(s)$ is at least $7 h_0-.9$ at nonnegative $s\le h_0$ and $8h_0-.9+.70w$ on the negative axis. Thus the ordered residual has surplus at least $.69(h_0-s)_+$, strictly at $s=h_0$. With $\alpha\le.08$ the same comparison as in sixth.md forces saturation, proving the shell claim.

Return to the original channel. By (1) and $C\le L(1-2e^{-.44 L})$, the unselected output has probability $q_0\ge e^{-.44L}$. In particular no unused output remains. Write $r_0$ for its likelihood. We have $0\le r_0\le1/q_0\le h_0$, and $(r_0-1)^2<h_0\phi(r_0)$ off one by $(r-1)^2/\phi(r)\le2+2(r-1)/3$. If $r_0\le1$, its normalized cost $\delta=(q_0/C)\phi(r_0)$ is at most $1/C$. If $r_0>1$, then $\delta\le\log(1/q_0)/C$. For $C\ge.95 L$ this is at most $.44/.95<.62$. For $3L/19\le C<.95 L$ use $q_0>.049$ from (1), so the bound is again below $.62$. The selected row cost therefore belongs to $[.38,1]$ in all cases. Applying the shell estimate proves $M\le1+BC$ with equality only if $r_0=1$ throughout and the selected law is the permutation profile. The usual witness fits since $(k-1)L/(k+1)>L(1-2 e^{-.44L})$.

The proof leaves the short transition to full capacity and the numerical threshold for smaller dimensions to other arguments. Its constants were chosen for the separation of estimates. The threshold $L\ge10^6$ is not intended to be sharp.
