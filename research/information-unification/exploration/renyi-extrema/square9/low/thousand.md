# Lowering the effective log-dimension threshold to 1,000

This note strengthens [near-full.md](near-full.md) in both dimension and capacity. We use its Sections 1–2 and 5, with the constants indicated below. This is a working mathematical argument conditional on the cited comparisons, with separate endpoint diagnostics outside Lean.

**Theorem.** For $k=d-2,\ L=\log k\ge1000$ and $0<C\le L(1-2e^{-.47L})$, the exact square-channel optimum is $1+BC$ with the equality classification in near-full.md. Thus the theorem includes every $C\le L-.25$ in this dimension range.

## 1. Normalization

Use the proof of Sections 1–2 of near-full.md. We restate the necessary bounds to identify the changes. Condition on a contender at $C\ge3L/19$. A selected set of $n=k+1$ columns has total scale $L\sum a_j<6.05$ by [sixth.md](sixth.md). As there, removing $m=\lceil L^2\rceil$ columns and using [the enlarged deletion shift](root-shift.md) yields regular columns $J$ of cardinality $n-m$. With $\beta=1-1.03/L$ the same bounds apply since
$$ (1-2/L^2)(1-1/(L-.001))\ge\beta,\qquad
 e^{.01L}\ge2e\sqrt L/.49. $$
The second bound again gives $u_j=\log H_j-1>.49L$ on the selected set. Thus the total $x_j$ outside $J$ but in that set is less than $e^{-.476L}$.

We keep $x_j=L a_j$, $z_j=kx_j$, $w_j=x_j r_j$, $Y_j=E[r_j w_j]$ and $\langle f\rangle_I=k^{-1}\sum_{j\in I}f_j$. Write
$$ p_j=\min(1,u_j/L),\qquad \psi(r)=(1-\phi(r))_+,\qquad
 v_j=r_j{\bf1}_{r_j\le e},\qquad b(v)=v(1-\log v) $$
with $b(0)=0$. These $p_j$ are numerical bounds, independent of the prior notation. We have $\psi(r_j)=b(v_j)$, $\chi(r_j)=1-\psi(r_j)=\phi(v_j)$. On $J$, (3)–(4) there give
$$
 z_j>.125,\quad u_j\ge L-1+\log\beta-\log z_j,\quad
 .49<p_j\le1,\quad \beta\le Y_j\le1/p_j,\quad
 \sum_{j\in J} x_jp_j^2\le1/\beta<1.002 .
$$
Also $E v_j\le(1-\beta p_j)/(1-e/H_j)$ as in (6). In deriving $z_j>.125$ use $L/\beta<L+1.04$.

This time $G$ is $z_j\le80$ and $D$ is $z_j>80$ inside $J$. Then on $G$, $u_j\ge L-5.4$, $Y_j<1.006$, $X_G=\sum_G x_j\le1/(\beta(.9946)^2)<1.013$. Keep $T=\sum_D x_j,\ X=X_G+T,\ g=\langle\Psi(Y,z)\rangle_G,\ \Psi(y,z)=y\log(y/z)-y+z$, and the nonnegative excess $\tau=L(\langle Y\rangle_J-\nu)_+$, $\nu=|J|/k$. Define
$$ R_G=\langle r_j\rangle_G,\quad D_G=\sum_G x_j\psi(r_j),\quad
 S=\sum_D x_j\chi(r_j),\quad T_4=\sum_D x_jp_j^4 .$$

Call a cell small if $r_j<e^{.98L}$, and write $\sharp$ for the complementary event. Use
$$
 \eta=\langle E[r_j{\bf1}_{\rm small}]\rangle_G,\quad
 R^\sharp=\langle r_j{\bf1}_{\sharp}\rangle_G,\quad
 W^\sharp=\langle z_j r_j{\bf1}_{\sharp}\rangle_G\le L/(.98L-1)<1.022 .
$$
On every small cell of $G$, the row inequality (7) of near-full.md has slack at least $.993L$ since $w_j\le80 e^{-.02L}$ and $X<6.05$. As there, average over the posteriors, keeping both the slack and the $\Psi$ term. The omitted $m+1$ columns again give a debit below $e^{-.976L}$, since $Y_j\le19/3$ everywhere. In detail the required inequality is
$$ (1-\nu)X+L(\nu-\langle Y\rangle_J)_+\le
     [6.05(m-1)+L(1/k+(m+1)19/3)]/k < e^{-.976L}.$$

We improve the debit from $D$ by using $\langle1\rangle_D=\nu_D$. The terms with $R_D=\langle r_j\rangle_D$ cost at most $\nu_D X$. The $T$ part of $E[R_G(T-S)]$ has coefficient $\nu-\nu_D$, leaving at most $T+\nu_D X_G$ in total before subtracting $E[R_G S]$. On subtracting $\langle\Psi(Y,z)\rangle_D$ as well, the remaining debit is bounded by
$$
 \sum_D x_j\frac{Y_j(1+\log z_j-\log Y_j)+X_G}{z_j}
 \le .086 T_4.
$$
Indeed at $80<z_j\le10^4$, $p_j>.9897$ and $Y_j<1.011$, so the fraction is at most $[1.011(1+\log 80)+1.013]/80<.086(.9897)^4$. Above $10^4$ use $[2.05(1+\log 10^4)+1.013]/10^4<.086(.49)^4$. In both ranges use monotonicity of the numerator in $Y_j<z_j$ before bounding the logarithm.

We arrive at
$$
 \tau+g+.993L\eta+E[R_G S]\le E[R_G D_G]+.086T_4+e^{-.976L}. \tag{13}
$$

## 2. Trading the central loss for a change of weights

As in Section 4 of near-full.md, exponential duality gives for any $\theta>0$ the pointwise estimate
$$
 D_G\le\theta\Psi(Y_j,z_j)+\theta z_j(e^{D_G/(\theta Y_j)}-1).
$$
Take $\theta=.5$. Since $0\le D_G\le1.013$ and $Y_j\ge.99897$, bounding the exponential by its secant and multiplying by $r_j{\bf1}_\sharp$ gives
$$
 E[R_G D_G]\le .5g+3.36 E D_G+1.013\eta ,
$$
using $.5(1.022)(\exp(1.013/.4994)-1)/1.013<3.36$.

For $z_j\le2$ use $b(v)\le t v+e^{-t}$ at $t=.14 L$. At $2<z_j\le80$ use $t=.28L/z_j$. The linear part of $3.36 E D_G$ thus costs at most $.9408L\eta$. The remainder at $z_j\le2$ is at most $6.72e^{-.14L}$. At $2<z_j\le40$ use
$$ 3.36 e^{-7}<.13\,\phi(1.006/2),$$
and at $40<z_j\le80$ use $3.36e^{-3.5}<.13\,\phi(1.006/40)$. Thus the rest is at most $.13g$ by $\Psi(Y,z)=z\phi(Y/z)$. Combining with (13) yields
$$
 \tau+.37g+.05L\eta+E[R_G S]\le .086T_4+7e^{-.14L}. \tag{14}
$$

## 3. A weighted overlap estimate

Consider the measures on input rows with densities
$$ R_Y=\langle Y_j r_j{\bf1}_{\sharp}\rangle_G,\qquad W^\sharp .$$
Let $M'=E R_Y$. We have $.98<M'<1.006$. Indeed $T_4\le1.002$ and (14) imply $\eta<.00174$. Also $z_jp_j^2>78$ on $D$ by the same two ranges as above. Thus $\nu_D<1.002/78$, and
$$ M'\ge\beta(\nu-\nu_D)-1.006\eta>.98. $$

Write $b_*=\sqrt{2M'g}$. Since $\Psi(Y,z)\ge(Y-z)_+^2/(2Y)$, Cauchy applied before averaging over the columns gives
$$ E(R_Y-W^\sharp)_+\le b_* . $$
For any $j\in D$ set $t_j=\min(1,v_j)$. The preceding estimate gives
$$ E[R_Y t_j]\le E[W^\sharp t_j]+b_*
 \le1.022(1-\beta p_j)/(1-e/H_j)+b_* .$$
Now $M'-1.022(1-\beta p_j)/(1-e/H_j)\ge.93p_j$, by $p_j>.49$ and $\beta\ge.99897$. Using $\chi(r_j)=\phi(v_j)\ge (1-t_j)^2/2$ and $R_Y\le1.006R_G$ yields
$$ E[R_G\chi(r_j)]\ge\frac{(.93p_j-b_*)_+^2}{2(1.006)M'} .$$
The crucial weighting is to multiply this by $x_j p_j^2$, not merely by $x_j$. In this way the total weight is at most $1.002$ even if many columns have moderate maximum likelihoods. Since $\sum_D x_jp_j^2\chi(r_j)\le S$, Cauchy in the weighted norm gives
$$
 .34g+E[R_G S]\ge
 \frac{(.93)^2 T_4}{2M'(1.006+1.002/.34)}>.108 T_4
$$
if $T_4>0$, with non-strict inequality at zero. Explicitly, in that norm the vector $.93p_j$ is bounded by the sum of the constant vector $b_*$ and the vector $(.93p_j-b_*)_+$. Use the triangle inequality and then Cauchy on the two resulting terms.

Consequently
$$
 \tau+.03g+.05L\eta+.022T_4\le7e^{-.14L}. \tag{15}
$$
In particular $b_*<.001$, and the individual lower bound above gives $E[R_G S]\ge.40 T_4$ by $p_j>.49$. There is no additive error in this last bound.


## 4. Sharpening the remainder without a fixed cutoff near $z=1$

Return to (13). With $\theta=.95$ and $0\le d'\le1.013$, the power series gives
$$ \theta(\exp(d'/(\theta Y_j))-1)\le d'/.99897+(d')^2. $$
As before, test the remainder divided by $(d')^2$ at the upper endpoint. Thus
$$ E[R_G D_G]\le.95g+1.024 E D_G+1.022 E D_G^2+1.013\eta . $$
By Cauchy, $E D_G^2\le X_G(4/e)\langle z_j E v_j\rangle_G$ using $b(v)^2\le(4/e)v$. Apply the entropy tangent separately at
$$ t_j=.966L/z_j-1.5 $$
to $b(v_j)$. Since $1.022(1.013)(4/e)<1.024(1.5)$, the linear terms in the estimates of $1.024 E D_G+1.022 E D_G^2$ together cost at most $1.024(.966)L\eta$. The remainder at $z_j\le1.01$ is at most $5e^{-.956L}$. At $1.01<z_j\le40$ use
$$ 1.024 e^{1.5-.966(25)}<.01\,\phi(1.006/1.01) .$$
At $40<z_j\le80$ use $1.024e^{1.5-.966(12.5)}<.01\,\phi(1.006/40)$. Thus the remaining debit is below $.01g$ or zero.

With the strengthened bound from (15), inequality (13) yields
$$
 \tau+.04g+.002L\eta+.31T_4\le 6e^{-.956L}.
$$
Hence $X_G\le1+\tau/L+\sqrt{2(1.013)g}$ as in near-full.md. Since $T\le T_4/.49^4$, adding back the $m$ omitted selected columns gives
$$ L\sum_{\rm selected}a_j<1+e^{-.47L}. \tag{16} $$

## 5. Conclusion

Use Section 5 of near-full.md with $h_0=e^{.47L}$ and (16). All referenced deletion shifts exceed $h_0$ for $L\ge1000$ by $e^{.03L}>3L^{3/2}$. The bound $H>e^{.49L}$ holds even on repeated highs because $.37e>1$. The more demanding negative-row loss inequality is valid since
$$16L(1+.49L)e^{-.02L}/(1-e^{-L})<1$$
at $L=1000$ and the left side decreases thereafter. The unselected output has $q_0\ge e^{-.47L}$ on the specified interval. At $C\ge.95L$ use $\delta\le.47/.95$ if $r_0>1$. The lower capacities are covered exactly as in near-full.md. This gives the claimed equality and classification.
