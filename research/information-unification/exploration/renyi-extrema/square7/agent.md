# Several unequal heavy outputs

A sharper line holds when the number of small equal-mass outputs is reduced. All constants below are explicit. This is a working written argument.

Let $n=k+1$, $k\ge404$, $L=\log k$, $B_n=(k-1/k)/L$, $T=(k-1)L$. Let $t\ge1$ and consider
$$q=\frac{(1,\ldots,1,m_1,\ldots,m_t)}{n+m},\qquad
 m=\sum_j m_j\le\frac{k}{4L},\qquad m_j\ge4,$$
with $n$ unit weights. At a capacity-achieving prior for a finite channel of positive Shannon capacity $C$ in nats with this output marginal,
$$ M_2\le1+B_n C .$$
There is no input bound. Equality occurs precisely at $C=T/(n+m)$ for the reduced symmetric design with independent erasures split in proportions $m_j/m$, up to inactive and duplicate rows and relabeling. In particular with $d=n+t$ and $t\ge2$ the proposed line $1+B_{d-1}C$ is strictly higher, since $B_n$ increases in $n$ in this range. These heavy outputs are allowed to have different probabilities and arbitrary conditional laws. The conclusion excludes this family from the global search but does not settle the 425 question.

## Exchange with several heavy outputs

Condition on an active input. Keep all heavy likelihoods $V_j$ unchanged. Apply the [entropy reduction](../square5/fixed.md) on the first $n$ outputs to increase or preserve the row moment at fixed divergence and total mass. Write the resulting likelihoods as $H\ge U$, of multiplicities one and $k$. Each $V_j$ still has mean one. Use the notation of [the exchange identity](../square6/one.md), in particular $l=1/k$, $\phi(x)=x\log x-x+1$, $J(x,y)=x\log(x/y)-x+y$, $P=H+kU-1-l$, $Y=U-l$. Set
$$\rho k=(n+m)C=\phi(H)+k\phi(U)+\sum_jm_j\phi(V_j)=T+\Delta,$$
$$Q=(H-1)^2+k(U-1)^2+\sum_jm_j(V_j-1)^2,\qquad
J_*=J(H,k)+kJ(U,l)+\sum_jm_j\phi(V_j).$$
The ratio and low-coordinate estimates used below from one.md require only $L\ge6$, $L/k<.015$, $1.01/k<.003$ and $.75L<(1-k^{-2})(L-1.29)$, all valid from $k=404$. The same expansion gives
$$L(EQ-B_n k\rho)=E\left[knL Y^2+L\sum_jm_j(V_j-1)^2-PJ_*\right].$$
Indeed the omitted terms are constant multiples of $E(H+kU-n)=\sum_jm_j(1-EV_j)=0$.

## Force a large informative likelihood

Suppose $M_2\ge1+B_n C$. Then $EQ\ge B_n k\rho$. Put $b=m/k\le .042$, $r=b+1/k\le .045$. Since $V_j\le (n+m)/4<.262k$, $U\le1.045$, and $(x-1)^2/\phi(x)< B_n$ for $0\le x\le .75k$ by the increasing ratio estimate in one.md, the largest $H=ak$ exceeds $.75k$. Jensen on its remaining coordinates gives
$$\rho\ge f(a)=a(L+\log a)+(1+r-a)\log\frac{1+r-a}{1+b}.$$
On the other hand $E m_j(V_j-1)^2\le n+m$ and $t\le k/(16L)$. Thus
$$(1-k^{-2})\rho\le L(a^2+(1-2a)/k+1/k^2)+1.045/16.$$

If $a\le1-.45/L$ put $x=1-a$. This last inequality gives $\rho-La^2<.066$ since $a>.75$ and $L/k<.015$. But
$$f(a)-La^2\ge x(1-x)L-x-(x+.045)\log(1.042/(x+.045)).$$
Here $a\log a\ge-x$ and $y\log(1.042/y)$ increases up through $.295$. The right side increases for $.45/L\le x\le.25$, as its derivative is $(1-2x)L-\log(1.042/(x+.045))$, positive separately below $.1$ and above $.1$. At $.45/L$ the lower bound is at least $.45(1-.45/6)-.45/6-.260>.08$, using $.120\log(1.042/.120)<.260$. This contradiction implies $a>1-.45/L$. Since $f$ increases from $.75$ onward, $\rho>L-.45-.075-.260=L-.785$.

## Every row has a large informative part

Write $s=(H+kU)/k$. Concentrating the informative and heavy parts separately, using $m_j\ge4$, gives
$$\rho\le s(L+\log s)+(1+r-s)\log(k(1+r-s)/4).$$
For $0\le s\le.6$ the second term exceeds its value at $r=0$ by at most $rL\le.265$, by differentiation. At $r=0$ the sum is convex in $s$, with endpoint values $L-\log4$ and $L+.6\log .6+.4\log .1$. Both are below $L-.785-.265$. Thus $s>.6$, so $P>.597k$. To bound $H$ directly, use $\sum m_jV_j/k=1+r-s<.445$. The sum $\sum m_j\phi(V_j)/k$ is at most $.445L+.042$ by $V_j\le k$. If $H\le.26k$ then
$$\rho\le .26(L-2.34)+1/k+1+.445L+.042<L-.785,$$
a contradiction. Hence $H>.26k$.

Finally $P/k>U+.257$ pays the low terms exactly as in the low-coordinate estimate of one.md. For each heavy term the increasing ratio at $.262k$ gives
$$L(V_j-1)^2/\phi(V_j)\le .262kL/(L-2.35)<.597k<P,$$
interpreting the ratio by continuity at one. Thus the exchange proves the bound, and equality requires $V_j=1$ for every $j$, $U=l$, $H=k$. The equality conditions in the entropy reduction and the original column means force the high positions to have equal total probabilities. Conversely the uniform mixture of these permutation rows has the stated marginal, constant divergence and claimed moment, and is capacity-achieving by the divergence chain rule.

## Robust exclusion

For fixed $k,t$ with $t\ge2$ the stronger bound also excludes an open neighborhood of this compact family, allowing **all** masses to vary, from attaining $1+B_{d-1}C$ at any positive capacity. Indeed one can even use the intermediate slope $(B_n+B_{d-1})/2$. Otherwise take a sequence of violations approaching the family and extract limits of marginals and capacities. At positive limiting capacity, Carathéodory on the graph of the moment preserves the barycenter and moment with at most $d+1$ rows. A converging subsequence then contradicts the stronger bound by continuity at the positive limiting marginal. At zero limiting capacity all active likelihoods converge uniformly to one by Pinsker because the limiting marginal is positive, so $(M_2-1)/C\to2$ by Taylor expansion, again impossible. At $d=425$ this includes $t=2,3,4$ and, for example, the four heavy weights $(4,4.1,4.3,4.6)$ alongside $421$ unit weights. No explicit neighborhood radius is claimed.
