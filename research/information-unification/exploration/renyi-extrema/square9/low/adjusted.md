# Keeping the subtracted entropy cost gives a wider effective interval

This is our strongest explicit fraction. Use $L=\log(d-2)\ge50$ and the other notation of [many.md](many.md). Put
$$
 m=L/6+\log(L/10),\qquad U=m+1+\log(m/2),\qquad
 A_*(L)=\frac{L}{.975 U^2}+\frac{2394 e^{-1-L/6}}L .
$$
For all $0<C\le .925/A_*(L)$ the unrestricted line and equality classification in [transfer.md](transfer.md) hold. In particular this covers $0<C\le L/40$. For example at $L=50$ the interval reaches beyond 2.8 nats. The dimension threshold remains very large.

## Scale estimate

Use the deletion argument of many.md with shell objective $12+E(G-12F)\ge B$ in place of shift three. Both deletion shifts still exceed 12. Since $L'>49$ the derivative lower bound with $.979$ in place of $.99$ suffices for
$$398(.979)+.6>400(.975).$$
For the selected columns with $v_j(h')>.975/L$ write $u=\log H_j-1>L/6$. Retaining the shifted entropy debit explicitly gives
$$
 \frac{a_j}{c_j}<\frac{L}{.975 u^2}\left(1-\frac{h' u}{H_j}\right)
 \le\frac{L}{.975 u^2}(1-e^{m-u}).
$$
Indeed $h'/e=20e^{-3.5}e^{L'/6}>.60 e^{L/6}$ since $L-L'<.001$, and $u>L/6$. In particular $u>m$. Also
$$
 \sqrt{1-e^{m-u}}\le1-\tfrac12e^{m-u}\le u/U ,
$$
since the minimum of $u-m+(U/2)e^{m-u}$ is $1+\log(U/2)\ge U-m$. Combining with the exceptional-column bound in many.md gives $A<A_*(L)$ in both laws.

Here $A_*<.34$ and $L A_*<37$. For the first bound $U<L/3$ since $U(50)<13$ and $U'=(1/6+1/L)(1+1/m)<1/3$. Thus $2LU'>L/3>U$, and $A_*$ decreases. Its value at 50 is below $.331$. For $50\le L\le100$ use $U>L/6+2$ and $2394 e^{-1-L/6}<.22$ to bound $L A_*$. For $L\ge100$ use $36/.975+2394 e^{-1-100/6}<37$.

## Shell and transfer

Apply the ordered count in [fraction.md](fraction.md) with $h_0=12,\ \epsilon=.64$, and clipping, negative potential slope and $\alpha$ bound $.15$ as in many.md. Indeed $A<.34<1-\epsilon$ excludes an all-low row and the existence and support proof in shell.md works with $12$ replacing $3$. On $s\ge B/L^2$, $b=H/s>(\log s)/2\ge(L-3\log L-.001)/2>.382L$, hence $Y\ge cb(b-1)>1/.15$. At $s>12$ the same formulas as in many.md apply. At $s\le12$ take $f=16$ and $\alpha=1500 L/B<.15$. The loss bounds of fraction.md scale by 16, since they depend on $f^2$ and the high ranges alone. They give a first bound $960 L$ and a second bound $544L(1+w)/(t-2)$ where $w=(-s)_+$. The former is paid through $B/5$ while the latter is below $.001(1+w)$ thereafter. Above $B$ spend one additional unit as $(1+1500L)^2<4(.8)B/(2L+1)$ for $L\ge50$. The starting intercept is now at least $19.1$ at $0\le s\le12$ and $31.1+.85w$ below zero. This leaves at least $.8(12-s)_+$, strictly at $s=12$, sufficient since $1.15(.64)<.8$. Thus all rows saturate and the shell comparison follows.

At the stated capacity, $q_0\ge.075$ so $0\le r_0\le 40/3$ and $(r_0-1)^2\le12\phi(r_0)$ strictly off one by Taylor. If $r_0>1$ then $\phi(r_0)\le1.81(r_0-1)$ by testing the upper endpoint and using convexity. Hence $\delta\le1.81|Z|\le1.81A<.64$. If $r_0\le1$ then $\delta\le Z$ and the earlier Jensen argument applies since $.34\phi(1+.64/.34)>.36$. This proves the claimed transfer. The permutation witness fits since $A_*(L)>9/(.975L)$ by $U<L/3$.
