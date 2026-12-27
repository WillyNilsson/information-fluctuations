# An explicit input-side comparison beyond the symmetric join

Take $d\ge425$, $L=\log d$, $n=d-1$, and a channel with $d$ inputs and at most $d$ outputs. Let the capacity-achieving prior satisfy
$$ |dp_i-1|\le .06/L\quad\text{for all }i. $$
Write $\eta$ for the symmetric channel's error at the same capacity and $M_s$ for its second likelihood moment. For $1/d\le\eta\le2/d$ we obtain
$$ M_s-M_2\ \ge\ .1\lambda\sum_i(dp_i-1)^2,\qquad
\lambda=2(v-l)/\log(v/l),\quad v=1-\eta,\quad l=\eta/n. $$
Equality requires the symmetric channel up to relabeling. The [upper arc theorem](../uniform-transition/full.tex) treats smaller errors without a prior assumption. Here the square output budget matters. This estimate does not require the output distribution to be near uniform.

## Localization by counting

Put $x_i=dp_i$, $a_i=x_i-1$, $\beta_i=1/x_i$, $S=\sum a_i^2$, $\delta=L-C$ and $Q=1/\lambda$. We have
$$\delta\le(2/d)(2L+1-\log 2)<.059,\quad Q\le1.005L,\quad .99\le x_i\le1.01.$$
The first bound decreases from $d=425$. The second uses $v/l\le d^2$ and $v-l\ge1-2/n$.
Write $u$ for the random posterior under the output law. On input $i$, the mean of $-\log u_i$ is $\delta-\log x_i$ by equality of active row divergences. Thus some output has $u_i\ge x_i e^{-\delta}>.93$. These outputs must be distinct. Consequently every output has a different high coordinate $h$, with $\epsilon=1-u_h<.07$. The probability $q_h$ of the output assigned to $h$ is at most $p_h/.93<1.09/d$.

## Exact reciprocal weights

Set $b(t)=t(1-t)$, $H(t)=-t\log t$, $\theta=dl+\lambda\log v$, $g=b-\lambda H-\theta t$ (the last term means the function $t\mapsto\theta t$). Then $g(v)=g(l)=m=-vl$ and $g'(v)=g'(l)=s=\lambda-v-l$ with $|s|<1$. Since $d E H(u_i)=x_i(\delta-\log x_i)$ and $d-M_2=d E\sum\beta_i b(u_i)$, subtraction at the symmetric design gives
$$M_s-M_2=d E\sum_i\beta_i(g(u_i)-m)-\lambda\sum_i\log x_i+dm\sum_i(\beta_i-1).$$
The last two terms together are at least $.45\lambda S$: use $-\sum\log x_i\ge S/(2\cdot1.01^2)$, $\sum(\beta_i-1)=\sum a_i^2/x_i$ and $Qdvl\le2.01L/n<.03$.

## Cost of changing the posterior

Write $J(t,y)=t\log(t/y)-t+y$, $J_0=\sum_{i\ne h}J(u_i,l)$. Expansion at $y=v$ for the high and $y=l$ elsewhere gives
$$g(t)-m=s(t-y)+\lambda J(t,y)-(t-y)^2.$$
By the log-sum inequality $J_0\ge J(\epsilon,\eta)$. The ratio $(t-y)^2/J(t,y)$ is increasing in $t$ by the integral Taylor remainder. At $.07$ it is at most $.07/(\log(.07/y)-1)$ for the small reference values used below. Hence
$$ Q(\epsilon-\eta)^2\le .26J_0,\qquad Q\sum_{i\ne h}(u_i-l)^2\le .056J_0.$$
Indeed the denominators are at least $L-4.36$ and $2L-4.36$ respectively since $l\le2.01/d^2$, and the resulting ratios are largest at $L=6$. Dropping the nonnegative high divergence and using $1/1.01-.316/.99>.65$ yields
$$\sum_i\beta_i(g(u_i)-m)\ge .65\lambda J_0+\sum_{i\ne h}s(\beta_i-\beta_h)(u_i-l).$$

For $z=-Qs(\beta_i-\beta_h)/.65$ we have $|z|\le1.005\cdot.12/(.65\cdot.99^2)<.19$. By convex conjugacy,
$$J(t,l)-z(t-l)\ge-l(e^z-1-z)\ge-.55lz^2,$$
where the last estimate follows from the exponential series for $|z|\le.19$. Averaging gives
$$d E\sum_i\beta_i(g(u_i)-m)\ge
-\lambda\,\frac{.55}{.65}Q^2 l\cdot1.09\sum_{h,i}(\beta_i-\beta_h)^2.$$
The sum is at most $2d S/.99^4$ and $Q^2ld\le2(1.005)^2 L^2/n<.176$ by monotonicity from 425. Thus the loss is less than $.34\lambda S$ for $S>0$, proving the estimate strictly there. At $S=0$ the displayed lower bound before conjugacy forces $J_0=0$ on every output for equality. All posterior lows are then $l$, and their mean forces uniform output masses, giving the symmetric design.

This is a written argument. It excludes all better square competitors in this error range whose active input law satisfies the displayed restriction. It gives no such exclusion for strongly unequal priors.
