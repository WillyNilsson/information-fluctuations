# A larger shift in the deletion estimate

In the notation of [the uniform shifted comparison](../../uniform/shifted.tex), range 2 of its wide-comparison lemma also holds for
$$ L\ge25,\qquad 2\le h\le h_*(L)=\frac{\exp(L/2)}{2 L^{3/2}},\qquad 0\le\theta\le.6,\qquad H>12.$$
This is a change to the scalar comparison, independent of the shell. The expansion at the center still has enough margin to pay the new quadratic loss.

## Verification

We follow that proof with $u=e^{-L/2}$, so its $\varepsilon=u^2$. Away from the analytic center the only new parameter bounds needed are
$$
 hL\varepsilon\le u/(2\sqrt L),\qquad hL^2\varepsilon\le u\sqrt L/2 .
$$
Both right sides decrease here. Also $q=(hL+\theta+\varepsilon)\varepsilon\le.501u/\sqrt L$, hence $a=1-q>.99999$ and $Lq/a<.00001$. At $p\le1024$ we have $Y\le513u/\sqrt L<.001$. In the large-$p$ tail where $p<2.1L$ and $L>487$, use $Y\le1.06u\sqrt L<.001$. Elsewhere the tail estimates in the reference apply directly. There is no small-high or intermediate-tail test required since $H>12$ and $25>2.5\log1024$.

In the analytic center $p\le1.02$ gives $Y\le.511u/\sqrt L$, $(2L+1)Y/.98<.00003$ and all the earlier bounds used to derive the completed squares. In particular with $f=e^{.058L}$ the discarded constant costs are at most
$$ 1.02hL(q/a+\varepsilon f e^{.020})+q^2/(a\varepsilon)+\varepsilon L<.022,$$
using $q/a\le.502u/\sqrt L$ and $uf\sqrt L=e^{-.442L}\sqrt L<.00009$. With the reference's coefficients $b_R,b_P,b_T$ the bounds at and above 25 are
$$
 u b_R\le1.026\sqrt L,\qquad u(b_P+b_T)\le.501\sqrt L,\qquad u b_T<.0005 .
$$
For example the first left side after division by $\sqrt L$ is bounded by
$(.5+.81u\sqrt L)(2.01+1/L)+2.3\sqrt L e^{-.442L}$.
For the second use $.5+u\sqrt L+2.4\sqrt L e^{-.442L}$ after division. For the third use $1.1L e^{-.442L}$. These upper bounds decrease. Thus the loss in braces multiplied by $\varepsilon$ is at most $.27+.183 L$ since $d=.344$. This leaves a final lower bound of $.217 L-1.39>4$ on $D/\varepsilon$.

For the remaining compact variables, [root-shift.cpp](root-shift.cpp) uses the interval routines and estimate from [wide.cpp](../../uniform/wide.cpp) with one band $25\le L<\infty$ and the new upper bounds on $hL\varepsilon,hL^2\varepsilon$. The two starting boxes cover the full $p,w$ ranges and split $11/64\le r\le4$ at $r=1/2$ so that $2r-1$ has fixed sign. As in the original checker, this avoids a loss of precision in the lower price bound when the logarithmic parameter is unbounded. Only the standard analytic center is excluded. The code copies the directed primitives through the center predicate from the original, replacing the include path. It leaves some unused original checks in place. The run accepted **2,379** boxes, with **36** analytic-center boxes and a reported minimum outward lower endpoint above $4.44\cdot10^{-8}$.

~~~sh
c++ -O2 -std=c++17 -ffp-contract=off -fno-fast-math root-shift.cpp \
  $(pkg-config --cflags --libs mpfr gmp) -o /tmp/square9-root-shift
/tmp/square9-root-shift
~~~

## Consequence

For the sublevel relaxation on at most $k$ columns with $L=\log k\ge25$, the deletion estimate of [shell.md](shell.md) now holds at $h=h_*(L)$:
$$ h+E(G-h F)< B-.6/L,\qquad B=(k-1/k)/L .$$
In fact $h_*(L)>20$ so all the high-size requirements in the deduction continue to hold. The sublevel optimizer has no all-low multiplier above $h$, leaving zero error mass in the shifted count as before.
