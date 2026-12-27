# Two nearby multipliers, irrespective of price

In the [signed small-price theorem](../uniform-smallprice/smallprice.md),
replace its hypotheses on the price of $a$, condition (2) and the
lower bound on $L$ by
\[
  0<h\le .29,\qquad 0<x\le h+.036,\qquad L>1/2.
\]
Retain (1) there and the positive-price contacts on the other ordinary
indices (including $a$). The same strict conclusion holds. In the case
of an exceptional high the lower bound on $L$ follows from the
two-contact argument in that note, with no price restriction.

**Proof.** The proof of $x>h$ using the Hessian and zero-price test
applies verbatim. The third-multiplier tests at $13/32$ and retained
price tests are unchanged, as are $1<q<1.4$. None needs the upper
price estimate for $a$ once the indicated multiplier bound is given.
Write $R=.028$. We only need
\[
   0\le R(1+q)+x-qh < .218 L.
\]
Indeed the rest of the small-price proof from (8) onwards needs
only this estimate, $x\le .33$, $p_0h<.17$, the ordinary contacts
and the retained bounds. The strict upper bound follows from
$.036+2.4R=.1032<.109$.

Suppose $q(h-R)>x+R$. Then $h>R$ and
$q>(h+R)/(h-R)\ge159/131>1.21$. Test (1) at entries $1+r$ on
$a$, $1-r/q$ on 0, and ones elsewhere, with $r=.54$.
Dividing by $p_a$ gives a value strictly above
\[
 F(q,h)=r^2-(2+q(h-R)-R)\varphi(1+r)
     +r^2/q-q(2-h)\varphi(1-r/q).
\]
On $1.21\le q\le1.4$ this decreases in $h$, because
$\varphi(1+r)>\varphi(1-r/1.21)$. At $h=.29$ it is concave in $q$,
since the second derivative is
\[
  \frac{r^2}{q^3}\left(2-\frac{1.71}{1-r/q}\right)<0.
\]
At $q=1.21,1.4$ the respective values exceed $.0004,.0008$.
This contradicts (1). See [the short rational verification](close.py)
for the three logarithm tests.

