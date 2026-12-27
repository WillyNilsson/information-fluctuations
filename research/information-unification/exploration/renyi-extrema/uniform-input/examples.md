# Counterexamples to the permutation coefficient for 3 through 73 inputs

For an input law \(p\) attaining Shannon capacity \(C\), write \(Q=pW\) and
\(\chi^2=\sum_{ij}p_iQ_j(W(j\mid i)/Q_j-1)^2\). Put
\(B_d=d(d-2)/((d-1)\log(d-1))\).
The proposed upper bound \(\chi^2\le B_d C\) fails at all sufficiently small positive capacities for each integer \(3\le d\le73\). These witnesses use only \(d\) outputs. No unlimited-output hypothesis is needed to obtain the strict improvement.

## A direct example with three inputs

Use the prior \((1/8,7/16,7/16)\) and, for \(u>0\) small, the rows
\[
 \left(8u,\frac{1-8u}{2},\frac{1-8u}{2}\right),\quad
 \left(0,\frac{1+x}{2},\frac{1-x}{2}\right),\quad
 \left(0,\frac{1-x}{2},\frac{1+x}{2}\right).
\]
The output probabilities are \(u,(1-u)/2,(1-u)/2\). Let \(C=D_{\rm bin}(8u\Vert u)\), in nats. Choose \(x\in(0,1)\) by
\[
 [(1+x)\log(1+x)+(1-x)\log(1-x)]/2=C+\log(1-u).
\]
This is possible since \(C=u\varphi(8)+O(u^2)\), where \(\varphi(8)=24\log2-7>1\), and the function of \(x\) increases continuously from 0 to \(\log 2\). Each row's divergence to the specified output is \(C\), so the prior attains capacity. Indeed changing the prior subtracts the divergence of its new output to the stated output from \(C\).

Directly
\[
 \chi^2=\frac{7u+(7/8)x^2}{1-u},\qquad
 \lim_{u\downarrow0}\chi^2/C
 =\frac74+\frac{21}{4\varphi(8)}
 >\frac94>\frac3{2\log 2}=B_3 .
\]
Use \(2/3<\log 2<.7\) and \(x^2=2u(\varphi(8)-1)+O(u^2)\). The positive capacities attained on a small interval in \(u\) include a whole interval above zero by continuity.

## The other dimensions

Take \(k=d-2\). The equal-scale witness of [the relaxed proof](../uniform-small/relaxation.md), Section 4, has \(k\) high rows of mass \(p\) and a slack row of mass \(q=1-kp\). Its ratios on the high rows are the cyclic shifts of \((H,u,\ldots,u)\) and on the slack row all entries equal \(L\). Put \(D=\varphi(H)+(k-1)\varphi(u)\) and \(D_0=k\varphi(L)<D\).

Use the first \(k\) outputs with probabilities equal to those ratios times \(\epsilon>0\), and two final outputs. Each high row splits its remaining probability equally. Divide the slack row into two inputs of mass \(q/2\) each and split their remaining probabilities in fractions \((1\pm x)/2\) with opposite signs. The output law is \(\epsilon\) on each first output and \((1-k\epsilon)/2\) on the last two, by the witness mean conditions. The high-row divergence is \(C=\epsilon D+O(\epsilon^2)\). The other divergence at \(x=0\) is \(C_0=\epsilon D_0+O(\epsilon^2)\). Choose \(x\) by setting the same increasing function as in the three-input example to \((C-C_0)/(1-k\epsilon L)\). This exactly equalizes the divergences and gives \(x^2=2\epsilon(D-D_0)+O(\epsilon^2)\). Consequently
\[
 \lim_{\epsilon\downarrow0}\chi^2/C
 =\frac{kp[(H-1)^2+(k-1)(u-1)^2]+qk(L-1)^2+2q(D-D_0)}D
 =E_k
\]
by the gain identity of that witness. Again continuity gives every sufficiently small positive capacity.

For a reproducible arithmetic check, the following Python 3 code uses the directed integer enclosures in [the witness log](../uniform-small/all.log). To enclose \(\log(t)\), reduce to an integer power of two and an argument in \([1,2]\), then bound the remaining positive \(\operatorname{atanh}\) series by a geometric tail.

~~~python
from fractions import Fraction as Q
from pathlib import Path

def lower(z):
    return 2 * sum(z**(2*i+1) / (2*i+1) for i in range(12))

seen = []
for line in Path("../uniform-small/all.log").read_text().splitlines():
    if not line or not line[0].isdigit():
        continue
    k, low, high = map(int, line.split()[:3])
    d = k + 2
    if d > 74:
        break
    t = d - 1
    j = t.bit_length() - 1
    a = j * lower(Q(1,3)) + lower(Q(t-2**j,t+2**j))
    b = a + Q(2*(j+1),25*3**25)*Q(9,8)
    f = Q(d*(d-2),t)
    if d < 74:
        assert Q(low,10**9) - f/a > Q(719,10**6)
    else:
        assert f/b - Q(high,10**9) > Q(730,10**6)
    seen.append(d)
assert seen == list(range(3,75))
~~~

The lower margin is smallest at \(d=73\), where it exceeds .000719. At \(d=74\) this witness falls short by more than .000730. These examples do not give an upper bound for unlimited outputs.
