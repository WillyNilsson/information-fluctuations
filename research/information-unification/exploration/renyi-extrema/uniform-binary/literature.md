# Binary channels at capacity — evidence on prior work

**Scope.** I compared [binary.tex](binary.tex) and [threshold.tex](threshold.tex) with the sources below. The essential distinction is the potentially **nonuniform Shannon-optimal prior** \(P\). The moment is \(M_\alpha=\mathbb E_{P\otimes Q}R^\alpha\), with \(Q=PW\) and \(R=W/Q\). Set \(c(x)=[(1+x)\log(1+x)+(1-x)\log(1-x)]/2=C\) in nats.

## Direct overlap

- [Guillén i Fàbregas, Land and Martinez, *Extremes of Error Exponents*, p. 4](https://arxiv.org/pdf/1212.1098#page=4) give the same BEC and BSC dispersion extremes for binary-input memoryless **symmetric** channels. Equations (32)–(33) and the discussion also overlap with the moments. For \(0<\rho<1\), their \(F(\rho,1)=\mathbb E_{\rm joint}R^{-\rho}=M_{1-\rho}\).
- [Asoodeh, Alajaji and Linder, Remark 1](https://arxiv.org/pdf/1510.02330#page=2) give \(\rho_m^2=\chi^2=M_2-1\) when either random variable is binary. For symmetric channels, [Roozbehani and Polyanskiy, Lemma 2(3)](https://people.lids.mit.edu/yp/homepage/data/ldmc2.pdf#page=17) compare channels at fixed \(\chi^2\)-capacity \(\eta\) in less-noisy order. Comparing Shannon capacities immediately gives \(c(\sqrt\eta)\le C\le\eta\log2\), exactly the two order-two bounds.
- I checked [Nilsson’s v4 manuscript](https://certxiv.org/abs/certxiv%3A2612.00086v4) in `work/dec26-review/086.txt`. Proposition 3.3 and Corollary 3.4 already give the binary alphabet-budget upper tangent and sharp slope \(t(1+t)\) for \(M_{1+t}\), \(0<t\le1\), using a BSC. The new comparison gives the entire curve and permits arbitrary finite output size. [The variance paper](https://certxiv.org/abs/certxiv%3A2612.00076v2) studies a different regime, growing alphabet size at fixed capacity.

## Nearby results with different objectives

[Kesal, Corollary 1 and Theorem 2](https://arxiv.org/pdf/1710.06908#page=2) already extends an extremal comparison to asymmetric binary-input channels. Its Bhattacharyya parameter compares the two rows directly, whereas \(M_{1/2}\) compares the joint and product laws. [Hirche, §§2–3.1](https://arxiv.org/pdf/2508.19951) studies symmetric-output channels and Sibson and Arimoto information.

[Guo, Theorem 2.1 and (2.2)](https://arxiv.org/pdf/2611.02392#page=2) gives \(I\le c(\sqrt{s^*})\) for binary pairs with fixed-prior KL contraction coefficient \(s^*\). Combining that result with the draft at capacity yields the useful sandwich \(\rho_m^2\le x^2\le s^*\) for two inputs and two outputs. Only the right inequality comes from Guo.

## Why the prior matters

Here is a separate calculation for this review. With any uniform maximizing prior, put \(u=|2P(1\mid Y)-1|\), \(a=1+u,\ b=1-u,\ q=\alpha-1\). Then \(C=\mathbb E_Q c(u)\) and \(M_\alpha=\mathbb E_Q F(u)\) for \(F=(a^\alpha+b^\alpha)/2\). The derivative of \(F''/c''\) is
\[
 \frac{\alpha q}{2}\big[qab(a^{q-2}-b^{q-2})-(a^q-b^q)\big].
\]
It is negative for \(0<u<1,\ -1<q\le2,\ q\ne0\) by signs. For \(2<q\le3\), negativity follows from \(q\sinh((q-2)v)<\sinh(qv)\), since \(v=\frac12\log(a/b)>0\) and \(\sinh z/z\) increases. As both first derivatives vanish at zero, \(F'/c'\) is a decreasing weighted average of \(F''/c''\). Thus \(F\circ c^{-1}\) is concave, giving both bounds by Jensen and the endpoint chord through order **four**. For \(q>3\) the derivative above is positive near zero, so a flagged equal mixture of BSCs of capacities \(0,2C\) beats the BSC at small \(C\). Hence the earlier obstruction at \(8/3\) genuinely requires nonuniform input.

**Limits.** Searches covered dispersion, maximal correlation, contraction, Z-channels, Rényi information combining and the \(8/3\) threshold. I found no matching general-prior theorem for the curvature class, two-output Z-channel minimum, or exact upper cutoff. This targeted search cannot establish priority or exclude equivalent formulations under different names. The initial drafts left the sharp lower cutoff open. The subsequent [complete lower envelope](../uniform-moments/sharp.tex) identifies it at order approximately 4.717895. Order five already fails even with a uniform prior, since the BSC slope at zero is \(20<15/\log2\), the BEC slope.
