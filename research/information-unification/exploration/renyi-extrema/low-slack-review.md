# Audit of the 423-column theorem and a projection bound for all-low profiles

## Review and replays

I checked Sections 6 and 7 of [reduction.tex](extreme/reduction.tex) and the associated changes to the earlier certificates. I found one endpoint error in the original numerical check and no change to the theorem after correcting it. This is a mathematical and source review with numerical replays, outside Lean.

* The bound excluding no-slack laws uses \(B_{424}(1-1/(424\cdot1.27))\), an **increasing** function of \(B_{424}\). In the original [constants.py](extreme/constants.py) both indices in that comparison were 0. Both should be 1 for an upper bound. The following comparison \(B_{424}-B_0>.00003916\) correctly uses 0. I reran the first comparison with both indices changed in memory. It passed, as does [the corrected copy](low/corrected-constants.py).
* At a relaxed optimum the extra rows in the finite test set in [price-extension.md](all-d/price-extension.md) are legitimate. The cost multipliers are nonnegative, so the supported all-low exclusion for \(s_0\ge2\) applies whenever every cost binds. The signed inequality then excludes a reduced optimum without slack. Reduction at fixed scales suffices to conclude equality of scales for every original optimum.
* In the witness calculation the gain includes \(h(0)=-1\) for each column on the slack row. After combining terms the numerator uses \(H^2+422z^2-T-2(H\log H+422z\log z)\). The upper logarithms decrease the numerator and increase the positive cost denominator. The witness is feasible and clears the stated threshold.
* I checked the normalization \(v=R(423)\), \(\pi_i=p_i(s_i-2)/v\). The error from replacing \(v\) by \(b\) is at most \(1.2v(b-v)\), using \(0\le D_t\le1\) and \(x/(c_0\Delta)<1.2\). The correction involving \(g\) contributes at most \(.14(b-v)\). The square remainder therefore bounds each \(p_ix_i/c_0\) within .004 of 1. One bad first-coordinate mass already contributes more than the entire error. The extra knots at 74 and 89 are shared by closed intervals. Subtracting \(.00003xy\) on outer rectangles preserves the interpolation proof, and the mixed tail uses the normalized subtraction. The two-infinite tail has spare margin.
* The contraction starts on the increasing branch of \(H-s(\log H-1)\) since \(H>s\). Testing 360 and 550 gives \(\lambda>270\), then the two lower estimates on \(F\) yield \(H>440,\lambda>413\). On straight segments \(s/H\le89/440\) and \(v=-\log U\ge413/89>4.6\), including the smaller slack multiplier whenever it enters the average. The estimates on \(F'\), the variation of the low ratios, and the product term in [pressure.tex](cutoff/pressure.tex) therefore apply with the parameters used in the script. Its factor is below .65. No a priori scale-ratio bound enters this application.
* For continuation, \(k/b(k)=\ell/(1-k^{-2}-2\ell/k)\) with \(\ell=\log k\). Differentiating gives the stated one-sided second-derivative bound. The numerator of the normalized kernel is linear in \(k\) apart from the \(k/b(k)\) term, whose coefficient is nonnegative. At both ends of each node interval the increase after lowering \(b\) exceeds the chord error, even using the upper bound on the original \(b\) in the denominator of the increase. Concavity on the right uses \(g\ge0\). The price domains do not depend on the count. The script resets the node-dependent constants and clears the peak cache. The unused saturated constants in the common source do not enter the slack estimate. All 127 deletion tests use the lower endpoint in the positive numerator and upper endpoints in adverse terms.

From the review directory I ran the following commands single-threaded. The localized grid passed with 3,002 leaves and 5,009 cached peaks. Its tail passed with 3,218 boxes. The continuation output matched the saved record byte for byte.

~~~sh
cd extreme
python3 -B constants.py
python3 -B stability.py
python3 -B continuation.py | diff -u band.txt -
~~~

## An independent all-low estimate

This argument concerns a reduced saturated optimizer at \(d=425\) with the all-low row numbered 0, and a singleton high in each of 424 columns. Use the notation of [support-audit.md](support-audit.md). Write \(V\) for the gain and \(m_i=s_i-2\). Choose any set \(M\) of highs satisfying \(s_i\ge6,\lambda_i\ge3\), and define
\[
 q=1-\sum_{i\in M}p_i,\qquad I=\sum_{i\in M}p_i/m_i .
\]
Let \(E\) be any nonempty set of columns whose high rows lie outside \(M\). Other rows outside \(M\) may remain after deletion.

**Conclusion.** If the prices in \(E\) are at most nine, then
\[
 V-R(424-|E|)\le \sum_{j\in E}(b_j q+c_j I)
\]
using any applicable finite row of the following table for each high. The last row is a separate direct estimate that works for an entire set of arbitrary high sizes when all deleted prices are at most three.

| Upper limit on \(H_j\) | \(b_j\) | \(c_j\) | Scalar price coefficient \(\eta_j\) |
|---:|---:|---:|---:|
| \(e\) | .172 | .207 | .4543 |
| 3 | .188 | .263 | .450 |
| 3.5 | .212 | .369 | .442 |
| 4 | .234 | .482 | .435 |
| 5 | .270 | .728 | .424 |
| 6 | .296 | .991 | .415 |
| 8 | .325 | 1.620 | .410 |
| Any | .325 | 1.230 | at most .410 |

In particular two deleted columns require loss **greater** than \(.10866916\), by the lower witness \(B_{424}\), the upper bound on \(R(423)\) and the strict deletion increment for \(R(423)-R(422)\). Thus if \(q\le.22\) and \(I\le.02\), at most one high can be at most 3.5. Such highs automatically have price below 3 by \(s>(H-1/H)/\log H\). With \(q\le.125\) and \(I\le.011\), at most one price can be at most 3, regardless of high sizes. These are conditional statements. The argument does not prove these limits on \(q,I\) for every optimizer.

### Recovering the cost after deleting columns

For each retained row \(i\in M\) let \(C_i=\sum_{j\in E}a_j\varphi(r_{ij})\) be the saved cost. Increase its high \(H_i\) to \(H'_i\) with
\[
 a_i(\varphi(H'_i)-\varphi(H_i))=C_i .
\]
Split this row between \(H'_i\) and zero in coordinate \(i\), with fractions \(H_i/H'_i\) and \(1-H_i/H'_i\), keeping all other retained coordinates fixed in both copies. Every mean is preserved. The high exceeds 9 since \(2(9-1)-6\log9<3\) and the high equation has only one root above one for positive price. Thus the zero copy also respects the relaxed budget. Unlimited finite support is allowed in \(R\). No other rows need to change.

The gain increase on that row, before weighting by \(p_i\), is
\[
 a_i H_i\left[\frac{h(H'_i)+1}{H'_i}-\frac{h(H_i)+1}{H_i}\right]
 \ \ge\ C_i\,\frac{H_i-2}{\log H'_i},
\]
since \((h(r)+1)/r=r-2\log r\). The last factor is at least \(m_i/2\), as follows.

Let \(f(v)=\varphi(e^{-v})=1-(1+v)e^{-v}\). At a deleted price \(\lambda\le9\), write \(v_i=-\log U(\lambda,s_i)\) and \(v_0=-\log U(\lambda,s_0)\), allowing \(v_0=\infty\). The entry equations give \(v_i\le\lambda/m_i\), \(v_0\ge\lambda/2\). The ratio \(f(\lambda/m_i)/f(\lambda/2)\) is increasing in \(\lambda\) since the ratio of derivatives \(4e^{\lambda(1/2-1/m_i)}/m_i^2\) is increasing. Also \(f(v)\le.30v\). Indeed \(vf'(v)-f(v)=(1+v+v^2)e^{-v}-1\) increases up to 1 and decreases thereafter, and remains positive at 1.78. At the maximum of \(f(v)/v\) the ratio is \(v/(1+v+v^2)\), below .30 for \(v\ge1.78\). Consequently
\[
 \frac{f(v_i)}{f(v_0)}
 \le\frac{f(9/m_i)}{f(4.5)}\le\frac{2.88}{m_i}.
\]
Use the cost equality at row 0 and the hypothetical low replacement on row \(i\). With \(L_j=U(\lambda_j,s_0)\), all terms on the left are nonnegative in
\[
 \sum_j a_j[\varphi(L_j)-\varphi(U(\lambda_j,s_i))]
 =a_i[\varphi(H_i)-\varphi(U(\lambda_i,s_i))].
\]
The ratio of each saved cost to the corresponding difference on the left is at most \(2.88/(m_i-2.88)\). Hence \(C_i\le2.88a_i\varphi(H_i)/(m_i-2.88)\). Since \(\varphi(H)/H\) increases and \(-m\log(1-2.88/m)\) decreases for \(m\ge4\),
\[
 m_i\log H'_i\le m_i\log H_i-4\log(.28)
 \le 2(H_i-1)-3-2\log H_i-4\log(.28)<2(H_i-2).
\]
This proves the claimed recovery.

### Scalar prices

Write \(H=1+x,\ F=\varphi(H)\). For each finite row in the table choose \(d=\eta F\). The scalar checks below establish
\[
 h(H)-dx\le bF,\qquad W(d,2)\le bF,\qquad d^2/F\le c .
\]
Subtract \(d(r-1)\) on that column before averaging, which costs nothing by balance. All rows outside \(M\) contribute at most \(bF\) each. A row \(i\in M\) has entry \(1-z\) in this column, and the recovered gain allows the estimate
\[
 h(1-z)+dz-\tfrac12 m_i\varphi(1-z)
 \le dz-m_i z^2/4\le d^2/m_i .
\]
Multiply by \(a_j\), use \(a_jF\le1\), and sum. This proves the finite-row claims. Independently of the recovery, \(z\le\lambda_j/m_i\) gives the direct coefficient \(\eta\lambda_j\) in place of \(c_j\). The direct proof also applies when some deleted prices exceed three, using their actual prices in that coefficient.

Here are details of the scalar check. The high inequality is equivalent to \(D_b(x)=x/F-(2+b)/x\le\eta\). Its derivative is \((2+b-R(x))/x^2\), where \(R(x)=x^2(x-\log H)/F^2\) increases. Indeed the derivative sign of \(R\) reduces to
\[
 x^2 F-2H(x-\log H)^2\ge0 .
\]
As a series in \(\ell=\log H\), the constant term vanishes and for \(n\ge1\) the coefficient times \(n!\) is
\[
 3^{n-1}(n-9)+2^n(n+7)-(2n^2+n+5).
\]
It vanishes through 5, is positive at 6, 7 and 8, and positive thereafter. Thus the maximum of \(D_b\) occurs at the upper endpoint or at the unique crossing checked below. For the low inequality, convexity and \(W(0,2)=0\) give the worst ratio \(W(\eta F,2)/F\) at the largest \(F\). Use \(W(d,2)=d-z^2\) at its maximizing deficit and the increasing relation \(d=-2(\log(1-z)+z)\). The script tests a lower bound on that deficit.

For the unrestricted row use the finite row through 8. Above 8 take \(b=.325,\ d=x-(2+b)F/x\). Then \(d/F\le.410\) by the same derivative argument, and \(d\) increases since \(d'=1-(2+b)(x-\log H)/x^2>0\). Put \(D=d-bF\). Its derivative is \(d'-b\log H\), positive through \(8\le H\le10\) since \((x-\log H)/x^2\) decreases. For \(H\ge10\) the function is concave as \(D''\le(2+b)/x^2-b/H<0\), using \(\log H\ge (H-1)/H\). Through 10, \(D\le D(10)<.82\) in high-coordinate notation and the maximizing deficit exceeds .91. From 10 onwards the tangent at 14 gives \(D<.935+.004<.97^2\), and the deficit exceeds .97. This proves \(W(d,2)\le bF\). Using the direct estimate gives \(3(.410)=1.23\).

### Reproducible rational checks

I ran this block with Python from the review directory. All checks passed. The first upper endpoint is rounded up from \(e\).

~~~python
from fractions import Fraction as Q
import sys
sys.path.insert(0,'all-d')
from crossover import lo,hi,require
def phi(x,log):
    return (1+x)*log(1+x)-x
def R(x,log):
    return x*x*(x-log(1+x))/phi(x,log)**2
require(lo(Q('2.718282'))>1)
data="""2.718282 .172 .4543 .5314 .207
3 .188 .45 .58275 .263
3.5 .212 .442 .6585 .369
4 .234 .435 .716 .482
5 .270 .424 .79 .728
6 .296 .415 .83 .991
8 .325 .410 .91 1.620"""
for row in data.splitlines():
    H,b,d,z,c=map(Q,row.split())
    x=H-1
    if R(x,lo)<2+b:
        a=u=x
    else:
        a,u=Q(1),x
        require(R(a,lo)<2+b<R(u,hi))
        for _ in range(24):
            t=(a+u)/2
            if R(t,lo)<2+b:
                a=t
            else:
                require(R(t,hi)>2+b)
                u=t
    require(u/phi(a,lo)-(2+b)/u<d)
    require(-2*(lo(1-z)+z)<d*phi(x,lo))
    require(z**2>(d-b)*phi(x,hi))
    require(d**2*phi(x,hi)<c)
b=Q('.325')
def d(x,log):
    return x-(2+b)*phi(x,log)/x
def D(x):
    return d(x,lo)-b*phi(x,lo)
def G(x,log):
    return 1-(2+b)*(x-log(1+x))/x**2-b*log(1+x)
require(1-(2+b)*(7-lo(8))/49-b*hi(10)>0)
require(D(9)<Q('.82') and D(13)<Q('.935'))
require(Q('-.001')<G(13,hi) and G(13,lo)<0)
for x,z in [(7,Q('.91')),(9,Q('.97'))]:
    require(d(x,hi)>-2*(lo(1-z)+z))
require(hi(9)<Q('2.2') and lo(9)>2)
v=Q('1.78')
require(lo(1+v+v*v)>v and v/(1+v+v*v)<Q('.30'))
require(hi(89)<Q('4.5') and Q('2.7')/(1-Q('5.5')/89)<Q('2.88'))
require(-4*lo(Q('.28'))<1+2*lo(9))
print('All scalar deletion checks passed.')
~~~
