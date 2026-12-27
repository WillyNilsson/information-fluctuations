# One common output is forced uniformly far below full capacity

Conditional exploratory deduction from the [shifted comparison](../uniform/shifted.tex) and its multiplier inputs. The [fixed-dimension theorem](../uniform-finite/positive.tex) already proves an exact initial line for every fixed $d\ge425$ on some interval. Here dimensions may grow arbitrarily fast compared with $1/C$. All logs are natural.

Suppose $d\to\infty$ and a square channel at a Shannon-optimal prior attains $M_2\ge1+B_{d-1} C$ with $0<C=o(\log d)$. Then after discarding unused symbols it has exactly $d$ outputs. One output has $q_0=1-O(C/\log d)$. All the others have very large likelihood maxima, at least $d^{1/7}$, and total probability $O(C/\log d)$. Uniformly on every active input row, their total probability is $O(C/\log\log d)$ and they account for $1-O(1/\log\log d)$ of the row's divergence as a fraction of $C$. This does not yet show that the common output is exactly independent.

## Shifted relaxation

Write $k=d-2$, $L=\log k$, $h=20\exp((L-15)/6)$, $\varphi(r)=r\log r-r+1$. In the relaxation with at most $k$ columns, means one and each row's cost $\sum a_j\varphi(r_j)\le1$, we claim
$$ h+\sup E\sum a_j[(r_j-1)^2-h\varphi(r_j)]< B_{k+1}-.6/L.$$
Here is how to apply the shifted comparison to this different objective. Attainment and the compatible support argument of [the relaxation proof](../uniform-small/relaxation.md) apply with 2 replaced by $h$. Indeed discarded scales at zero or infinity give vanishing upper gain, the constant law is feasible, and a fresh column with a sufficiently large high gives strict growth by the usual appended-row argument (for fixed $h$ the gain is asymptotic to $1/\log H$ versus losses $O_h(1/H)$). The test-weight constraint qualification is unchanged. Prices are positive since replacing any low by one improves a nonpositively priced term, zeros can be increased, and each high requires saturation by strict convexity in its cost. Stationarity gives $s_i\ge h$ and $2(H-1)-s_i\log H=\lambda_j>0$, so $H>12$ for all large dimensions. The scale equations give the same $P,P'$ identities and mean multiplier equal to the displayed objective including $h$.

Every row with $s_i>h$ has a high. Otherwise a binding all-low row exists. The argument using $Q(s)$ in Section 3 of the relaxation proof applies verbatim with $s-2-V$ replaced by $s-h-V$ where $V$ is the unshifted gain. At a minimum-price column it yields $\lambda\le s-2$ at each high. At one of these highs $H+u-s\le P/P'\le\lambda$, impossible for $H>12$ as shown there. Thus range 2 of the wide comparison lemma and the shifted count in the shifted paper apply with $e=0$, $\theta=.6$. The strict count contradicts $k c=b$ if the asserted bound fails.

## Deleting two outputs

Set $a_j=q_j/C$, $r_{ij}=W_{ij}/q_j$ and $H_j=\max_i r_{ij}$ over active inputs. The full row costs are one. Pad unused output columns with zero scale and likelihood one. The shifted gain in every pair of columns must exceed $.6/L$ by the relaxation applied after deletion. Consequently all but at most one column have gain above $.3/L$. For each of these columns $H_j>h/2\ge d^{1/7}$ eventually, since $(r-1)^2\le2\max(1,r)\varphi(r)$.

For such a column put $c_j=a_j E\varphi(r_j)$. Using the increasing quotient $(r-1)^2/\varphi(r)$ (by the integral Taylor formula), we obtain
$$
 .3/L < c_j H_j/(\log H_j-1),\qquad a_j\le1/\varphi(H_j).
$$
Hence $a_j/c_j=O(L/\log^2 H_j)=O(1/L)$. Summing gives $\sum_{\rm good}a_j=O(1/L)$. Since all scales sum to $1/C$, there must be exactly one exceptional column, and it has positive probability $q_0=1-O(C/L)$. Thus no padded column remains.

For a fixed row put $A=\sum_{\rm good}a_j$, $R=\sum_{\rm good}a_jr_{ij}$. Jensen gives $R\log(R/A)-R+A\le1$, so $R=O(1/\log L)$ uniformly. The common ratio satisfies $r_{i0}-1=C(A-R)/q_0$. Since $\varphi(t)\le(t-1)^2$, its normalized cost is at most $C(A-R)^2/q_0=O(1/\log L)$ by $CR\le1$ and $CA=o(1)$. This proves the claimed structural restriction. In particular every active row has a high among the remaining columns since otherwise its cost there would be at most $A=o(1)$.

The remaining difficulty is to convert near-saturation to exact saturation while preserving every mean and keeping the value at least as large. A rowwise expansion around ratio one can violate nonnegativity on small cells, so that shortcut cannot be assumed.
