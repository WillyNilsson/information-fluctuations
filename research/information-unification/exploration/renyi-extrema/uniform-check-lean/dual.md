# From unlimited outputs to full-rank systems of contacts

This note supplies the compactification, a basis reduction, the dual at a full basis and the missing case where all cost multipliers are at least two but a quadratic direction is used. It also gives the interface with the signed case. Throughout, \(d\) counts active inputs, with an overall input budget \(b\). All orders here are two. We use \(\varphi(r)=r\log r-r+1\), continuously extended to zero.

## 1. The cone and why a maximum suffices

For positive masses \(p_i\) of sum one use columns of either of these forms.

| Column | Constraint | Cost vector \(c_i\) | Return \(w\) |
| --- | --- | --- | --- |
| Ordinary \(r\ge0\), \(r\ne\mathbf1\) | \(\sum p_i r_i=1\) | \(\varphi(r_i)\) | \(\sum p_i(r_i-1)^2\) |
| Quadratic \(v\ne0\) | \(\sum p_i v_i=0\) | \(v_i^2\) | \(2\sum p_i v_i^2\) |

An admissible system is a finite sum of columns with positive scales \(a_j\) such that \(\sum_j a_j c_{ij}=1\) on each row. Maximize \(V=\sum_j a_j w_j\) over all these choices with \(2\le d\le b\). Each admissible channel with Shannon capacity \(C>0\), used at an optimal prior, yields such a system with \(r_{ij}=W_{ij}/q_j,\ a_j=q_j/C\), after removing unused symbols and constant columns. Its return is \((M-1)/C\).

Conversely, an admissible system with \(m\) ordinary and \(\ell\) quadratic columns gives the rare scales of a profile and centered vectors with coordinates \(\sqrt{a_j}v_{ij}\) from the quadratic columns. It yields the same coefficient in the limit of actual channels with the original input count and at most \(m+\ell+1\) outputs. This is the profile realization of [the dimension proof](../uniform/classification.tex), Section 2, using \(m+\ell\) in place of its output dimension minus one. Its small change of the prior is permitted because we optimize the prior too. Thus the cone gives the sharp constant over all positive capacities and finite output counts at this input budget.

**Reduction at fixed masses.** If the active cost vectors are dependent, choose a nonzero null vector. It has both signs, since every generator has at least one positive cost and no negative costs. Orient the null vector to give nonnegative derivative of the return and increase its coefficient until a scale first vanishes. Continued reduction leaves at most \(d\) independent columns and cannot decrease the return. In particular at a global maximum every such step preserves the return. [Basis.lean](Basis.lean), theorem `endBasis`, proves this reduction even for a square or narrow dependent family.

**Compactification including varying masses.** It suffices to take a maximizing sequence of systems after this reduction. The returns are bounded. Indeed the profiles just described, with zeros added, are feasible in dimension \(b+1\), so \(V\le K_1(b+1)\). Equivalently a crude bound follows by estimating each of at most \(b\) columns separately. Take a subsequence with a fixed input count and a fixed count of each kind of column. Pass to limits of the masses and to extended limits of the ordinary scales. Retain the indices of strictly positive limiting mass.

* Absorb the square root of each quadratic scale in \(v\). Its components are bounded by one, so each such column has a convergent subsequence. Its restricted limit has mean zero and the correct limiting return.
* On an ordinary column with \(a\to a_*\in(0,\infty)\), all entries are bounded by \(a\varphi(r_i)\le1\), and continuity gives a limiting ordinary column or a constant column of zero cost.
* For \(a\to0\), the entries on retained indices are bounded by \(1/p_i\). Their costs therefore vanish after multiplication by \(a\). Even over the discarded indices, the entire column return is at most \(a(H-1)\) with \(H=\max_i r_i\), by the mean and \(r_i^2\le Hr_i\). This tends to zero by \(a\varphi(H)\le1\) and \(H/\varphi(H)\to0\) at infinity.
* For \(a\to\infty\), all entries approach one. Put \(v_i=\sqrt{a/2}(r_i-1)\). These vectors stay bounded by \(\varphi(1+x)\sim x^2/2\), have mean zero, and give the correct return exactly. Their squared components differ from the ordinary costs by \(o(1)\). Extract a limit and keep its quadratic column if nonzero.

The retained rows still have unit cost. At least two rows remain since on a single row every balanced column has zero cost. Delete zero columns and **reduce again at the retained masses**. This produces a maximum with \(d\) active inputs and \(m+\ell\le d\) independent columns. No lower bound on the masses in the original sequence was needed.

If \(m+\ell\le d-1\), the system is directly a profile in dimension \(d\), hence \(V\le K_1(d)\). In the other case the cost matrix is square invertible, with all \(d\) scales positive. For \(d=2\) the binary-input bound in [binary.tex](../uniform-binary/binary.tex) and channel realization already give \(V\le2\). For \(d\ge424\) the bound \(V\le K_1(d+1)=B_d\) follows directly from the dimension proof. Thus only full bases with \(3\le d\le423\) require an additional argument. One can include \(d=424\) as an overlap. In this entire finite range \(V\le K_1(d+1)\le K_1(425)<70\).

## 2. A dual and a row identity at a maximizing full basis

Solve for the unique real \(s_i\) with \(\sum_i p_i s_i c_{ij}=w_j\) for the \(d\) basis columns. The positivity of \(p_i\) and the invertible cost matrix give uniqueness. Then
\[
 V=\sum_i p_i s_i,\qquad
 \sum_i p_i[(r_i-1)^2-s_i\varphi(r_i)]\le0
   \quad (\sum_i p_i r_i=1,\ r\ge0), \tag{1}
\]
\[
 \sum_i p_i(s_i-2)v_i^2\ge0\quad (\sum_i p_i v_i=0).           \tag{2}
\]
Indeed add any balanced column with small positive scale and solve for all old scales. They stay positive by continuity, and the change in the return is the new scale times the new column's return minus its dual cost, with that scale multiplying both terms. The number of columns in this comparison may exceed \(d\) because the original maximum was over all finite systems. This argument needs neither a uniform interior radius in \(p\) nor a separate supporting-plane theorem. The algebra from full basis to supporting vector is proved in [Dual.lean](Dual.lean), theorem `basisDual`. Equality holds on each selected column of the relevant type.

At an ordinary contact, transferring weight between two positive entries shows that \(2(r_i-1)-s_i\log r_i=\lambda_j\) at all positive entries, defining a price also in the case of one positive entry. At a quadratic contact, first variation in mean-zero directions gives \(2(2-s_i)v_{ij}=\mu_j\) constant across inputs.

Vary \(p\) in both directions in the open simplex. Preserve the means by adjusting a single **positive** entry of each ordinary column and one entry of each quadratic direction. Keep any initial zeros fixed. Solve again for the scales, which remain positive and differentiable. Subtract the cost constraints weighted by the original \(p_i s_i\), the ordinary means \(\sum_i p_i(r_{ij}-1)\) weighted by the original \(a_j\lambda_j\), and the quadratic means weighted by the original \(a_j\mu_j\). Differentiating at the original point eliminates every scale derivative by dual contact and every changing entry derivative by stationarity. The remaining partial derivatives in \(p_i\) must all coincide. Averaging against the original masses gives the common value in the following identity.
\[
 \sum_{j\ {\rm ordinary}} a_j\big[(r_{ij}-1)^2-\lambda_j(r_{ij}-1)\big]
 +\sum_{j\ {\rm quadratic}} a_j\big[2v_{ij}^2-\mu_j v_{ij}\big]=V
 \quad\text{for each }i.                                      \tag{3}
\]
The term \(-\mu_j v_{ij}\) matters for signed multipliers. Fixed-mass optimality alone does not give (3).

## 3. No quadratic column is possible if all \(s_i\ge2\) at a full basis

Each ordinary contact has **positive price and exactly one high**. In fact no entry can be zero by the infinite right derivative there and the availability of a positive entry for the compensating transfer. Some entry is below one and some entry exceeds one. A subunit entry gives \(\lambda>0\) by \(-\log r>1-r\), hence no entry equals one. At fixed \(s\ge2,\ \lambda>0\) the low is the unique maximizer on \([0,1]\) of
\[
  f_s(r)=(r-1)^2-s\varphi(r)-\lambda(r-1).
\]
Its value is positive by \(f_s(1)=0,\ f_s'(1)=-\lambda\). A high is the unique stationary point on \((1,\infty)\), where the derivative of \(2(r-1)-s\log r\) is strictly positive. Two highs contradict the second variation transferring mass between them.

Assume a quadratic column occurs. Put \(Z=\{i:s_i=2\}\). By (2) every active quadratic direction is supported on \(Z\), so \(|Z|\ge2\) and its price is \(\mu_j=0\). For any centered direction supported on \(Z\), apply (1) at \(r_i=1+\epsilon v_i\) for both signs of small \(\epsilon\). The quadratic coefficient vanishes, and hence so does the cubic coefficient \(\sum_i p_i v_i^3/3\). Testing pairs forces all masses on \(Z\) equal. Testing \((1,1,-2)\) excludes three indices. Thus \(Z\) is a pair of equal masses and every quadratic column has opposite coordinates on that pair and zeros elsewhere. Independence leaves just one quadratic column. There are exactly \(d-1\) ordinary columns.

At least one row \(b_0\) has no high. Subtract \(s_{b_0}\) times the unit row cost in (3) on **every** row. On row \(b_0\) all ordinary terms are their low maxima at multiplier \(s_{b_0}\). The quadratic term has value zero there, since \((2-s_{b_0})v_{b_0}^2=0\), and is nonpositive on every row. If any row \(i\in Z\) had a high \(H=1+x\) at a price \(\lambda\), then \(\lambda=2x-2\log(1+x)\), so its corresponding priced term would satisfy
\[
 x^2-s_{b_0}\varphi(1+x)-\lambda x
 \le -x^2+2x-2\log(1+x)<0 .
\]
The right side starts at zero and has derivative \(-2x^2/(1+x)\). This row would be strictly worse in that column and no better anywhere else, contradicting (3).

Consequently both members of \(Z\) are low in every ordinary column. Their entries coincide by uniqueness of the low at multiplier two. Their quadratic costs coincide as well, so two rows of the cost matrix are identical. This contradicts full rank. **No maximizer represented by a full basis with all \(s_i\ge2\) uses a quadratic column.**

The formal proof [NoQuad.lean](NoQuad.lean) avoids even the count of two zero indices. For \(a,b\in Z\) test the vanishing cubic on \(v+w,v-w,w\) with \(w=p_b e_a-p_a e_b\). Subtracting gives \(6p_a p_b(v_a^2-v_b^2)=0\). Thus every quadratic cost is constant on \(Z\). Existence of a nonzero centered direction gives at least two indices there. One quadratic column already forces a missing ordinary owner, and the same row comparison makes the two cost rows coincide.

## 4. Positive-price owners for a full ordinary basis with \(s_i\ge2\)

Now the \(d\) ordinary columns each have a unique high. If every row has one, their owners are distinct. Otherwise let \(b_0\) be a row without a high. The same row comparison in (3) shows that each high-owning row has at least one high \(H=1+x\) with
\[
           x^2-2\varphi(H)-\lambda x>0.                       \tag{4}
\]
Indeed if all its highs had nonpositive priced values after subtracting \(s_{b_0}\), its terms at those positions would be strictly below the positive low maxima on \(b_0\), and the other positions could not compensate.

For completeness the uniqueness argument of [contacts.md](../uniform-input/contacts.md) can be given using only one monotone rescaling. At any positive price write \(H_i\) for the high and \(U_j\) for the lows at their own multipliers. Let \(G_i=-f_{s_i}(H_i),\ W_j=f_{s_j}(U_j)\) at that common price. Since \(H_i\) minimizes \(f_{s_i}\) on \([1,\infty)\), substituting the other lows into (1) and balancing with a trial high on \(i\) gives
\[
       p_iG_i\ge\sum_{j\ne i}p_jW_j .
\]
At a contact owned by \(i\), equality and equality of the price derivatives both hold. Thus
\[
  T_i=\frac{\lambda G_i'-G_i}{\lambda^2}
     =\sum_{j\ne i}\frac{p_j}{p_i}
       \frac{\lambda W_j'-W_j}{\lambda^2}.
\]
The right side decreases strictly with price, since \(W_j(0)=0\), \(W'_j=1-U_j\) and \(W_j''=U_j/(s_j-2U_j)\) is strictly decreasing. Each quotient integrates \(uW_j''(u\lambda)\) from zero to one, with the endpoint justified by continuity of \(W_j,W_j'\) at zero. Meanwhile \(\lambda^2(T_i-1/4)\) increases strictly since its derivative is \(\lambda(G_i''-1/2)>0\) by \(G_i''=1/(2-s_i/H_i)\).

At a high satisfying (4), write \(z=\log H\). Then \(s_i>(x-2)/z+2H/x>4(x-z)/z^2\). The last inequality follows by expanding \(z\sinh z+z^2-4(\cosh z-1)\) into strictly positive terms starting at degree six. Hence
\[
  \lambda^2/4-\lambda^2T_i
       =s_i[s_i z^2/4-(x-z)]>0.
\]
At any smaller price the rescaling gives a strictly smaller \(T_i\), and at any larger price a strictly larger one, since this contact lies below \(1/4\). It is therefore the only possible contact price for that owner. The entries at this price are determined by the owner and the low roots, so no other independent column can have the same owner. With a missing row the \(d\) ordinary columns would have at most \(d-1\) distinct owners, a contradiction.

This supplies one positive-price contact for **every** index, as required by [the low-price argument](../uniform-ordinary/low.md) and [the ordinary certificate](../uniform-ordinary/ordinary.md). Those arguments also require \(V\le70\) where applicable, supplied in Section 1.

## 5. Scope of the signed reduction

If some \(s_i<2\), (2) on pair directions forces exactly one such index, say zero, with every other \(s_i>2\). Write \(t_i=s_i-2\). A quadratic contact now has \(t_iv_i\) constant and nonzero. Rescale to \(v_i=1/t_i\), giving \(\mu=-2\). Thus there is at most one independent quadratic column. Balance gives \(\sum_i p_i/t_i=0\) and the cubic test gives \(\sum_i p_i s_i/t_i^3=0\), forcing \(0<s_0<2\). This is precisely the setup of [quadratic.md](../uniform-cone/quadratic.md), [exceptional.md](../uniform-input/exceptional.md) and [pressure.md](../uniform-cone/pressure.md). It requires their separate sign and exclusion arguments. In particular the elementary proof in Sections 3 and 4 has no implication that every fitted multiplier in the cone must exceed or equal two.

The remaining signed case has a full basis of ordinary columns. The reduction here provides (1)–(3) and the unique exceptional row. Establishing and counting positive-price owners there requires a different comparison. The algebraic sign reduction is in [Signed.lean](Signed.lean) and the unsigned owner counting is in [Owners.lean](Owners.lean). Neither this note nor the [Lean support arguments](README.md) certify the signed exclusions or the numerical engines.
