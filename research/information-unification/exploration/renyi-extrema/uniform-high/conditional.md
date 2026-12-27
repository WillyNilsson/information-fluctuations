# Conditional comparison for a supported all-low row

**Theorem.** Suppose \(7\le k=d-2\le69\). A reduced saturated optimizer in \(n=k+1\) columns with a supported all-low row must have shifted multiplier \(\sigma>1\) on that row.

This is a computer-assisted comparison in the limiting classical order-two problem. It uses [the finite high comparison](finite.md) for notation, auxiliary inequalities and arithmetic, [the relaxed theorem](../uniform-small/relaxation.md) for the witness slope, and [the support argument](../support-audit.md) for the contact and price identities. It does not use a prior upper bound on the mass of the supported all-low row.

## 1. Conditioning on the high rows

Work by contradiction with \(\sigma\le1\). There is one high on each other row and one on each column, with all high multipliers \(s>2\). Use \(K\) as in [finite.md](finite.md), the downward bound for \(E_k\) which satisfies \(\bar s\ge K\) for the unconditional mean of the multipliers. Put \(c=K/n\). Write \(p\) for the mass of the all-low row and put
\[
 b=\max(0,\sigma),\quad v=(-\sigma)_+,\quad
 x=\frac p{1-p},\quad U=x(K-b),\quad r=U/K,\quad B=K+U.
\]
We have \(x\le e-1\). Indeed in any column with low-row deficit \(z\in(0,1]\), the remaining conditional mean of ratios is \(1+xz\). Jensen applied to their common cost, equal to the cost of the low row, gives
\[
 \sum_j a_j\varphi(1+xz_j)\le\sum_j a_j\varphi(1-z_j).
\]
But \(\varphi(1+(e-1)z)\ge\varphi(1-z)\) on that interval. The difference vanishes at both ends, has zero initial derivative, and its second derivative decreases from positive to negative. Strict increase with \(x\) gives the claim. Consequently \(0\le r\le e-1<1.72\).

Write \(\mathbb E_H\) for expectation under the high-row law conditional on omitting the all-low row. Its mean satisfies
\[
 \mu=\mathbb E_Hs\ge B+xv,\qquad K/(1-p)=B+xb .
\]
On each first row use the notation \(H,\lambda,u,A,X,\Delta,W_t,z_t\) of [finite.md](finite.md). Take \(j=4\) for \(\lambda\le6\), zero otherwise. For that column let
\[
 J_t=W_t+j z_t,\quad D=c(\Delta+jX),\qquad
 T_s=\frac D{(1-p)\mathbb E_H J_t+pJ_\sigma}.
\]
The two independent draws in a pair both use the high-row law, with \(t\) the second multiplier. The denominator equals \(p_i D/c\) at the high on row \(i\) by balance and scale stationarity. Thus \(\mathbb E_H T_s=K/(1-p)\).

We prove there are \(f\ge0,\ \alpha\ge-1\) depending on the first row and global parameters, with \(d_s=f^2/D\), satisfying
\[
 \begin{split}
 R_s(t)={}&2f-s-xb+\alpha(B-t)
          -d_s[(1-p)J_t+p J_b]\\
 >{}&P(s)-P(t)+\beta(s)(B-t)-\beta(t)(B-s) .
 \end{split}
 \tag{1}
\]
If \(\sigma<0\), require additionally \(d_s\le (1+\alpha)(1+r)\). Here \(J_\sigma=J_b+v\), and \(r=x\) in the negative case. Since \(T_s\ge2f-f^2/T_s\), averaging (1) and using antisymmetry yields
\[
 \mathbb E_H T_s >
 B+xb+(1+\mathbb E_H\alpha)(\mu-B)-p v\mathbb E_H d_s
 \ge K/(1-p).
\]
This is the desired contradiction.

## 2. Low switch and pruning

Every high satisfies \(\lambda\le H-2\) if \(H\ge e\). In fact compare the priced high row with the all-low row after subtracting \(b\) times the cost. The other coordinates are maximized on the low branches at that row's entries, so
\[
 (H-1)^2-\lambda(H-1)-b\varphi(H)\ge W_b
 =\lambda+1-b+U_b(b-U_b).
\]
Here \(U_b\le b\) follows from the low equation for \(b>0\). Thus \(\lambda\le H-2-b(\log H-1)\) when \(H\ge e\). If \(H<e\), use the high cost-mate switch and its pruning test from [finite.md](finite.md). When \(\sigma\le0\) the low row is the origin. Its cost and the positive high-row multipliers force \(H\ge e\), and switching one origin entry to \(e\) gives \(\lambda\ge e-2>.718\).

For the low switch let \(\delta(z)\) be defined by \(\varphi(1+\delta(z))=\varphi(1-z)\). Then \(\lambda\ge\lambda_*(z_b):=\delta(z_b)-z_b\). The function \(\lambda_*\) increases from zero to \(e-2\), as in [the support argument](../support-audit.md). On that switch curve the low multiplier is
\[
 b_*(z)=\frac{\delta(z)+z}{-\log(1-z)} .
\]
This decreases. To see it put \(w=-\log(1-z)\). Both \(z\) and \(\delta\) are concave in \(w\) and vanish at zero. For the latter use \(\delta\le w\) by \(\varphi(1+w)\ge\varphi(e^{-w})\), then
\[
 \delta'(w)=\frac{w e^{-w}}{\log(1+\delta)}.
\]
For \(w\ge1\) the derivative decreases immediately. For \(w<1\) use
\[
 (1-w)(1+\delta)\log^2(1+\delta)
 \le (1-w)\delta^2\le w^2e^{-w},
\]
where the first inequality follows from \(2\sinh(y/2)\ge y\) with \(y=\log(1+\delta)\). Thus \(b\ge b_*(z_b)\ge b_*(\lambda_*^{-1}(l))\) whenever \(\lambda\le l<e-2\). The checker uses the following implications, with binary64 values as in the source.
\[
 \begin{array}{c|rrrr}
 l&.45&.50&.60&.70\\ \hline
 \lambda\le l\ \Longrightarrow\ b>&1&.92&.74&.46
 \end{array}
\]
It bounds the inverse switch by an upper \(Z<1\) via the directed cost test at \(l\), then uses \((l+2Z)/[-\log(1-Z)]\) as a lower bound. In particular \(\lambda>.45\).

Two further tests on small-price boxes use the identity
\[
 \mathbb E_H (W_t-Az_t) +x (W_\sigma-Az_\sigma)=0.
\]
First \(A\le W_\sigma/z_\sigma\), since that low quotient is largest at the smallest multiplier. On \(\lambda\le .70\), use the applicable positive lower bound for \(\sigma\) in the table and the upper price endpoint for this quotient. Monotonicity also follows from
\[
 W_t/z_t=\lambda p_*(z_t)+z_t(2p_*(z_t)-1),\qquad
 p_*(z)=1/z-1/[-\log(1-z)]
\]
as in [the charge bound](../low/charge.md). Both \(\lambda\) and \(z_t\) increase with price. Second, if \(q=W_1-Az_1>0\), then \(W_\sigma-Az_\sigma\ge q\), since both the excess quotient and deficit are larger. For any high partner use \(p_*(z)\ge1/2+z/12\) by the power series, giving
\[
 W_t-Az_t\ge z_t(\lambda/2-A)+z_t^3/6
 \ge-\frac{2\sqrt2}3(A-\lambda/2)_+^{3/2}.
\]
Thus \(9(rq)^2\le8(A-\lambda/2)_+^3\) since \(x\ge r\). The checker uses lower bounds on \(q,r\) and upper bounds on \(A-\lambda/2\), with monotone high and low root enclosures at endpoints.

## 3. Pressure and the two unbounded ends

The candidate piecewise affine \(P,\beta\) on \([2,M]\) are generated by [build-low.py](build-low.py) from [low-nodes.txt](low-nodes.txt), using the units and dyadic interpretation in [finite.md](finite.md). The search and dimension interpolation are untrusted proposals. The checked bounds are
\[
 -2.11\le P\le\theta M+.0001,\quad 0\le\beta\le b_*^{\rm max}=.15001,
 \quad 3.9\le K<41,\quad c>.18,\quad 120\le M<1310,\quad 0<\theta<1.7.
\]
Extend \(P\) above \(M\) with slope \(\theta\) and keep \(\beta\) constant there. Write \(a=\alpha-\beta(s)\). We require \(a\le\theta\) throughout. By monotonicity of \(J_t\), testing (1) at \(M\) covers all larger partners.

For \(s\ge M\) use the positive-ray proof of [finite.md](finite.md), Section 2, with \(a=0,\ \rho=.85\), so \(d_s\le.85\). The unconditional loss numerator there was bounded by \(J_0\). This still bounds \((1-p)J_t+pJ_b\). For \(j>0\) it is at most 11. The extra subtraction \(xb=Ub/(K-b)\) is at most \(1.72K/(K-1)<2.32\). Thus the required tail threshold there is now
\[
 v_*=\theta+b_*^{\rm max}+4.44/M.
\]
The two tests of **verifyTail** are exactly the unclipped and clipped inequalities with this value and \(11/M\) in the second. For \(s\le M,\lambda\ge262144\), take \(a=0,\ f=(1+\theta+b_*^{\rm max})M+5\) as in the same section. The estimate \(d_sJ_0<f,\ d_s<.85\) leaves more than enough for \(xb\) and the pressure bounds.

## 4. Compact verification with two conditional parameters

Subtract the right side of (1). The test at each high partner is strict positivity of
\[
 2f-s-P(s)+P(t)+\beta(t)(B-s)+a(B-t)
 -\frac{Ub}{K-b}-d_s\left[(1-p)J_t+pJ_b\right],
 \qquad p=\frac{U}{K+U-b}. \tag{2}
\]
The parameters \(U,b\) are global. Including an enlarged set of such parameters in the test is safe.

**Partner and price.** On each box use the denominator lower interpolation in \((s,\lambda)\) and the \(J_t\) upper interpolation in \((t,\lambda)\) proved in [finite.md](finite.md), Section 3. All multipliers here are nonnegative. The denominator uses a tangent to \(\Delta\), plus the endpoint-in-price lower bounds for \(jX\). The partner mesh consists of pressure knots, adding multiples of \(1/16\) where \(j=4\) through \((\lambda_{\rm hi}+4)/2+1/16\) or five, whichever is smaller. This covers the portion where \(U_t''\) may be positive. The endpoint addition \(1/256\) dominates the chord error \(j(1/16)^2/8\) there. The code **lowInputs** repeats the low curvature check. At each knot use a price chord for \(W_t\) and a midpoint price tangent for \(z_t\).

**Low multiplier.** Subdivide the interval from the applicable lower \(b\) in Section 2, or zero, to one. For \(j=0\) use just the two endpoints. Otherwise require every squared width below .064. At each endpoint use a price chord for \(W_b\) and a price tangent for \(z_b\), adding .008 to the latter. The resulting affine interpolation in \(b\) dominates \(J_b\), since \(W_b\) is convex and \(-z_b''\le1\) by [finite.md](finite.md), (3).

For fixed \(U\), interpolate (2) in \(y=1/(K+U-b)\), using the same weights for the coefficient \(a\). Indeed
\[
 \frac{Ub}{K-b}=U\left(\frac{Ky}{1-Uy}-1\right)
\]
is convex in \(y\), \(p=Uy\), and multiplying the affine upper bound in \(b\) for \(J_b\) by \(p\) gives an affine function of \(y\). Thus it suffices to check these endpoints with a common \(f\). The extra signed condition is needed at \(b=0\) only in boxes that could include an origin, detected by the two upper tests \(H\ge e\) and \(\lambda\ge.718\).

**Conditional mass.** At a low endpoint \(b\), bound \(p\) by the upper tangent at an interior \(U_c\), given by \(K\) times the proposed midpoint of the \(r\)-interval. The tangent is
\[
 \Pi(U)=\frac{U_c^2+U(K-b)}{(K-b+U_c)^2}.
\]
It is nonnegative and checked below one at both endpoints. Since \(J_b+.008j\ge J_t\), replacing \(p\) by \(\Pi\) increases the numerator or leaves it unchanged even with the low-knot addition retained for the final interpolation in \(b\). Only then substitute the price and partner bounds on the two terms. At fixed \(f\) and fixed price all terms of the resulting test are affine in \(U\) except \(a(B-t)\). Choose the two endpoint coefficients with the second no greater than the first. Linear interpolation makes \(a(B-t)\) concave in \(U\), hence positivity persists. The signed condition uses the stronger bound \(d_s\le(1+\alpha)(1+r_{\rm lo})\) when triggered.

**Corner check and order of interpolation.** For each multiplier endpoint choose one \(f\ge0\), common to both prices, both mass endpoints and all low knots. Native arithmetic proposes \(f\) by intersecting quadratic restrictions. The proof uses the separate directed test that follows it. At each price and low knot intersect the allowed \(a\)-interval
\[
 [-1-\beta(s),\theta]
\]
with the signed restriction when applicable and the strict linear half-lines from (2) at all partner knots. If the enclosure of \(B-t\) contains zero, test (2) on the entire current coefficient interval. Require positive remaining length at both mass endpoints and the second lower endpoint below the first upper endpoint. These tests permit a nonincreasing choice, independently at every low knot and price endpoint.

First interpolate in price with the lower-denominator-weighted coefficients of [finite.md](finite.md), Section 3, then in the first multiplier \(s\) using ordinary weights on both \(f,a\) and joint convexity of \(f^2/D\). The nonincreasing choice in \(U\) persists since neither step uses weights depending on \(U\). Increasing the denominator to its true value only helps. Use partner interpolation on the mesh, then the mass and low interpolation in that order. This proves (2) on every box accepted by the directed check. Failed boxes are subdivided in \(s,\lambda\) or \(r\), always sharing boundaries.

## 5. Replay and scope

The checker shares [finite.cpp](finite.cpp) with its entry point disabled and uses the arithmetic model of [finite.md](finite.md), Section 5. Run from this directory, supplying MPFR and GMP include and library paths if needed.

~~~sh
python3 -B build-low.py > /tmp/conditional-input.txt
c++ -O3 -std=c++17 -ffp-contract=off lowmix.cpp -lmpfr -lgmp -o /tmp/conditional-check
/tmp/conditional-check /tmp/conditional-input.txt ../uniform-small/all.log
~~~

The [default replay](lowmix.log) accepted or pruned 158,771 boxes in 234,166 tests, covering each integer individually. The program can also be compiled with FULL_MPFR for directed basic operations in MPFR. This is a written numerical proof outside Lean. It leaves \(\sigma>1\) for a separate argument.
