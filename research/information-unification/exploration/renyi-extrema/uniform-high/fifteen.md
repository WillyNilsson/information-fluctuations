# Lowering the all-high threshold to 15

**Theorem.** The conclusion of [dual.md](dual.md) holds for every \(L=\log(k-1)\ge15\), still allowing a repeated column and a negative shifted multiplier. This note lists the changes to that proof. [fifteen.py](fifteen.py) checks the scalar endpoints and the modified two-variable inequality by rational arithmetic.

Use \(P(t)=.9-.99t\) for \(t<0\), unchanged elsewhere. Now \(B>217900,\ B/L^2>960,\ 1/c<1.00001L\). Take the initial shift to be 200 for \(\lambda\le13\), zero otherwise. On rows with \(0\le s<B/L^2\) take the same \(f=s+1\), but if any negative row occurs, increase the column shift as needed to make \(d_s\le.99\) on this small nonnegative row. On large rows \(s\ge B/L^2\) use the initial shift and the modified \(f\) below. There is one nonnegative high in each column if a negative row occurs, so the prescriptions never conflict. When there is no negative row, repeated positive highs simply use the same initial shift.

## Small or negative first row

In Section 2 of the base proof use
\[
 Q\le2.07Lw^2,\qquad \max(1,p)^2wL/B<.96 .
\]
For \(H\ge e^2\) use the same bounds on \(Q,p\). For \(H<e^2\), \(j\ge200\) gives the bound on \(Q\) because \(\lambda<13,\ \lambda/X<2\) and \(2(1+13/400)/c<2.07L\). The estimates on \(p\) are as follows.

* At \(H<e\), \(j=200,\ z_t\le\min(1,x),\ W_t\le2z_t\) on relevant partners. Use \(p=1.011Lw\min(1,1/x)\). We have \(w^3\min(1,1/x^2)\le(1+2/\log2)^3\). Indeed \(w\le1+2x/\log(1+x)\), an increasing upper bound. Its cube divided by \(x^2\) decreases on \([1,e-1]\) since \(x/[(1+x)\log(1+x)]>1/2\) there.
* At \(e\le H<e^2\), use \(p\le1.071Lw/X\), \(w/X<2.59,\ w<8\).
* At \(H\ge e^2\) and \(s\le100\), \(p\le2.001Lw/(H-1)\). Through \(H=300\) the script verifies
\[
 (2.001)^2(2/\log H+1/(H-1))^2(1+2(H-1)/\log H)\,L^3/B<.96 .
\]
It tests the decreasing factors at the left endpoint and the increasing one at the right on 77 intervals starting below \(e^2\). Above 300 use \(w\le101\).
* For \(s\ge100\) use the sharper bound \(p\le2.03L/\log H\) from the same calculation as in the base proof, retaining the actual \(Z=\log H\) there. In fact \(1.03/(Z-2)\le2.02/Z\) for \(Z\ge\log100\). Now \(Z>\log s+\log((\log s)/2)\). The ratio of \(s+1\) to the square of this lower bound increases above 100 by differentiation. With \(Z_0=L-3\log L-.001\) the test becomes
\[
 1.01(2.03)^2L/(Z_0+\log(Z_0/2))^2<.96.
\]
It decreases from \(L=15\).

Take \(\alpha=(7/6)(p-1)_+w/B\). Through \(t=B/7\) use \(pw\), then \(Q/(B/7-2)<w\), and above \(B\) use \(Q/(B-2)<.15w\). The discriminant passes since \((7/6)^2(.96)<4(.85)(.8)L/(2L+1)\).

On a negative row retain \(f=.7,\ \alpha=.5L/B\). The intercept is now \(.5+.01w\). The loss for \(t\ge B/5\) remains below \(.001(1+w)\), and the previous discriminant with .49 remains valid. At a negative partner, any nonnegative first row has \(d_s\le.99\), so the argument at zero extends as before.

## Large first row and uniform estimates

Set \(s\ge B/L^2\). We have
\[
 \log H>Z_0+\log(Z_0/2)>.5405L,\quad z>.27,\quad Y>.823.
\]
If \(Y<1/.99\), write \(b_1=H/s\). Then \(2b_1<1+\sqrt{1+4(1.011)L}<.592L\), hence \(\log H<.592L,\ s<B\). Moreover
\[
 \lambda/s<1+\sqrt{1+4(1.011)L}-Z_0-\log(Z_0/2)<.75.
\]
The right side decreases above 15. Use \(f=s\sqrt{.99Y}>.90s\), which ensures \(d_s\le.99\), and \(\alpha=0\). The intercept \(2f-s-P(s)>.8s-.9\) exceeds the loss \(.99\max(.75s+1,214)\), using \(s>960\). If \(Y\ge1/.99,\lambda\le13\), use \(f=s,\alpha=0\), again with loss at most \(.99(214)\). Here \(s<B\) gives the same conclusion and \(s\ge B\) has an intercept of at least \(.2B\).

For every other row take \(f=s\) and use (3)–(5) unchanged. The new estimate is \(\Psi(z)\ge .875L(z-1)^2\) for \(z>.27\). In the bound \(YP(s)/B\le .88 S[\phi(S)+\Psi(z)]\) for \(S\ge1\), distinguish \(z\le1\), when \(Y\le1.00001L\), and \(z\ge1\), when \(\Psi(z)\ge.96L(z-1)^2\) by integrating its derivative. Both yield .88 by the original square argument. Below \(S=1\) replace the sharper .0001 by .003. Again \(\delta>0\) implies \(S<10\).

To keep (7) observe that \(1/B+C>0\), since it equals \(\log(1+\nu)-L\nu^2/(1-\nu^2)\). Thus
\[
 1-\delta\ge .12 S[\phi(S)+\Psi(z)]-(S-1)_+/B .
\]
Here \(\phi(S)=\log S-1+1/S\) as in [dual.md](dual.md), so \(S\phi(S)=S\log S-S+1\) has derivative \(\log S\). The first term involving \(\phi\) alone, net of the debit, decreases on \(0<S<1\) and increases above \(1+.1/L\), since \(.12\log(1+.1/L)>1/B\). At \(|S-1|\ge x/L\) with \(x=.1,.5\), this bound exceeds \(.0004/L^2,.01/L^2\), respectively. At \(|S-1|\le x/L,\ |z-1|\ge .1/L\) the same two estimates follow from the \(\Psi\) term. Thus (7) holds outside (6). Also
\[
 \delta>1-.01/L^2\quad\Longrightarrow\quad
 |S-1|<.5/L,\quad |z-1|<.1/L,\quad a>L-.75
\]
by the explicit expression for \(a\). For \(S\le1\), (8) holds with 1.005 in place of 1.001, since \(Sm\ge(1+2\log L)/L^2\) and \(1.802 L^3/[B(1+2\log L)]<.005\).

## Modified guard

Use (9) with constants \(1.15,1.28,1.35\) replacing \(1.12,1.24,1.31\), respectively. For \(S\le1\), \(m/L\le.428\), so testing \(h=L-1.12m\) gives \(h_0\ge h\), using \(-\log(1-1.12m/L)\le1.6m/L\). Hence
\[
 \delta/(a+1/B)\le 1.12m/L+\nu+.9L^2/B .
\]
For \(S\ge1\), retain \(h_0\ge L+\log S-1.1\), now using \(\log(1-1.1/L)>-.08\). Here \(\delta/(a+1/B)\le1.1/L+\nu\). Since \(a+1/B>.164 S\) and \(S B>960\), we have \(a>.16 S\), so both conversions to \(\delta/a\) are covered by the script. On \([.9,1]\) use \(1.15(1-\log .9)<1.28\). Above one, in the bound on \(pL/S\), replace 1.18 by 1.192 since
\[
 \frac{(x-1.101)^2}{L+x-1.101}<.091,\quad 0\le x=\log S\le\log 10 .
\]
This follows by checking the endpoints. Thus \(pL\le.8+.2e^{.96}<1.35\).

For \(.9\le S<10\) and \(h\ge.02\), use the same exponential comparison with exponent \(-.9999L(1-h)/1.28\) and correction \((.8/1.35)D/(1+D/15)\), using the knots in the script. For \(h\le.02\) and \(\delta\le1-.01/L^2\) the exponential alone suffices since \(L^2 e^{-.9999L(.98)/1.28}<.01\). Otherwise use \(L^2e^{-.98(L-.75)}<.0004\) and (7).

For \(S\le.9\) the required test is now
\[
 1-e^{-SL(1-h)/1.15}+.35D/(1+D/15)>1.005Sm .
\]
Indeed \(.8(1-.428(1.15))/1.15>.35\). For \(S\le.005\) split at \(h=.4\) instead of .5 and use \(1.005(1.15m/(.6 L)+Sm)<1\) on the first part. For larger \(S\) replace \(L/1.15\) by 13. The script certifies the remaining rectangle in 1,516 closed boxes.

## Central comparison

Keep (6) unchanged. Use \(Y\ge.91L,\ a\ge L-.32\) and bound \(D_t/Y\) by \(.78(1-T)^2\) below \(B\). Above \(B\) one still has \(.8Y>.542L+1\). On the central box \(S\ge.993,\ Y\le1.03L\) and \(\Psi''\ge1.92 L\). The same implicit differentiations give \(|E_{ij}|<.01\) using \(100L^2 e^{.32-L}<.01\). Use .993 instead of .995 multiplying the quadratic in \(q\), and .01 instead of .001 for the Hessian debit. The lower bound \(S\phi(S)\ge p^2/(2\cdot1.007)\) still leaves a strictly positive margin away from the center. All conclusions of Section 6 follow.

Run the rational checks with

~~~sh
python3 -B fifteen.py
~~~
