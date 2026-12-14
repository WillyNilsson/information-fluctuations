# A subnormalized-reference bridge to conditional information

14 December 2026. Research direction: Willy Nilsson. Derivation and
cross-thread comparison: ChatGPT. This is a written corollary of
`SHARP_SMALL_INFORMATION_LAW.md`, not a new formal certificate. The
conditional reference, its trace bound, and conditional information
variance are established objects. No new strong-subadditivity or recovery
theorem, and no sharpness within marginal-compatible conditional states,
is claimed.

## 1. Subnormalized references

Let \(\rho>0\), \(\operatorname{Tr}\rho=1\), and let \(\tau>0\) have
\(T=\operatorname{Tr}\tau\le1\). Put

\[
L=\log\rho-\log\tau,\quad I=\operatorname{Tr}\rho L,\quad
N=\operatorname{Tr}\rho L^2=V+I^2,
\]

\[
M=\lambda_{\max}(L),\quad
J=\operatorname{Tr}\rho[L,[-\log\rho,L]],\quad
G=I+T-1.
\]

For the same spectral-overlap law as in the main note, normalization of
the second operator is unnecessary. Direct expansion gives

\[
Ee^{-X}=T,\quad EX=I,\quad EX^2=N,\quad
EX^3=\operatorname{Tr}\rho L^3+J/2.
\tag{1}
\]

Hence \(Eg(X)=G\), where \(g(x)=x+e^{-x}-1\). If \(N>0\), then
\(G>0\), and the same \(X^2\)-weighted Jensen argument proves

\[
\boxed{N\le G\,\kappa\!\left(M+\frac{J}{2N}\right)
\le I\,\kappa\!\left(M+\frac{J}{2N}\right).}
\tag{2}
\]

The inequalities \(J\ge0\), \(G\le I\), and \(M\ge I>0\) justify
the second comparison and the nonnegative argument. Applying
\(\kappa(z)\le z+2\) yields

\[
N^2\le(M+2)GN+JG/2\le(M+2)IN+JI/2.
\tag{3}
\]

If \(\operatorname{osc}(L)\le\Delta\), then \(M\le I+\Delta\).
The positive quadratic root in (3) is at most
\((M+2)I+\sqrt{JI/2}\). Subtracting \(I^2\) therefore gives the
particularly simple dimension-free bound

\[
\boxed{V\le\sqrt{JI/2}+(\Delta+2)I.}
\tag{4}
\]

The case \(I=0\) has \(T=1\), \(\rho=\tau\), and \(V=J=0\), so
(4) includes that endpoint.

### Normalization sign and a stronger explicit version

Let \(\sigma=\tau/T\). The correct relations are

\[
\log\rho-\log\sigma=L+\log T\,I_{\mathcal H},\qquad
d:=D(\rho\Vert\sigma)=I+\log T\in[0,I].
\tag{5}
\]

Thus \(I=d-\log T\); the sign is essential. The variance, contrast and
double commutator are unchanged by this scalar shift. Applying the
normalized theorem to \((\rho,\sigma)\), and then using \(d\le I\),
also gives

\[
\boxed{V\le
\frac{(\Delta+2)I+
\sqrt{(\Delta+2)^2I^2+2JI}}2.}
\tag{6}
\]

One can retain \(d\) and the additional term \(-d^2\) for a stronger
bound. If \(d=0\), \(\rho=\sigma\) and \(V=0\), so this alternate
argument still applies. Under \(J\le j\), either (4) or (6) implies
\(\limsup_{I\to0}V/\sqrt I\le\sqrt{j/2}\), uniformly in dimension.

## 2. Conditional information and the trace inequality

Take a faithful tripartite state \(\rho=\rho_{ABC}\), and define

\[
\tau=\exp(\log\rho_{AB}+\log\rho_{BC}-\log\rho_B).
\tag{7}
\]

Subsystem operators are embedded with identity on the complementary
systems. All marginals and \(\tau\) are positive definite. The established
trace bound is \(0<\operatorname{Tr}\tau\le1\). For a direct proof,
Lieb's three-operator trace inequality gives

\[
\operatorname{Tr}\tau\le
\int_0^\infty\operatorname{Tr}_{ABC}
\left[\rho_{AB}(\rho_B+tI)^{-1}
\rho_{BC}(\rho_B+tI)^{-1}\right]dt.
\]

Partial traces over \(A,C\) turn the integrand into
\(\operatorname{Tr}_B[\rho_B^2(\rho_B+tI)^{-2}]\). Each eigenvalue
\(p>0\) contributes \(\int_0^\infty p^2/(p+t)^2\,dt=p\), so the
right side is one. This precise application appears in Zhang and Wu
(2014), Eq. (2.3) and its following calculation; it is not inferred from
an operator-monotonicity claim about the exponential.

Now

\[
L=\log\rho_{ABC}-\log\rho_{AB}-\log\rho_{BC}+\log\rho_B,
\qquad I=I(A:C\mid B)_\rho.
\tag{8}
\]

The variance \(V=\operatorname{Tr}\rho(L-I I_{\mathcal H})^2\) is the
conditional mutual information variance defined by Berta, Seshadreesan
and Wilde, Appendix E, Eq. (E.24), after relabeling the conditioning
system. Consequently, (2)–(6) apply to this actual marginal-compatible
observable.

This gives a resource-controlled continuity statement even along
sequences whose subsystem dimensions diverge. Its hypotheses are bounded
contrast of (8) and bounded \(J\) for that same operator. A local
Hamiltonian assumption does not automatically supply either condition:
the marginal logarithms in (8) need not be local operators. Faithfulness
is retained throughout; no extension by assigning arbitrary values to
logarithms on kernels is asserted here. No matching conditional-state
construction has been proved, so \(\sqrt{j/2}\) is only an upper
coefficient for this constrained application.

## 3. Comparison with the current public threads

The following public sources were inspected on 14 December 2026.

**`quantum-cut-fluctuations` at
`b12df9615aa1b8c109e26c06d1de78c9a3ac5876`.** Its general channel-entropy
theorem concerns centered observables pulled back through fixed channels.
For mixed inputs the vectors act on \(\rho^{1/2}\). Apply it to the four
partial-trace channels for SSA, with entropy coefficients \(+1,+1,-1,-1\).
Their signed vector is exactly \((L-I I_{\mathcal H})\rho^{1/2}\), with
squared norm \(V\). The theorem therefore controls the same variance.
It permits singular states and gives

\[
V\le72I\left(1+\log d+\log\frac4I\right),\qquad 0<I\le2,
\]

where \(d=\dim\mathcal H_{ABC}\) suffices. Its sign-sensitive refinement
has \(\limsup_{I\downarrow0}V/[I\log(1/I)]\le2\) at fixed dimension.
This is asymptotically stronger than a square-root bound at fixed
dimension, and assumes neither bounded contrast nor bounded \(J\).
The present bridge offers a different, dimension-free resource bound;
it is not a general improvement of that theorem.

**`OpenAIAnthropicMathExtensions`, `research/entropy-fluctuation-rigidity`,
on `main` at `ab3509bccf6494ba9f5da2e7687f85bdf7db9542`.** Its manuscript
uses precisely (7), (8), and \(V\), and already develops the subnormalized
Nussbaum–Szkoła representation. Its sharp theorem is
\(V\le\kappa(2b)I-I^2\), for faithful states with full-state logarithmic
condition number \(b\). It proves sharpness within compatible marginals
while allowing dimensions to vary. That linear bound is stronger for
fixed \(b\); (2)–(6) control different resources and do not require a
bound on \(b\). This bridge does not reintroduce the reference operator
or its spectral-law construction as new.

The two public threads thus share the exact observable with this
corollary, while controlling different features of its state space.
Their formal verification claims have not been independently replayed
here. The present comparison concerns their stated mathematics and
written derivations.

## 4. Sources

- E. H. Lieb, *Convex trace functions and the Wigner–Yanase–Dyson
  conjecture*, Advances in Mathematics **11**, 267–288 (1973),
  https://doi.org/10.1016/0001-8708(73)90011-X.
- L. Zhang and J. Wu, *A lower bound of quantum conditional mutual
  information*, Journal of Physics A: Mathematical and Theoretical
  **47**, 415303 (2014),
  https://doi.org/10.1088/1751-8113/47/41/415303,
  https://arxiv.org/pdf/1403.1424v2. Eq. (2.3) and the following
  trace calculation were inspected directly.
- M. Berta, K. P. Seshadreesan and M. M. Wilde, *Rényi generalizations of
  the conditional quantum mutual information*, Journal of Mathematical
  Physics **56**, 022205 (2015), https://arxiv.org/pdf/1403.6102.
  Eq. (2.1) and Eq. (E.24) were inspected directly.
- Public cut-thread README and analytic extension:
  https://github.com/WillyNilsson/quantum-cut-fluctuations/blob/b12df9615aa1b8c109e26c06d1de78c9a3ac5876/README.md,
  https://github.com/WillyNilsson/quantum-cut-fluctuations/blob/b12df9615aa1b8c109e26c06d1de78c9a3ac5876/extensions/entropy-rigidity.tex.
- Public spectral-rigidity manuscript:
  https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ab3509bccf6494ba9f5da2e7687f85bdf7db9542/research/entropy-fluctuation-rigidity/MANUSCRIPT.md.

This note adds no numerical or formal verification campaign. The proof is
the already-reviewed scalar-moment argument with its mass term retained,
plus the established conditional-reference trace inequality.
