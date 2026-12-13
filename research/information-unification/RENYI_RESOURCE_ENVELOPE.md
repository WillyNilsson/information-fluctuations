# Fixed-capacity Rényi moment envelopes

Research note, 13 December 2026. Mathematical development by ChatGPT under
Willy Nilsson's direction. The full finite classical envelope for
$0<t\le1$ now has an end-to-end Lean proof for every actual capacity
maximizer, including zero priors and unused outputs; positive-capacity
strictness is formally proved throughout that range. The quantum Fourier
profiles, global-capacity witnesses, exact order-two maximum, both matching
large-alphabet limits, and both sides of the fixed-dimension small-capacity
quantum asymptotic are also formalized. The above-order-two construction
is formalized for actual classical channels and their actual diagonal
quantum embeddings at exactly fixed capacity. The complete cost-mean
refinement is also formalized, including its removable center and strict
outer alphabet bound. See
[the verification ledger](VERIFICATION.md) for precise declarations and
the distinction from the stronger operator-concavity formulation.
Priority is unestablished. This note extends the KL-cost weighting
argument in `notes/dispersion.tex` of OpenAIAnthropicMathExtensions, pinned
at `67286c6ccd2b4d862d930031dc0391fc69f4bbc7`, now published as
[Extremal information variance at fixed capacity, version 1](https://certxiv.org/abs/certxiv:2612.00076/extremal-information-variance-at-fixed-capacity).

## 1. Precise question

All logarithms are natural. For a finite classical channel W and an input
p attaining its Shannon capacity C>0, write q=pW and

    M_t(p,W) = sum_(x,y) p_x W_xy (W_xy/q_y)^t,  t>0.

Discard inactive inputs and unused outputs; zero W entries contribute zero.
Let A_t(d,C) be the supremum of M_t over channels with at most d inputs and
at most d outputs and capacity C, allowing any capacity-achieving p.

For a finite classical-quantum channel x -> rho_x with output space of
dimension at most d and a Holevo-capacity-achieving input p, put
sigma=sum_x p_x rho_x and

    M_t^q(p,rho) = sum_x p_x Tr[rho_x^(1+t) sigma^(-t)].

The inverse is restricted to the support of sigma. Let Q_t(d,C) be the
corresponding supremum at Holevo capacity C. The number of input letters
may be unrestricted; all lower examples below use at most d inputs.

These are Petz Rényi moments of the joint state relative to the product
of its marginals. The associated divergence is log(M_t)/t, at order
alpha=1+t. This is not a definition of Sibson/Arimoto Rényi channel
capacity, and no coding exponent identity is asserted.

## 2. Main theorem

Fix t in (0,1]. For every integer d>=2 and feasible capacity
0<C<=log d, the following finite bound holds:

    A_t(d,C) <= 1 + C [d^(1+t)-(1+t)d+t]/[d log d-d+1].

As the integer d tends to infinity,

    A_t(d,C) ~ C d^t / log d,

and

    Q_t(d,C) ~ C^(1-t) d^t / (log d)^(1-t).

At t=1 the quantum equality Q_1(d,C)=d is exact whenever
0<C<log d. Consequently,

    Q_t(d,C)/A_t(d,C) ~ (log d/C)^t.

For every fixed order alpha in (1,2], the maxima of the corresponding
Petz Rényi divergences therefore differ by

    log log d - log C + o(1).

For t>1 there is a qualitative change: A_t(d,C)=Q_t(d,C)=infinity
whenever log(d-1)>C. In this last assertion d is fixed while channels
vary; every individual channel has a finite value.

No assertion is made uniformly as t decreases to zero or C changes with d.

## 3. Classical upper bound: a probability measure paid for by capacity

Set r_xy=W_xy/q_y and phi(r)=r log r-r+1, with phi(0)=1.
Capacity optimality gives D(W_x||q)=C on each active input. Since each
row is a probability vector, sum_y q_y phi(r_xy)=C. Therefore

    nu_xy = p_x q_y phi(r_xy)/C

is a probability law. Moreover its first ratio moment satisfies

    E_nu r <= min(number of active inputs, number of outputs).

For the input bound use p_x r_xy<=1:

    sum_y p_x q_y phi(r_xy) r_xy <= sum_y q_y phi(r_xy)=C

for each x. For the output bound, nonnegativity and the row total give
q_y phi(r_xy)<=C. Thus for each y,

    sum_x p_x q_y phi(r_xy) r_xy <= C sum_x p_x r_xy=C.

The row-balance condition at capacity is essential here. A classical joint
law with mutual information C but a suboptimal input need not obey these
bounds.

For fixed t>0 define

    f_t(r)=r^(1+t)-(1+t)r+t,
    g_t(r)=f_t(r)/phi(r).

Extend continuously by g_t(0)=t and g_t(1)=t(1+t). Normalization gives

    M_t-1 = C E_nu g_t(r).

### Scalar concavity lemma

For each t in (0,1], g_t is increasing and concave on [0,infinity).
In fact it is operator monotone and operator concave. Jensen's inequality
therefore gives, for every d>=2,

    M_t <= 1 + C g_t(E_nu r) <= 1 + C g_t(d).              (1)

Here is a full analytic proof of the scalar claim. First suppose 0<t<1,
put h(s)=s/(1+s)^2, and define on the slit complex plane

    F_u(z)=integral_0^infinity s^u h(s)/(z+s) ds,  0<=u<1.

The elementary divided-difference integral identities are

    phi(r)/(r-1)^2=F_0(r),
    f_t(r)/(r-1)^2=[sin(pi t)/pi] F_t(r).

For example, differentiating the right sides after multiplying by
(r-1)^2 twice reduces the second identity to

    2 integral_0^infinity s^(1+t)/(r+s)^3 ds
      = pi t(1+t) r^(t-1)/sin(pi t).

This is the beta integral; both sides and their first derivatives vanish
at r=1, proving the identity. The first identity follows in the same way.
All integrals converge at zero and infinity for the stated exponents.

For z=x+iy with y>0, F_0(z) has strictly negative imaginary part, so
it is nonzero. Symmetrizing a double integral gives

    Im[F_t(z)/F_0(z)]
      = y/(2 |F_0(z)|^2) integral integral
          h(s)h(v)(s^t-v^t)(s-v)
            /[|z+s|^2 |z+v|^2] ds dv >=0.

The integrand is nonnegative. Thus g_t is a positive Pick function on
the positive axis. By the standard Loewner/Pick characterization it is
operator monotone there, and a nonnegative operator-monotone function on
(0,infinity) is operator concave. In particular it is increasing and
ordinarily concave. Its finite limit at zero is t, so the properties
extend to zero. This uses a standard analytic characterization, not a
new operator-theory claim; an independent elementary eventual-concavity
argument below suffices for the asymptotic theorem.

For t=1 no limiting argument is needed. Write

    F(r)=phi(r)/(r-1)^2
        =integral_0^1 (1-s)/(1-s+sr) ds,
    g_1(r)=1/F(r).

On r>0, differentiation under the integral shows F'<=0. Cauchy-Schwarz
gives (F')^2 <= F F''/2, hence g_1'>=0 and g_1''<=0. The value at zero
follows by continuity. Equivalently, g_1 is an integral harmonic mean of
positive affine functions.

For completeness, the asymptotic theorem has an elementary proof that
avoids the Loewner characterization. Put x=log r; the exact quotient is

    g_t(e^x)=[e^(tx)-(1+t)+t e^(-x)]/[x-1+e^(-x)].

Direct differentiation gives eventual positive derivative and negative
second derivative: for 0<t<1,

    g_t'(r) ~ t r^(t-1)/log r,
    g_t''(r) ~ t(t-1) r^(t-2)/log r,
    g_t(r)-r g_t'(r) ~ (1-t) r^t/log r -> infinity.

For t=1 the corresponding formulas are 1/log r,
-1/[r(log r)^2], and r/(log r)^2. Choose R beyond which concavity and
monotonicity hold. For every sufficiently large d, the tangent intercept
at d exceeds max_[0,R] g_t, and the tangent slope is positive. That
tangent majorizes g_t on [0,R], while concavity gives the majorization
on [R,infinity). Taking its expectation under nu proves (1) for all
sufficiently large d, independently of the global concavity argument.

Finally, g_t(d)~d^t/log d, and the added 1 is negligible, proving the
classical asymptotic upper bound.

## 4. Classical lower bound

Put n=d-1 and eta=C/log n, for d sufficiently large that eta<=1. Use
an n-symbol erasure channel: the transmitted symbol is revealed with
probability eta and the remaining probability produces one common
erasure symbol. The uniform input attains capacity eta log n=C. Its
information ratio is n with probability eta and 1 otherwise. Thus

    M_t=1+C(n^t-1)/log n ~ C d^t/log d.

There are n inputs and n+1=d outputs, so this is within the stated
alphabet budget.

## 5. Quantum upper bound

Diagonalize each rho_x and sigma, with eigenvalues w_xi and q_j and
overlap S_xij=|<u_xi,v_j>|^2. The Nussbaum-Szkola probability/reference
pair is

    P(x,i,j)=p_x w_xi S_xij,
    mu(x,i,j)=p_x q_j S_xij,
    r(x,i,j)=w_xi/q_j.

The information random variable ell=log r on P-positive atoms satisfies

    E_P ell=C,  E_P e^(t ell)=M_t^q,
    sum mu phi(r)=C.

Furthermore,

    E_P e^ell = sum_x p_x Tr[rho_x^2 sigma^(-1)] <= d,       (2)

because rho_x^2<=rho_x and summing yields Tr[sigma sigma^(-1)]<=d.
For k>1, nonnegativity of phi and phi(r)/r=log r-1+1/r give

    P(ell>=k) <= C/(k-1).                                 (3)

Fix 0<t<1 and write L=log d. Take k=L-(2/t)log L, which is positive
and greater than one for sufficiently large d. On ell<k the contribution
to M_t is at most e^(t k)=d^t/L^2. On the complementary event, Holder's
inequality with (2) and (3) gives

    E[e^(t ell) 1_(ell>=k)]
        <= (E e^ell)^t P(ell>=k)^(1-t)
        <= d^t [C/(k-1)]^(1-t).

The first contribution is negligible and k/L tends to one. This proves
the quantum asymptotic upper bound. At t=1 equation (2) is the exact
bound d. This argument only requires mutual/Holevo information C;
capacity optimality is not used in the upper bound.

## 6. Quantum lower bound at an actual Holevo optimum

Choose p in (0,1-1/d) solving

    h(p)+p log(d-1)=C,

where h is binary entropy in nats. Then p~C/log d. Put

    q=(1-p,p/(d-1),...,p/(d-1)).

For x=0,...,d-1 use the pure states

    |psi_x> = sum_(j=0)^(d-1) sqrt(q_j) exp(2 pi i xj/d)|j>.

Their uniform average is diag(q). Each state has divergence exactly
H(q)=C from this average. The information-radius identity

    chi(a)=sum_x a_x D(rho_x||sigma)-D(sum_x a_x rho_x||sigma)

shows that the uniform input is Holevo-capacity-achieving and that the
channel's Holevo capacity is C. Because the states are pure,

    M_t^q=Tr[sigma^(1-t)]
          =(1-p)^(1-t)+(d-1)^t p^(1-t).

For 0<t<1 this has the required asymptotic value. At t=1 every q_j is
positive, and M_1^q=d exactly. Notice that the number of input states is
d, so limiting the input alphabet as well would not change the result.

The same leading envelope is attained by unrestricted classical joint
laws with mutual information C: simply take X=Y with law q. In that case
the identity channel has capacity log d and the chosen input is below
capacity. This observation isolates the role of classical optimality.

## 7. A second limit: fixed dimension and vanishing capacity

For each fixed integer d>=2 and each fixed t in (0,1],

    Q_t(d,C)-1 ~ (d-1)^t [C/log(1/C)]^(1-t),  C down to 0.

At t=1 this means the exact constant d-1 already proved. Meanwhile the
classical finite bound gives

    A_t(d,C)-1 <= C g_t(d).

Classical small-capacity moments are therefore at most linear in C,
while quantum moments have a fractional power (with the stated logarithmic
correction). At t<1 both moments tend to one, but their excess above one
has qualitatively different scaling. At t=1 the quantum supremum is
exactly d for every positive C, and equals one at C=0.

Proof of the quantum upper bound for 0<t<1: use the Nussbaum-Szkola
pair (P,mu) from Section 5, so D(P||mu)=C and E_P R<=d. Let L=log(1/C)
and T=1/C. Pinsker's inequality gives total variation TV(P,mu)<=sqrt(C/2).
For any delta in (0,1), on {R>=1+delta} the difference P-mu is at least
[delta/(1+delta)]P, and on {R<=1-delta} the difference mu-P is at least
[delta/(1-delta)]P. Taking delta=C^(1/4) therefore shows, uniformly over
the pairs, that P(|R-1|<=delta)=1-O(C^(1/4)). The typical event is contained
in {R<T}, so

    E_P[R;R<T] >= 1-O(C^(1/4)),
    E_P[R;R>=T] <= d-1+O(C^(1/4)).

Let H={R>=T}. The KL-cost argument gives P(H)<=C/(L-1). On its complement,
monotonicity of g_t and total KL cost C give

    integral_(H^c) f_t(R) dmu <= C g_t(T)
      ~ C^(1-t)/L = o((C/L)^(1-t)).

On H, f_t(R)<=R^(1+t)+t and mu(H)<=P(H)/T, hence

    integral_H f_t(R) dmu
      <= (E_P[R;H])^t P(H)^(1-t) + t mu(H)
      <= [d-1+O(C^(1/4))]^t [C/(L-1)]^(1-t)
           + t C^2/(L-1).

Adding the two parts bounds M_t-1 with the required leading constant.
This argument actually bounds arbitrary finite quantum ensembles of
Holevo information C, whether or not the prior attains capacity.

For the lower bound, use Section 6 with d fixed. The entropy equation
now gives p~C/log(1/C); the small-mass contribution
(d-1)^t p^(1-t) dominates the negative correction
(1-p)^(1-t)-1=O(p), proving the claim at an actual Holevo optimum.

For comparison, near the fully noisy d-symbol symmetric classical channel,
a Taylor expansion gives M_t-1~t(1+t)C. Thus classical linear order can
be attained; this note does not claim that g_t(d) is the optimal linear
coefficient at fixed d.

## 8. Unbounded moments above order two

Let t>1 and choose d with m=d-1 and log m>C. Fix a small epsilon>0.
Let eta in (0,1) be the unique solution of

    (1-epsilon) log[(1-epsilon)/(1-eta epsilon)]
        + epsilon log(1/eta)=C.                            (4)

The left side decreases continuously from infinity to zero; its
derivative is epsilon(eta-1)/[eta(1-eta epsilon)]<0. Also the first
term is nonpositive, so eta<=exp(-C/epsilon).

Put c_0=C+log(1-eta epsilon). For small epsilon, 0<c_0<log m.
Choose an m-input, m-output symmetric channel of capacity c_0, with
uniform optimal output. Such channels exist by continuously mixing the
identity matrix with the uniform channel. Append an unused output to
these m rows. Add one new row that chooses the m common outputs uniformly
with total probability 1-epsilon and the new output with probability
epsilon.

Use the m old inputs each with probability (1-eta)/m and the new input
with probability eta. The output has common probabilities
(1-eta epsilon)/m and new probability eta epsilon. Each old row now has
divergence c_0-log(1-eta epsilon)=C. Equation (4) gives divergence C for
the new row. The same information-radius identity proves that this is
a capacity-achieving input for a channel of capacity C.

The new-input/new-output cell alone contributes

    epsilon eta^(1-t)
        >= epsilon exp[(t-1)C/epsilon] -> infinity

to M_t. Both alphabet sizes equal d throughout. This proves classical
unboundedness. Diagonal density matrices embed the classical example,
so quantum unboundedness follows immediately.

## 9. Scientific interpretation and limitations

At fixed average capacity, higher positive information moments can still
grow almost like a power of the number of distinguishable symbols. The
classical capacity-optimality condition suppresses this growth by one
factor of log d. A noncommuting pure-state ensemble loses only the
(1-t)-th power of that factor. After taking the logarithm used in Rényi
divergence, the enhancement is the same log log d-log C for every fixed
order between one and two. Above order two, a finite alphabet alone
cannot bound the moment.

This compares precise information quantities, not achievable messages
per physical second, energy consumption, or a new law of nature. It is
compatible with the usual operational distinctions between Petz,
sandwiched, and optimized Rényi divergences. The limits t->0 and d->infinity
do not commute; differentiating these fixed-t asymptotics at zero would
not establish a variance theorem. The quantum construction can be almost
parallel pure states and does not imply a corresponding advantage for
a fixed measurement applied separately to each output.

## 10. Prior-art status

The classical KL-cost measure and its alphabet bound are already in the
user's pinned dispersion manuscript. Sason and Verdu, *f-Divergence
Inequalities*, arXiv:1508.00335v7, Theorem 38(b), equation (547), already
give the identical scalar bound M_t<=1+C g_t(R_max) under a pointwise
likelihood-ratio cap R_max. Their u_alpha at alpha=1+t is exactly our g_t.
Consequently the finite bound here is already a direct corollary for
channels with a uniform capacity-achieving input (where R<=d). The
proposed extension is to arbitrary capacity-achieving priors, whose
pointwise likelihood ratios need not be bounded by d: KL-cost weighting
provides E_nu R<=d, and concavity replaces the pointwise cap by that
average bound. Their Theorem 9 / Appendix B proves monotonicity of the
same scalar ratio; the inspected statements do not state its global
concavity. No novelty is claimed for its monotonicity or the
likelihood-capped formula.

The Nussbaum-Szkola representation,
Petz moments, Fourier ensembles and erasure channels are established
ingredients. Fixed-Shannon-entropy extremal Renyi norms, for example
Sakai and Iwata (2016), substantially overlap with the pure-state lower
construction and with the generic quantum moment envelope. The proposed
increment is the strict finite classical capacity-optimal envelope for
$0<t\le1$, its sharp large-alphabet scale and comparison with the quantum
envelope, the fixed-dimension small-capacity
comparison, and the order-two boundary in
one formulation. A targeted search did not locate this exact theorem;
that is not a priority conclusion. Expert/literature review is needed.

Primary sources and definitions to check:

- Sason and Verdu, *f-Divergence Inequalities*,
  https://arxiv.org/abs/1508.00335, Theorem 38(b), equation (547),
  and Theorem 9, equation (183).
- Sakai and Iwata, *Extremal relations between Shannon entropy and
  l_alpha-norm*, https://arxiv.org/abs/1601.07678.
- Tomamichel and Tan, *Second-order asymptotics for the classical capacity
  of image-additive quantum channels*, https://arxiv.org/abs/1308.6503.
- Nakiboglu, *The Renyi Capacity and Center*,
  https://arxiv.org/abs/1608.02424 (distinguish optimized capacities).
- Guillen i Fabregas, Land and Martinez, *Extremes of Error Exponents*,
  IEEE TIT 59 (2013), https://arxiv.org/abs/1212.1098,
  fixed-capacity binary-input symmetric extremals.
- Han and Verdu, *Approximation theory of output statistics*, and
  information-spectrum foundations for distinctions between moments and
  operational coding quantities.
