# A two-symbol witness and strictness of the finite envelope

13 December 2026. Addendum to `RENYI_RESOURCE_ENVELOPE.md`.
The exact binary capacity witness and order-two strictness are formalized
in `InformationUnification.Capacity`. The full non-strict fractional
capacity envelope is now proved in `CapacityFractional`; the additional
general-order strictness and uniqueness arguments below remain written
proofs. See [the verification ledger](VERIFICATION.md). Priority is
not established.
The binary Z channel used here is an established example, not a discovery.

## 1. Smallest nontrivial rational witness

Consider

    W = [[1,   0],
         [1/2, 1/2]],
    p = (3/5, 2/5),
    q = pW = (4/5, 1/5).

Every quantity in this display is rational. The two row divergences from q
are, exactly,

    D(W_0||q)=log(5/4),
    D(W_1||q)=(1/2)log(5/8)+(1/2)log(5/2)=log(5/4).

Consequently, for every input prior a, the information-radius identity is

    I(a,W)=log(5/4)-D(aW||q) <= log(5/4).

Equality holds at p, so p is capacity-achieving and C=log(5/4). It is
also the unique optimal prior, because the two rows are distinct and the
output map is injective on the binary input simplex.

The positive-probability likelihood ratios and their probabilities are

| Likelihood ratio R | Probability under pW |
|:--|:--|
| 5/4 | 3/5 |
| 5/8 | 1/5 |
| 5/2 | 1/5 |

Thus max R=5/2>2, even though there are only two inputs and two outputs
and the input is exactly capacity-achieving. The statement `R<=d at
capacity` is false in the smallest nontrivial alphabet. A uniform optimal
input was an essential condition in the simpler pointwise argument.

For every real t,

    M_t=(3/5)(5/4)^t+(1/5)(5/8)^t+(1/5)(5/2)^t.

In particular,

    M_1=11/8,
    M_1-1=3/8.

The new alphabet bound at t=1 is

    M_1 <= 1+log(5/4)/(2 log 2-1)
         =1.5776515884604247...,

whereas directly applying the established pointwise bound using the true
maximum ratio 5/2 gives 1.6349512519471932.... The actual value is 1.375.
This example demonstrates that the hypotheses of the two bounds differ;
it does not assert that every use of earlier inequalities must be weaker.
Applying earlier bounds separately to the rows can give further useful
refinements when the whole channel is known.

The KL-cost mean is also explicit. Writing phi(r)=r log r-r+1,

    E_nu R
      =[11 log 5-19 log 2-3]/[8 log(5/4)]
      =0.8593238506678144... <2.

This illustrates how a cost-weighted average can remain controlled even
when an individual likelihood ratio exceeds the alphabet size.

## 2. A short proof of the input-alphabet bound

For n active inputs, p_x>0 and every row likelihood satisfies R<=1/p_x.
At a capacity-achieving input each row divergence is C. Applying the
established pointwise likelihood-capped inequality to each row gives

    M_t <= 1+C sum_x p_x g_t(1/p_x).

The concavity of g_t then gives

    sum_x p_x g_t(1/p_x) <= g_t(sum_x p_x/p_x)=g_t(n).

Thus the new input-alphabet bound can also be presented as an averaging
extension of the known inequality. The output-alphabet improvement still
uses the KL-cost argument in the main note, which yields the smaller
of the two counts. This alternate proof makes the dependence on existing
functional-domination results particularly transparent.

## 3. The finite universal bound is always strict at positive capacity

For a finite channel at C>0, discard inactive inputs and unused outputs;
write n,m for the remaining counts. Put

    k_xy=q_y phi(R_xy),
    T=sum_(x,y) p_x k_xy R_xy.

Then every row of k sums to C and every column obeys sum_x p_x R_xy=1.
The following are exact nonnegative deficit identities:

    nC-T=sum_(x,y) k_xy(1-p_x R_xy),
    mC-T=sum_(x,y) p_x R_xy(C-k_xy).

Both deficits are strictly positive.

For the first, if some W_xy=0 then k_xy=q_y>0 and the corresponding
summand is positive. If all W_xy>0, there are at least two active inputs
(otherwise capacity is zero), so p_x W_xy<q_y and hence p_x R_xy<1 for
every cell. Some k_xy is positive because C>0, again giving strictness.

For the second, every k_xy<C. Indeed, equality at one cell would force
all other entries in its row to have phi(R)=0, hence R=1. The row mass
condition then forces R=1 at the selected cell as well, contradicting
k_xy=C>0. Since the weights p_x R_xy in each column sum to one, each
column has a strictly positive deficit.

It follows that

    E_nu R=T/C<min(n,m).

Since g_t is strictly increasing for every 0<t<=1,

    M_t <= 1+C g_t(T/C)
         < 1+C g_t(min(n,m))
         <= 1+C g_t(d).

Hence no positive-capacity finite channel attains the stated finite
alphabet bound exactly. The erasure constructions establish sharp leading
asymptotics as d grows, not exact equality for fixed d and C.

This proof supplies a channel-dependent quantitative improvement by
replacing d with T/C. It does not by itself establish the exact supremum
at fixed (d,C), or a sharp positive gap depending only on those two
parameters. No such stronger result is claimed here.
