# Signed ordinary bases in the input-only bound

I reviewed [the exceptional-owner comparison](../uniform-owner/owner.md),
[the separated comparison](../uniform-separate/separate.md),
[the partner repair](../uniform-smallprice/partner.md) and
[the conditional comparison](../uniform-conditional/conditional.md)
against their C++ implementations. I found no blocking sign, interpolation,
range or quantifier error in these reductions. The coordinate change in
the partner argument is essential. The older assertion of convexity in
the original coordinate fails.

The conclusion under review is strict exclusion of the indicated
signed ordinary bases at \(V\ge\max(E_{d-2},B_d)\), for \(3\le d\le424\).
The transition at 74 comes from comparing those two independent
witnesses. The square-alphabet transition at 425 enters through an
upper bound on \(V\), and has a different index.

## Hypotheses passed across the proofs

Fix a global maximizer with \(d=n+1\) positive input masses and a full
basis of \(d\) independent ordinary cost columns of strictly positive
scales. Assume the dual inequality for all balanced columns, with
\(s_0=\sigma=2-h<2\), \(s_i=2+x_i>2\) otherwise. Positive scales and
invertibility matter in the row variation. An isolated dual inequality
at a fixed prior need not supply all the selected contacts used here.
See [the reduction](dual.md) and
[the exceptional-row proof](../uniform-input/exceptional.md).

* For \(0<h\le .75\), if row 0 owns a high it uses one column.
  Every ordinary row needs a strong high. Since two strong highs
  cannot share a column, each has exactly one. All these prices are
  positive by [the nonpositive-price proposition](../uniform-input/nonpositive.md).
  The unique strong column on each ordinary row must satisfy its
  strict row comparison. For example, subtract \(s_i\) times each
  row's unit cost in the common first-variation identity. In every
  other column row \(i\) strictly beats row 0, so its unique high
  must lose. Substituting the high equation into that comparison
  gives \(s_i<J_*(H,U_\sigma)\).
* The [small-offset argument](../uniform-smallprice/windows.md)
  and its corollary remove \(\min x_i\le h+.04\) and selected
  strict-comparison prices \(\le .05\). The latter implication also
  applies on a nonminimal row once \(\min x_i>h+.04\).
  These are the assumptions needed by the exceptional-owner checker.
* For \(\min x_i\ge1\) the separated argument can instead use one
  positive contact per ordinary row and the upper mass bound of
  [the repeated-owner theorem](../uniform-input/repeat.md).
  The nine dyadic slab coefficients in
  [separate.cpp](../uniform-separate/separate.cpp) are valid for
  the corresponding lower endpoints of \(\sigma\), including the
  rounding of \(1.6\) down to \(1.59375\). No order assumption on
  the chosen prices is required.
* For \(0<h\le.75\), no exceptional high and
  \(h+.04<\min x_i<1\), the separate
  [no-owner proof](../uniform-noowner/README.md) is required.
  Neither of the two preceding counts alone covers that interval.
* For \(h\ge .75\) and \(\sigma>0\), use the positive strong column
  with strict row comparison on each ordinary row. A possible
  nonpositive strong column lies at the minimum multiplier and
  cannot be the strict comparison there. This is stronger than
  mere existence of a positive column. For \(\sigma\le0\), the
  [origin argument](../uniform-input/origin.md) gives a largest
  entry \(H>s_i\) on each ordinary row. A positive price then
  satisfies the strict comparison since \(J_*(H,0)=H\).
  Nonpositive selected prices are covered separately. In particular
  \(h=2\) belongs to the closed slab starting at 2 in
  [outer.cpp](../uniform-conditional/outer.cpp).

These checks use the cited auxiliary results. I did not repeat the
complete numerical proofs of the repeated-owner, small-offset and
no-owner lemmas or the signed quadratic exclusion in this audit.

## Exceptional high and two types

At the exceptional high write \(r=H_0-1,\ t=(1-U_{2+y})/r\).
The two strict logarithm bounds in the owner proof give
\[
 P(t)=(t^2+t)r^2+[2t^2+(y+h)t-2]r+2(ty-h)<0.
\]
At fixed \(r>0\) the polynomial is strictly increasing on \(t\ge0\),
and \(P(1)>0\) for \(y>h\). For any candidate \(T\), the three
coefficients as a quadratic in \(r\) have positive leading and
constant coefficients and either nonnegative linear coefficient or
negative discriminant exactly as used for the sufficient test in
[owner.cpp](../uniform-owner/owner.cpp), function **cap**.
The bisection need only find a candidate passing its final directed test.

Dividing by \(t(2+r)\) and maximizing the bound on \(y\) in
\(m=2+r\ge2\) gives the displayed \(F_h\) in the owner proof.
On its first branch,
\[
 F_h'(t)=\frac{1-t}{t^2}\left[\sqrt{2(2-h)t}-2(1+t)\right]<0.
\]
On that branch \(t^3((1+t)F_h''+2F_h')\) is
\(4+4t^3-\tfrac12\sqrt{2(2-h)t}(3t^2-2t+3)>0\).
On the other branch \((1+t)F_h''+2F_h'=2h/t^3>0\).
The join has matching first derivatives. This verifies convexity of
\(F_h\) in \(1/(1+t)\) and therefore concavity of the increasing
inverse used for the chords. At \(h=0\) only the first branch occurs
on \(0<t<1\).

The short interval left of the turning knot needs a separate check
since \(y\) can be below \(h_1\) there. Replacing \(y\) by \(h+R\)
with \(R<.04\) makes the polynomial smaller and affine in \(h\).
Taking the smaller certified lower bound on \(1/(1+t)\) at the
two extremes corresponds to the larger candidate \(T\). The
polynomial increases in \(T\), so positivity at both ends persists.
To the right of that knot increasing \(h\) to \(h_1\) weakens the
original ratio inequality since the true \(tr<1\). This validates
the common upper-type mass bound independently of the partner
interpolation.

For either count, the two aggregate bounds bracket \(p_0\).
A **single pair** of mixing weights \(q_t\) interpolates the sums.
The law \(\nu_{it}=q_t p_i(1+r_t(x_i))\) then has total mass one,
\(E_\nu Y=V-2\), and the all-low pressure at a selected price is
\(E_\nu J=p_i\Delta\). The first-row bound after averaging over an
independent partner is \(c/[p_i(1+r_t(x_i))]\). Summing it against
\(\nu\) gives \(nc\), even if one type has weight zero. The potential
terms cancel. The two remaining corrections have nonpositive
expectations when \(V\ge K\), since \(A\) is independent of the
partner and \(\beta\) is independent of the first row.

## Why the repaired interpolation suffices

As \(m\to\infty\), \(J=m-1-Y+o(1)\), so a strictly convex \(Y(y)\)
makes the old midpoint assertion for \(J(y)\) fail. For example the
rational type with \(u=2,k=.75,h=.5\) has strictly positive
\(Y''\) on every finite piece. The proof now checks the
nondecreasing potentials separately on each type.

I get the repaired assertion by a three-term Jensen comparison.
For \(Y_*=\alpha Y_0+\beta Y_1\), let \(y_*\) be its inverse image.
Convexity and monotonicity of \(Y\), then concavity and monotonicity
of \(\psi\), give \(p=\psi(y_*)\ge q=\alpha\psi_0+\beta\psi_1\).
The exact identity
\[
 p(2+y_*)=\alpha\psi_0(2+y_0)+\beta\psi_1(2+y_1)+(p-q)\sigma
\]
shows that \(pW_{2+y_*}\) is bounded above by the matching weighted
sum of three low pressures. Adding \((1-p)W_\sigma\) gives the desired
convexity of \(J\) in \(Y\). The nondecreasing affine potential on
each piece becomes concave in \(Y\). This uses only piecewise
concavity of \(\psi\). There is no need to assert global concavity
across a knot. The [Lean partner lemma](../uniform-smallprice/Partner.lean)
also treats the local step.

The order of interpolation is material. First vary \(h\) at a
partner knot where the coefficient \(\beta\) is independent of \(h\).
Then fix \(h\) and vary the partner, interpolating \(\beta\) linearly
in \(Y\). At fixed first endpoint keep \(f\) common across prices
and weight \(A\) by the positive denominator minorants. Finally
vary the first row, using joint convexity of \(f^2/D\) and concavity
of \(-\beta Y_t(x)\). Both implementations supply these quantifiers.
In particular **corner** uses a single \(f\) across both prices and
all partners and shifts. The final strict checks use the candidates
themselves, independently of the optimizer that proposed them.

A useful independent derivative check is to put
\(a=\frac12\log(H/U)>0\). Stationarity gives
\(H,U=(s/2)a e^{\pm a}/\sinh a\). Then
\[
 \frac{\partial_s\Delta}{H-U}
 =\frac{\varphi(H)-\varphi(U)}{H-U}
 =\log(s/2)+\log(a/\sinh a)+a\coth a-1>0.
\]
The last two variable terms have derivative
\(1/a-a/\sinh^2a>0\) and limiting sum zero after subtracting one.
Joint convexity follows by adding the low maximum to the negative
high minimum, each a supremum of affine functions. Subtracting
\(\partial_s\Delta\,(x_r-x_l)(\psi_r-\psi_l)/(4\psi_l)\)
from the tangent covers the maximum chord-product loss after
multiplication by \(\psi_l\). The rational version of this charge
in **separate.cpp** is algebraically identical. On subdivided
first-row knots the potential is rounded upward, strengthening
the inequality because its first-row sign is negative.

## Conditional count and nonpositive prices

For \(\mu_i=p_i/(1-p_0)\), \(Z=p_0/(1-p_0)\) and
\(M=E_\mu s_i\), the two inequalities
\[
 h/(M-2)\le Z\le (M-K)/(K-2+h)
\]
give \((M-K-h)(M-2+h)\ge0\), hence \(M\ge K+h\). The bound
\(Z\le e-1<1.72\) follows from the mass cap in the
[cone proof](../uniform-cone/quadratic.md). For \(h\ge2\) the
origin identities give \(h\le(e-1)(V-1)\) and
\(M=V+Z(V-2+h)<6(K+1)\). For \(h\le2\) the smaller cutoff
\(3(K+1)\) suffices. The slab clipping in **verify** is in the
safe direction. The floor test uses \(x_iG_{s_i}(0)\ge hW_\sigma(0)\)
at the lower \(h\) endpoint, enlarging the high and reducing the
low pressure in the attempted contradiction.

At a nonpositive chosen price, balance gives
\(\mu_i(s_i-1)<\mu_i(H-1)\le Z\).
The origin Hessian bound and Jensen give \(s_i<2+Z(M-2)\).
The test in **box** uses upper bounds for both \(Z\) and \(M\)
for this exclusion, and a lower bound for \(1+\varphi(s_i/2)\)
in the denominator of the bound on \(Z\). Either that denominator
or the unconditional upper bound \(1.72\) is used for both ends of
the mean slab. Importantly, the inequality
\(\mu_iD\le E_\mu J\) gives \(cD/E_\mu J\le c/\mu_i\),
the direction needed in the squared estimate. No contact equality
at an invented positive price is required.

For positive prices the upper bound on the exceptional part is
affine in the mean \(M\). The maximum of
\(W_{2-h}/(K-2+h)\) on a slab is bounded by the maximum of
its endpoint values because the numerator is convex and the
denominator positive affine. The alternative expression for
\(h\ge2\) follows by replacing \(Z(K-\sigma)\) by \(M-K\)
and using the positive part of the remainder.

For the \(j=3\) correction, writing \(u=U_t,\ v=-\log u,\ b=t-2u\)
gives \(u_t=uv/b\) and
\[
 (W_t+3z_t)''=\frac{uv}{b^3}[vb^2-3(tv-2b)].
\]
At \(u\ge1/4\), \(v\le2(1-u)\) implies \(tv\le2b\).
For \(u<1/4\), \(b>2.15\) and \(tv-2b\le.20\).
These bounds are valid on the checked domain \(t>2.65,\ 0\le l\le3\).
For price interpolation, the allowance
\((l_1-l_0)(z'(l_0)-z'(l_1))/4\) has the correct sign and size
for a concave function. For the exceptional deficit the code uses
the same rounded-down multiplier for both enlarged endpoint values
and their derivative bounds. This gives a majorant across the
interval even when the rounded multiplier differs from its true value.

In **prove**, \(f\) is common to both means and prices. Each
price has two mean coefficients \(a_0\ge a_1\ge0\), giving
concavity of \(a(M)(M-t)\). Interpolation in \(M\) precedes
denominator-weighted interpolation in price and the perspective
step in the first multiplier. In the latter step the partner
majorant is fixed across the first-coordinate interval. For the
unbounded ray, the minimum of
\(b(b-1)/u-2b+\log(Bb)-200/B\) for \(b>1\) is zero at the
specified \(u\), by the derivative \((2b-1)(1/u-1/b)\).
The same check applies to the two-type ray with the constant
\(200/B\) removed.

## Arithmetic and independent checks

The [shared arithmetic](../uniform-small/interval.hpp) assumes
binary64 with gradual underflow, round to nearest and unfused
ordinary operations. The supplied replay scripts disable contraction
and fast math. The directed tests use adjacent representable numbers
or MPFR as indicated in each checker. Even with the optional MPFR
flag, explicit adjacent-number operations in the inner loops remain.
In the reduced logarithm, the dyadic mantissa and its rounded-down
table knot give \(0\le t\le1/256\), so the degree-six and degree-five
alternating partial sums give lower and upper bounds. Root proposals
must pass enclosing residual signs or the stated endpoint cases.
The checked tails use strict inequalities. I found no path converting
a failed search or an exhausted bisection into a successful certificate.

I checked the saved transcripts for completeness and the target
indices independently. I did not repeat the large C++ runs. The
three counts have different counter definitions. In particular
the conditional leaves omit boxes discarded by necessary conditions.

| Transcript | Ordinary counts \(n\) | Slabs | Reported boxes or leaves |
| --- | ---: | ---: | ---: |
| [Separated](../uniform-separate/separate.log) | 2–423 | 3,818 | 6,969,420 |
| [Owner](../uniform-owner/complete.log) | 2–423 | 5,016 | 14,758,999 |
| [Conditional](../uniform-conditional/complete.log) | 2–423 | 58,367 | 31,325,151 |

An exact rational test using the supplied enclosures of \(E_{n-1}\)
gives \(E_{71}-B_{73}\in(.000719879,.000719881)\) and
\(E_{72}-B_{74}\in(-.000730484,-.000730482)\).
The gap is positive through 73, negative thereafter up to 424,
with smallest certified separation at 73.
For \(n=423\) the upper bound on the enlarged dimension is
\(K_1(425)=B_{424}\). For \(n<423\) it is \(E_n\).
All enlarged bounds are strictly below both 70 and the target plus one.

Run this short check from the directory containing the three proof
folders. It uses the atanh series through power 35, with tail
\(18/(8\cdot37\cdot3^{37})\) per reduced log. The last three
scalar checks validate endpoint inequalities from the origin and
tail arguments. The program treats the supplied enclosures of
\(E_k\) as inputs. See [the witness audit](witness.md) for the
independent enclosure checks.

~~~sh
python3 -B - <<'PY'
from fractions import Fraction as F
from pathlib import Path
from re import findall
def L(t):
    x=F(t)
    k=0
    while x>=2:
        x/=2
        k+=1
    assert 1<=x<=2
    z=(x-1)/(x+1)
    def S(q):
        return sum(2*q**i/i for i in range(1,36,2))
    a=k*S(F(1,3))+S(z)
    return a, a+(k+1)*F(18,8*37*3**37)
slopes={}
for row in Path('uniform-small/all.log').read_text().splitlines():
    d,a,b,*rest=row.split()
    if not d.isdigit():
        continue
    n=int(d)+1
    assert n not in slopes
    slopes[n]=(F(int(a),10**9),F(int(b),10**9))
assert sorted(slopes)==list(range(2,425))
dif=[]
for n in range(2,424):
    l,u=L(n)
    bl,bu=(n-F(1,n))/u,(n-F(1,n))/l
    el,eu=slopes[n]
    lo,hi=el-bu,eu-bl
    assert (lo>0 if n<73 else hi<0)
    lim=slopes[n+1][1] if n<423 else bu
    assert lim<min(70,max(bl,el)+1)
    dif.append((min(abs(lo),abs(hi)),n+1))
    if n in [72,73]:
        print('d',n+1,'E minus B',float(lo),float(hi))
print('minimum gap d',min(dif)[1])
q=F('4.92')
assert 2*(q-1)>q*L(q)[1]
q=F('2.46')
assert L(1+L(q)[0])[0]>1-1/q
q=F(375)
assert q*(L(q)[0]-1)+1>200
for name in ['uniform-separate/separate.log','uniform-conditional/complete.log','uniform-owner/complete.log']:
    data=[list(map(int,findall(r'\d+',r))) for r in Path(name).read_text().splitlines() if r.startswith('PASS n ') or r[0:1].isdigit()]
    assert [r[0] for r in data]==list(range(2,424))
    print(name,len(data),'sizes',sum(r[1] for r in data),'slabs',sum(r[2 if len(r)==3 else 3] for r in data),'boxes')
PY
~~~
