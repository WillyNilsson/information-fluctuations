# Independent scalar and equality audit of the full capacity curve

27 December 2026. **No blocking issue found.** I checked the algebra, domain coverage, endpoint behavior and equality arguments of the upper branch. In particular, the transfer to a larger comparison parameter, the \(K_0\) split for arbitrarily small \(l\), and the final absorption of the \(D\) term all work. The claimed penalty \(\lambda S/12\) follows. This is a written mathematical review and a rational-arithmetic replay, without Lean verification.

## Scope and versions

The all-\(l\) review used these SHA-256 digests.

~~~text
bcf1b408bf35bec721961dd43aa06902b9381840e230c497a11232789507cc4b  uniform-transition/full.tex
a5c117bd856fa23704ef117594897f549b2b429b6c4d8143709dc2903428934b  uniform-prior/prior.tex
dd669eecf583a1adb520048bbe38cca1b79b299c120a0d4c1a754b970a537778  uniform-prior/budget.py
aefbf44b24d3852aad19fadcf771a6784fe3001108361693ee2338bc34b46497  uniform-partner/body.tex
0985f950517e5200e0414047f8681a66f3263ab8ed27023dd60d0c88d40e6899  uniform-partner/constants.py
~~~

I independently reviewed the main proof and the prior appendix. I wrote the partner appendix and extended it to \(\epsilon\le4\eta\) after the change of comparison parameter. My subsequent check of that appendix is a self-review. I also reviewed the earlier proof using uniform-prior/budget.md and uniform-highcap/window.md. The new argument supersedes its use of a separate window. For the lower branch I checked that the statement and equality description agree with uniform/unrestricted.tex, including its endpoint and dimension conventions. I did not repeat the separate computer-assisted lower-branch proof or assess novelty, attribution or bibliography.

## Clarifications worth retaining

* Uniformity at positive capacity applies under the input budget. With just an output budget, only the totals on each class of identical active rows are uniform. The reviewed revision now says this. At zero capacity the prior can be arbitrary. It would be clearer to write “For \(C>0\) the prior on the \(d\) inputs is uniform.”
* In the transfer proof, the subtraction of \(c\eta\) in \(-\Theta'\) matters. The separate inequality \(vcQ-1\le c(Q-1)\) need not hold near \(\eta=0\). Instead use \(vcQ-1\le c(Q-1)+(c-1)\) and \(2(c-1)/.88<c\). The complete bound in the manuscript is correct.
* The statement after the small-error calculation that a loss needs \(\epsilon<4\eta\) is true including the strict endpoint. One sentence can make this explicit. At \(u=3\), \((G-a\Delta)/(\lambda t)\ge j(3)-.18-.48>0\). The averaging step already uses a weak inequality there.
* The join comparison for \(a<0\) follows immediately from \(\Delta\ge0\). In the square completion one can replace \(a\) by its positive part to avoid multiplying an upper estimate by a negative number.

## Identities and transfer

For an active row, \(\mathbb E_i u_i\) is that row's contribution to \(M\), and \(d\,\mathbb E b(u_i)=x_iD_i\). A zero row contributes \(D_i=1\) and vanishing posterior quantities, giving the same identities after padding. The active-row condition follows by varying mass between any two positive inputs and differentiating mutual information at the maximizing prior. Conditional expectation of \(-\log u_i\) is \(\delta-\log x_i\). Thus \(x_i\le e^\delta\), even if some other input is missing.

The identity \(\lambda\log(v/l)=2(v-l)\) gives \(g(v)=g(l)=-vl\), both slopes equal to \(\lambda-v-l\), and \(D_*/d=dm+\lambda\delta+\theta\). Expanding the weighted posterior sum gives
\[
 d\,\mathbb E W_\lambda=D-D_*-\sum_i a_i^2(D_i-\lambda\delta-\theta)
       +\lambda\sum_i(1-a_i^2)\log x_i .
\]
The last sum is \(-\sum_i a_i^2 H(a_i)\) since \(\sum_i a_i=0\). At \(x_i=0\) the continuous limit of \((1-a_i^2)\log x_i\) is zero, \(H(-1)=-1\), and \(a_i^2D_i=1\) supplies the missing row. No step divides by an absent prior.

The parameter bounds use \(v-l=1-c\eta\), \(nv/\eta\ge n^2\), and \(Q\le (73/144)T\). The polynomial factors in the four products have logarithmic derivatives in \(T\) bounded above by \(\max(2\cdot.507/(.507T-1),2/(1+T))<1/2\) for \(T\ge8.6\), treating \(c\) as fixed. This is enough both at fixed \(d\) and on \(\eta=1/d\) because \(c\) decreases there. The maximum envelopes therefore occur at \(d=74,\eta=1/74\). The derivative \(Q'(\eta)\) is negative, so \(dM_s/dC=d\lambda\) decreases strictly and the upper arc is strictly concave.

At fixed \(u,\beta\), differentiating \(Qdm+\Theta=QD_*/d-\delta\) is valid because \(d(D_*/d)/d\delta=\lambda\). This yields
\[
 (QW_\lambda)'=\sum_i\beta_i b(u_i)-D_*/d+\Theta'\sum_i a_i u_i .
\]
Here primes refer to \(Q\), with \(\Theta=c\eta Q+\log v\). The manuscript's expression for \(-\Theta'\) follows by inverting \(Q'(\eta)\). Its lower sign uses \(vc\ge1,\ Q>4,\ 1-c\eta\ge72/73\). With the upper estimate explained above, whenever \(\epsilon\ge4\eta\) the derivative exceeds \(\eta(4\cdot.86-2-2\cdot.48/.88)>0\). Every intermediate \(\eta'\) from \(\eta\) to \(\widehat\eta>\eta\) satisfies \(4\eta'\le\epsilon\) and all actual priors remain within its enlarged \(P\) bound. Thus transfer is strict in exactly the stated direction. In particular the row identities need only hold at the actual capacity.

## Prior cost at every positive \(l\)

For \(D_i>0\), under conditional weights \((1-u_i)/D_i\) the mean of \(1/u_i\) is at most \((d/x-1)/D_i\). The weighted expectation of \(f(1/u_i)\) times \(D_i\) is exactly \(\delta+w\). The integral formula for \(f\) makes it increasing and concave termwise. At zero error \(u_i=1\) almost surely in that row. For \(D_i\le.36\) the Jensen argument exceeds 177, validating the \(.03\) increment. If \(D_i>.36\) the entire trial error is already smaller.

Direct differentiation gives \(L'=-1/(vl)\), \(b_0'=-d\), \(R=(n+d/(2b_0))lL\), and both displayed derivative ratios in the prior appendix. For the second,
\[
 2b_0+c/b_0\ge3,\qquad
 (2b_0+c)/v\le(2+74/73)(74/73)<4.
\]
The first follows from monotonicity on \(b_0\ge1-1/n\), with endpoint value \(3+2/(n(n-1))\). This proves \(\lambda R'/\delta'>2.5/L\). The envelope \(dlL<.12\) follows by increasing \(l\log(1/l)\) to the join. Monotonicity then gives the quoted \(\lambda,R,\delta\) bounds.

For fixed \(w\ge-.13\), integration of the formula for \(H'\) gives the affine lower bound on both sides of zero. For \(K>0\), \(0<z=\lambda K<.36\) and \(z\le(23/150)e^w\), so \(J>\log d+.8\). The logarithmic trial is increasing in its error argument all the way up to \(z\). The split works without an upper bound on \(L\).

* When \(K\le K_0=2\eta L^2\), \(z\le4\eta L\), whence \(J\ge L-\log(4L)-1.10>.4L\). The last gap is positive at eight and increases thereafter. Hence \(\lambda R'J>\delta'\).
* When \(K>K_0\), \(J\) decreases as \(K\) increases at fixed parameter and \((KJ)'=J-1>0\) on the segment from \(K_0\) to the trial value. At \(K_0\), \(J>.4L\) and \(\lambda' K_0/\delta'=4(b_0/v-dlL)/L>3/L\). Therefore \(\lambda' KJ>\delta'\).

This proves strict increase of \(F\) in \(l\). Feasibility of the fixed \(w\) as an actual row at each comparison value is unnecessary, since only its numerical range enters the trial. At the join, \(\dot\lambda_*/\lambda_*=1/(n-1)-1/\log n\), and \(\dot R_*<\dot\delta_*<0\). The two inequalities from \(.8(n-1)>t(t+.8)\) give the asserted decrease in \(t=\log n\). Both reductions keep \(K>0\).

At the final endpoint \(w+B>0\) for both chosen tangent lines, so replacing the trial by its upper estimate preserves the upper bound. Expanding \((e^w-1)^2 H(e^{-w}-1)\) gives \((2e^w-1)w-e^{2w}+e^w\). The stated series coefficients, vanishing terms, positive tail and discriminant of the quartic in \(w\) check out. The negative-\(w\) tangent gives a concave quadratic positive at both ends, including zero. The same row cost holds at a missing input by \(D_i=1\), \(H(-1)=-1\) and the uniform parameter bounds.

## Small coordinates and largest coordinate

For the additional all-\(l\) case in the partner proof, \(\epsilon\le4\eta\) implies \(\log\epsilon+A\le\log(4\sqrt{l/v})\le\log(4/n)\). The derivative of \(\eta\log(nv/\eta)\) is \(\log(nv/\eta)-1/v>0\). Hence \(\alpha(n-1)\le4\eta Q<.24\), which gives both the original tail bound and \(2\alpha<.007\). The latter bound is important since the old estimate \(2\alpha\le.18\epsilon\) need not hold for arbitrarily small \(l\). In the negative-slope, negative-deviation case, the new \(H=\max(.007,.18\epsilon)\) bounds both the numerator shift and the denominator loss. The separate maximum for \(H=.007\) is below \(.119\). All other estimates use only the retained bounds. At the join the partner lemma covers every allowed \(\epsilon\). Its bound implies the manuscript's \(.12+.68\epsilon\), including the strict remainder for \(a=0,\ t\ne s\).

Expanding the two \(g\) remainders around \(v,l\) independently gives the manuscript's \(G,\Delta\), with the coefficient \(1-1/n^2\) in the difference. For \(t<0\), \(J(\epsilon,\eta)\le |t|\) and \(c\kappa+\lambda/n+(1-1/n^2)\eta=c-\lambda\). This gives a loss coefficient bounded by \(.17/(2\cdot.88)<.12\). For \(t>0\), \(J(1-\epsilon,v)\le t^2/1.8\) and \(\lambda/1.8<1-1/n^2\). The constrained minimum over \(k\in[0,.48]\) has the claimed split at \(u=.72\). The convex branch has value \(>.008\) and slope between 0 and \(.013\) at \(.8\), giving a strictly positive tangent throughout. The continuous endpoint \(\epsilon=0\) requires no smaller-coordinate derivative.

At the join the binary divergence difference upon reflection is \((2z-1)\log n\), exactly the difference of the quadratic terms. Thus the representation using \(\min(y,\epsilon)\) holds. The bound \(j(.45)/.45-.06>.378\) and the two concavity intervals give the claimed positive lower bounds. The tangents at \(l\) and \(1/d\) have the required signs because \(g(1/d)=g(l)=m\), \(g'(1/d)=\lambda-2/d>0\), and \(g\) is strictly convex between them. The only possible loss outside the near range has \(y\le1.45/d\), hence \(\epsilon>.98\), and coefficient \(1/(4\cdot.86\cdot.378)<.78\).

## Averaging, equality and alphabet constraints

The smaller-coordinate estimate charges only \(S-a_j^2\). For \(\epsilon\ge.98\), \(.12+.68\epsilon>.78\), so the unused \(a_j^2\) term covers the largest-coordinate loss at the join. The near loss uses the event \(\{j=i,\epsilon\le4/d\}\), whose probability is at most \(p_i/(1-4/d)\) by the posterior mean. Thus
\[
 D-D_*\ge \lambda S\left(3/8-.12-\frac{.12\cdot1.14}{1-4/d}
                     -.68\cdot1.14\,D/d\right).
\]
Here \(d\,\mathbb E\epsilon\le\sum_i x_iD_i\le1.14D\). Since \(S=\sum x_i^2-d\le dP\), moving the \(D-D_*\) contribution to the left gives a positive multiplier at most \(1.027132\). The remaining right coefficient exceeds \(.08943\), so their ratio exceeds \(.087>1/12\). This does not assume \(D\le D_*\) or full support.

Equality forces \(S=0\). The strict transfer and the two strict scalar cases then allow only a permutation of the symmetric posterior or the uniform posterior at the join. Expected entropy is \(\delta\) while that of the uniform posterior is strictly larger. Thus it has zero mass. Mean balance forces weight \(1/d\) on each high position. At \(C=\log d\), input entropy forces a uniform prior and noiseless recovery. For an output bound alone the fixed-\(q\) polytope has vertices with at most \(d\) active rows since normalization is already a consequence of the output equations. Each active row occurs in some vertex of a convex decomposition and every such vertex at equality attains the symmetric bound. With just \(d\) outputs there is no room to split outputs there, so input copies are the only additional freedom. At \(C=0\) every row agrees and \(M=1\). On the positive lower branch, the companion's informative output masses \(C/((d-2)\log n)\) sum to \(C/C_*\), leaving exactly the independent erasure described in the manuscript.

The measurable-output extension of the input inequality also follows by preserving all active row means, all row divergences and \(M\) in a finite convex representation. Dropping inactive rows preserves the capacity attained at the given prior. Zero components use \(0\log0=0\). The upper-branch equality proof works with almost-sure likelihood ratios. The manuscript appropriately limits the measurable-space assertion about equality to the upper branch.

## Earlier window check and replay

The earlier restricted prior proof and the wider endpoint window are consistent with the new result. I checked the conditional Jensen estimate, the estimates of \(Rdl/\lambda\) and \(P/\lambda\), the signs of both modified derivatives, the separated error bound, and the tilt remainder for the window. In particular \(-\theta-dm\ge(\lambda-dl)\eta\ge0\), and the quadratic losses near a vertex cost at most \(R(4\epsilon_0+2\eta)\) per small-coordinate entropy remainder. The \(1.125\) and piecewise \(T(L)\) factors use different one-sided exponents. The final curvature \(F''(x)<-.182\) and loss \(.073\) imply \(.091-.073-.2\cdot.0115>.01\). Neither the endpoint window nor its contender assumption is needed in the all-\(l\) proof.

Commands run from the review root, all successful.

~~~sh
python3 -B uniform-transition/constants.py
python3 -B uniform-prior/budget.py
python3 -B uniform-partner/constants.py
python3 -B uniform-highcap/window.py
~~~

The following independent checks use exact rational bounds for the exponential and a geometric remainder. All eight groups passed.

~~~sh
python3 -B - <<'PY'
from fractions import Fraction as R


def verify(name, *facts):
    if not all(facts):
        raise ArithmeticError(name)
    print("PASS", name)


def exp_bounds(x):
    x = R(x)
    if x < 0:
        l, h = exp_bounds(-x)
        return 1/h, 1/l
    if x > 14:
        raise ValueError(x)
    t = s = R(1)
    for k in range(1, 61):
        t *= x/k
        s += t
    return s, s+t*x/61/(1-x/62)


def ln_gt(x, y):
    return exp_bounds(y)[1] < R(x)


def ln_lt(x, y):
    return exp_bounds(y)[0] > R(x)


u = R("1.014")
r = R(74, 73)
t = R("8.61")
q = R(".507")*t
delta = (1+t)/74
p = R("1.07")*delta
verify("primary parameter bounds",
       r < u, R(73, 144) < R(".507"), ln_gt(73, 4), ln_gt(74, "4.30"),
       ln_lt(74, "4.305"), delta < R(".13"),
       exp_bounds(".13")[1]-1 < R(".13")*R("1.07"), p < R(".14"))
verify("four uniform products", u*q/74 < R(".06"),
       u*(q-1)*p < R(".48"), u*u*(q-1)**2/74 < R(".16"),
       (u*q-1)**2/74 < R(".17"))
verify("prior split", 3-(2+r)*r/8 > R("2.5"), 4*(R(72,73)-R(".12")) > 3,
       ln_lt(32, R(".6")*8-R("1.10")), ln_gt(R(150,23), "1.8"),
       R(".23")*(1+R(3,8)+R(".17555")) < R(".36"))
verify("comparison transfer",
       2*R(72,73)*3 > u,
       2*(u-1)/R(".88") < 1,
       R(".86")*4-2-2*R(".48")/R(".88") > 0)
verify("negative deviation bound",
       R(".8")-R(".25")-R("1.25")/73 > 0,
       R(".17")/(2*(1-2*R(".06"))) < R(".12"),
       R(".25")/R("1.8") < 1-R(1,73**2))
verify("positive deviation",
       ln_gt("1.72", ".54"),
       (R("1.72")*R(".54")-R(".72"))/R(".72")**2 > R(1,3)+R(".06"),
       ln_gt("1.8", ".5877"), ln_lt("1.8", ".588"),
       R("1.8")*R(".5877")-R("1.48")*R(".8")-R(".06")*R(".8")**2+R(".1728") > R(".008"),
       0 < R(".5877")-R(".48")-R(".12")*R(".8"),
       R(".588")-R(".48")-R(".12")*R(".8") < R(".013"),
       R(".008")-R(".08")*R(".013") > 0)
j = (R("1.45")*R(".37155")-R(".45"))/R(".45")
verify("join curvature", ln_gt("1.45", ".37155"), R(74,72) < R("1.028"),
       j-R(".06")*R(".45") > R(".163"),
       j/R(".45")-R(".06") > R(".378"),
       ln_gt(4, "1.38"), R(4,3)*R("1.38")-1-R(".18") > R(".56"),
       ln_gt(37, "3.61"), R("3.61")-1-(R("1.028")*R("4.305")-R(".5"))/2 > R(".56"),
       R(".48")/R(".86") < R(".56"), R(".14")/R(".86") < R(".163"),
       1/(4*R(".86")*R(".378")) < R(".78"))
A = R(".12")*R("1.14")/(1-R(4,74))+R(".12")
B = R(".68")*R("1.14")
C = R(3,8)-A-2*B/74
E = 1+B*R(".25")*R(".14")
verify("averaging", R(".12")+R(".68")*R(".98") > R(".78"),
       1-R("1.45")/74 > R(".98"), C > R(".08943"),
       E < R("1.028"), C/E > R(".087") > R(1,12))
PY
~~~
