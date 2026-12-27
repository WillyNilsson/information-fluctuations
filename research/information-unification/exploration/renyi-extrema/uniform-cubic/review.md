# Independent review of the cubic moment optimizer

Reviewed on 27 December 2026. **No blocking issue found.** I checked the order-three reduction, the fixed-capacity derivative, both analytic regions, interval arithmetic, region coverage and optimization argument. The global result still depends on the interval sign certificate. I inspected the implementation and existing run and did a separate rational check of the constants and transition. I did not repeat the full MPFR computation. The diagonal uniqueness proof and zero-capacity expansion below are additional derivations.

## Review scope

Reviewed SHA-256 digests, in order.

~~~text
6e915484b756934ed1cdc48f797c3280462bcd12d87c244f975742ad32545ecb  cubic.tex
d1b3b12f9a31a12fbce4f0e9b8088f2f4cc381ecd396ec5d65983c0e8fbe34e7  cubic.cpp
6a53bd6b2efa878cb0cfc069aa671db236804c6686f7cecb63dfd375ca5b7301  mpfr.log
69f75ac98ae5eca4b7fbf16dba0c59cc97956c31181776631d7938427ac2cd5f  ../uniform-binary/directed.hpp
db4821359fef53c9430f1734d09c955b88025dfbffbf18fa46a859f799809604  ../uniform-order/nodes.tex
~~~

Minor changes worth making before release.

* Restrict the abstract's asymmetry and uniqueness statement to interior capacities. At zero every capacity-achieving prior works, the two rows agree and all used outputs collapse to one posterior. At \(\log 2\) there is perfect recovery.
* In the companion's last paragraph on order three say “nondecreasing affine” since the weight is constant at \(p=1/2\).
* Update the comment at cubic.cpp line 53 to \(B\in[0,1/64]\) as in line 167. Its variable y means \(B\), different from the output mass. Consider making the log print FULL_MPFR versus quick mode and renaming “centered” to “midpoint sign”. A scheduler priority warning in the existing log does not affect the arithmetic.

## Reduction and derivative

For \(0<C<\log 2\), a capacity-achieving binary prior is interior, the two row divergences equal \(C\), and the row vectors differ. In the companion's argument, the posterior mean and the expectations of \(z\log z\) and \((1-z)\log(1-z)\) are fixed. The endpoint interpolation residuals bracket the two-point representation and force its support in the endpoint-equality cases. Four-node evaluation is invertible by the affine second derivative after multiplication by \(z(1-z)\) and Rolle's theorem. For interior nodes the \(G\) argument gives midpoint \(j\ge 1/2\) after relabeling to \(p\le 1/2\). At order three the affine weight \(k=z/p^2+(1-z)/(1-p)^2\) has mean in \([j,j+l^2/(3j)]\), strictly between the two reciprocal-weight means. This gives positive endpoint coefficients. The cubic \(z(1-z)R_0''\) must change sign twice from the two vanishing moments and cannot change sign again by its degree and positive endpoint values. Thus \(R_0\) is strictly positive off the two nodes. This suffices for uniqueness modulo splitting identical posteriors. No higher-order claim is needed.

For the optimal two-output representation the centered row probabilities \(d,-e_0\) have moments \(0,de_0,de_0(d-e_0)\), giving the stated cubic. At fixed row probability \(u\) the derivative of its divergence in \(\eta\) is \(y-u\). Its derivative in \(u\) is \(\xi\), yielding \(u_\eta=d/\xi\), and analogously \(v_\eta=e_0/\rho\). The identities \(1/X=y+1/(e^\xi-1)\) and \(1/Z=1-y+1/(e^\rho-1)\) give
\[
 X_\eta/X=-m/2-b(\xi),\quad Z_\eta/Z=-m/2+b(\rho).
\]
Using \(2Y+m^2/2=1/2\) recovers the full \(\mathcal D\), including the cross pairing \(Xb(\xi)+Zb(\rho)\). I also tested it numerically by independently solving both KL equations at \(\eta\pm10^{-36}\) in 140-digit decimal precision. All eleven cases, from \((.01,.003)\) through \((30,.001)\), had absolute error below \(6\cdot10^{-57}\). The larger step \(10^{-22}\) had truncation error \(1.46\cdot10^{-29}\) at \((25,12)\). These checks are diagnostic only.

The logarithmic secant substitution gives \(\eta=\log[(1-e^{-z})/(1-e^{-r})]+a(r)-a(z)\). From \(1-u=e^{-z}(1-e^{-r})/(1-e^{-r-z})\) one checks \(ua(z)+(1-u)(a(r)-z)=a(r+z)\). The expressions for \(X,Z\) follow by taking differences of the two likelihood ratios within each row. For \(r\ge z>0\),
\[
 C_z\ge zT(z)/(r+z)-T(r+z)>0.
\]
The Jacobian for \(\eta\) then has the asserted negative sign by strict superadditivity of \(1/T\). On the diagonal, with \(t=w/2\), \(C=t\tanh t-\log\cosh t\) increases strictly. At fixed \(C\) and \(r\to\infty\), \(g(z)\to e^C-1\), so the lower endpoint in \(y\) is attained as a limit. No second component of a level can occur, since for each \(r\) there is at most one \(z\) and all \(r\) from the diagonal onward admit one.

## Sign regions and computation

* Near zero use \(3(\sinh s-s)\le s(\cosh s-1)\) and \(2(1-s^2/12)(\cosh s-1)\le s^2\), both coefficientwise. For the latter the coefficients after subtracting \(s^2\) vanish at degrees two and four and are negative thereafter. The lower bound for \(G'\) is \(e^{-1/48}/(4\sinh(1/4))>.96\). Thus \(.48/\sinh(1/4)\le V\le2e^{1/48}\). In the sum formula, the subtracted term is bounded by \(1.01^3w/192\), using \(h\le 1/4\). The strict estimate for \(\mathcal D/(wh)\) remains strictly negative at \(h=0\) by continuity.
* For \(r>z\ge9\), \(-a'(s)=e^{-s}(s-1+e^{-s})/(1-e^{-s})^2>e^{-s}\). Rewrite \(X-Z\) as
\[
 f[(1+e^{-r})(e^{a(z)}-e^{a(r)})-e^{a(r)}(e^{-z}-e^{-r})].
\]
  Its positivity follows by the logarithmic comparison in the proof. Dropping the last, nonpositive term yields the desired upper bound with coefficient \(2.01\cdot1.002(1+1/8000)1.001<2.1\). Integrating \(b'\) gives the coefficient \(.98\cdot.997/1.001>.97\). Negative contributions cost at most \((2.1+.52\cdot4.1)/2<2.2\). At the corner \(w=9\) take \(z=9\) and \(r\downarrow9\). The separate tail \(r\ge14,\ 0\le z\le9\) uses \(\rho\ge13\) and valid independent enclosures.
* The direct calculation uses the correct gradients in \(r,z\). The centered pair calculation uses \((r,z),(\rho,\xi),(X,Z),(b(\rho),b(\xi))\) in that order. With \(\mu=m/h\), expansion gives \(6b_o-U_o-2\mu U_e b_e+6B\mu U_o b_o\). Resetting the global pair variable in the midpoint evaluation does not change the cached derivatives. The derivative tails for the two series are bounded respectively by \(42(5/8)^{20}/22!\) and \(26(1/2)^{12}/26!\), also dominating the value tails. Failed positive denominators require subdivision or failure. The midpoint mean-value test uses both derivatives over the whole rectangle.
* At \(\mathcal D=h\mathcal F=0,\ h>0\), the coordinate determinant is \(-h\). The sign test in the original coordinates is thus \(h^2(\mathcal F_B\mathcal E_w-\mathcal F_w\mathcal E_B)>0\). At \(B=0\) a box containing a possible root must also pass \(\mathcal F_w>0\). The direct boxes start at integer \(r\)-indices 0 through 13 and \(z\)-indices 0 through \(\min(i,8)\). The excluded strips use strict inequalities with upper bounds on \(r-z,r+z\). The centered boxes initially cover \(w\in[.25,9.25]\), \(B\in[0,1/64]\) and only discard \(w_{\min}>9.125\). Both regions, the small and large argument estimates and the infinite strip overlap on boundaries. No boundary omission found.

| Region | Log rows | Direct sign | Midpoint sign | Determinant |
|---|---:|---:|---:|---:|
| Infinite | 1 | 94 | 0 | 0 |
| Diagonal | 36 | 20 | 65,885 | 22 |
| Separated | 14 | 61 | 21,394 | 3,960 |

The determinant gives strictly upward crossings along increasing \(r\) since \(\mathcal E_z>0\). Two such crossings without another kind of zero are impossible. The tail sign excludes the endpoint. At the transition it is essential to hold \(C\) fixed. Numerically \(\mathcal F_B|_w\approx-.004339\), while \(\widehat F_B|_C\approx.031169\) and \(\widehat F_C|_B\approx.718749\). The proof uses the correct derivative. The limiting coefficients for \(1/2-y_C\) and for the value gain are
\[
 \frac{T(w_*)}2\sqrt{\widehat F_C/\widehat F_B}\approx.38932134,\qquad
 \frac{\tanh^2(w_*/2)T(w_*)\widehat F_C^2}{2\widehat F_B}\approx1.10655517.
\]
These approximations are diagnostics. Strict positivity of the coefficients follows from the certificate.

## Additional analytic proof of the unique diagonal zero

This argument decouples the existence and uniqueness of the transition candidate from the interval certificate. The latter is still used for the off-diagonal determinant and the critical fixed-capacity derivative.

Write \(t=w/2,\ S=\sinh t,\ U=\cosh t,\ x=S/U\). Along fixed \(w\) the derivatives at \(h=0\) satisfy \(C_h=0,\ \eta_h=-2T(w),\ m_h=T(w)\). At that point \(X=Z=2x\), hence \((X-Z)_h/2=4xb(w)T(w)\). Also \((\rho-\xi)_h/2=1+2a'(w)=1/x-2T(w)\). Substituting gives
\[
 \mathcal F(w,0)=6b'(w)(1/x-2T(w))-8xb(w)T(w)
 =\frac{R(t)}{2t^2 S^4 U},
\quad
 R(t)=3U(S^2-t^2)(SU-t)-4t^2 S^2(tU-S).
\]
Expanding yields
\[
\begin{aligned}
16R={}&3\sinh(5t)-3\sinh(3t)-6S-12t\cosh(3t)+12tU\\
 &+4t^2\sinh(3t)-60t^2S+64t^3U-16t^3\cosh(3t).
\end{aligned}
\]
The odd factorial coefficients \(A_n=n![t^n]16R\) vanish at \(n=1,3,5\), with \(A_7=-53760,\ A_9=-129024,\ A_{11}=42949632\). They are positive for all odd \(n\ge11\). Indeed
\[
3\cdot 5^n>3^{n-3}(81+108n+16n(n-1)(n-2))
\]
holds at eleven and persists since the right side grows by a factor at most \(3(n+1)/(n-2)\le4\) per step. The remaining terms \(4n(n-1)3^{n-2}-6+12n-60n(n-1)+64n(n-1)(n-2)\) are positive in sum. Consequently \(16R/t^9\) increases with strictly positive derivative from \(-\infty\) to \(+\infty\), giving one simple zero with positive derivative. Rational exponential bounds below recover both published brackets directly from this formula and the diagonal capacity.

## Additional zero-capacity expansion

The box proof includes \(z=0\) in its direct test. There \(\mathcal E=1,\ \mathcal E_r=0\) and \(\mathcal E_z=1/(e\,g(r))-T(r)>0\) from \(g(r)/r<1/e\) and \(T(r)<1/r\). The determinant forces \(\mathcal D_r>0\) at each such zero. The analytic tail estimates cover the rest of that edge. Thus the bracket checked by cubic.cpp lines 152–155 singles out a unique simple root \(5.2911495662<r_0<5.2911495663\). The implicit function theorem applied to \((\mathcal E,\mathcal D)=(e^C,0)\) gives an analytic continuation \(r(C),z(C)\) through zero. Since \(z'(0)>0\), it coincides for small positive \(C\) with the unique asymmetric optimizer.

At fixed \(r\) near \(r_0\) put \(H=\exp(1-a(r)),\ L=He^{-r}\). As \(y\to0\), \(u/y\to H,\ v/y\to L\). Both ratios are analytic in \(y\) by the coordinate formulas since \(y_z>0\) at zero. Their quotient is fixed. Now
\[
 D(yt\Vert y)=y(t\log t-t+1)+y^2(t-1)^2/2+O(y^3),
 \qquad H\log H-L\log L=H-L .
\]
Equating the row divergences shows \(u/y=H(1+\kappa y+O(y^2))\) and \(v/y=L(1+\kappa y+O(y^2))\), where \(\kappa=-(H+L-2)/2\). Set
\[
\begin{aligned}
 c&=1-Ha(r), &d_2&=((H-1)^2-(H+L-2)H\log H)/2,\\
 A&=(H-1)(1-L), &W&=1+H+L,\\
 N_2&=A(3+\kappa(H+L))+\kappa(H+L-2HL)W .
\end{aligned}
\]
Substitution yields \(C=cy+d_2 y^2+O(y^3)\) and \(J=1+AWy+N_2y^2+O(y^3)\). Thus \(K=AW/c\) is the linear coefficient and \(\Gamma=(Kd_2-N_2)/c^2\) is the quadratic loss. For each fixed nearby \(r\) these channels are feasible for all sufficiently small \(C>0\) because \(c>0\). Comparing with the optimizer as \(C\downarrow0\) proves \(K(r_0)\ge K(r)\), so \(K'(r_0)=0\). Replacing \(r_0\) by \(r(C)=r_0+O(C)\) therefore preserves the first two coefficients. The result is
\[
 \max M_3=1+K(r_0)C-\Gamma(r_0)C^2+O(C^3),\quad
 6.39884796<K(r_0)<6.39884797,\quad
 3.37562853<\Gamma(r_0)<3.37562854.
\]
The limiting input weight on the first row is \((1-L)/(H-L)\approx.37471579\). This derivation uses the cubic certificate and two-node reduction alone.

## Reproduce the independent checks

From the uniform-cubic directory, the first block checks the constants, coefficient signs, critical brackets, log totals and expansion bounds using rational arithmetic. The second block is the independent derivative diagnostic. The full certificate can be rerun separately with `sh replay.sh`.

~~~sh
python3 -B - <<'PY'
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from itertools import product

def check(p, message):
    if not p:
        raise ArithmeticError(message)
    print("PASS", message)

# Rational exp bounds for 0 <= t <= 9.
def exp_bounds(t):
    assert 0 <= t <= 9
    s=u=Q(1)
    for k in range(1,51):
        u=u*t/k
        s+=u
    return s,s+u*t/51/(1-t/52)

def hyp(t):
    l,r=exp_bounds(t)
    return (l-1/l)/2,(r-1/r)/2,(l+1/l)/2,(r+1/r)/2

L,H,D,U=hyp(Q(1,2))
l,h,c,d=hyp(Q(1,4))
v=exp_bounds(Q(1,48))[1]
check(2*(U-1)<Q(7,24) and 4*h*v*Q('.96')<1 and
      Q('.48')>Q('1.88')*h and 2*v<Q('2.05') and
      hyp(Q(1,8))[3]<Q('1.01'),"small arguments")
a=Q('1.01')**3
check(2*Q('1.88')*(Q(1,4)-a/6)>Q('.28') and
      2*Q('2.05')*a/4<Q('1.1') and
      2*Q('1.88')*(Q(1,2)-a/192)>Q('1.8') and
      (3+Q('1.1')/16)/18-Q('.14')-Q('.96')*Q('1.8')*Q('.06')<0,
      "small derivative sign")
u=Q(1,8000)
check(exp_bounds(9)[0]>8000 and 1/(1-u)**2<Q('1.001') and
      Q('1.01')/(2*(1-(1+9*Q('1.001'))*u))<Q('.52') and
      2/(1-u*u)<Q('2.01') and exp_bounds(9*Q('1.001')*u)[1]<Q('1.002') and
      Q('2.01')*Q('1.002')*(1+u)*Q('1.001')<Q('2.1') and
      2*Q('2.01')*Q('1.002')<Q('4.1'),"large arguments")
check(1-2*Q('1.001')*9*u>Q('.997') and 1+Q('1.001')*u<Q('1.001') and
      81*u/(1-u)**2<Q('.02') and Q('.98')*Q('.997')/Q('1.001')>Q('.97') and
      (Q('2.1')+Q('.52')*Q('4.1'))/2<Q('2.2') and
      900*u<Q('.12') and Q('2.91')>Q('2.2')*Q('.12'),"large derivative sign")
check(42*Q(5,8)**20/factorial(22)<Q(1,2**62) and
      26*Q(1,2)**12/factorial(26)<Q(1,2**76),"series tails")

def coeff(n):
    p=n*(n-1)
    return (3*5**n-3*3**n-6-12*n*3**(n-1)+12*n+4*p*3**(n-2)-
            60*p+64*p*(n-2)-16*p*(n-2)*3**(n-3))

check([coeff(i) for i in [3,5,7,9,11]]==[0,0,-53760,-129024,42949632] and
      3*5**11>3**8*(81+108*11+16*11*10*9),"diagonal sign coefficients")
for w,b,sign in [('3.02592741925','.50577015394',-1),
                 ('3.02592741927','.50577015396',1)]:
    t=Q(w)/2
    l,h,c,d=hyp(t)
    assert l>t and c*l>t and t*c>h
    lo=3*c*(l*l-t*t)*(l*c-t)-4*t*t*h*h*(t*d-l)
    hi=3*d*(h*h-t*t)*(h*d-t)-4*t*t*l*l*(t*c-h)
    if sign<0:
        u=(Q(t*l/d)*10**30).__floor__()/Q(10**30)-Q(b)
        check(hi<0 and exp_bounds(u)[0]>d,"lower w and capacity")
    else:
        u=(Q(t*h/c)*10**30).__ceil__()/Q(10**30)-Q(b)
        check(lo>0 and exp_bounds(u)[1]<c,"upper w and capacity")

for key,total in [('diagonal',[36,20,65885,22]),
                  ('separated',[14,61,21394,3960]),
                  ('infinite',[1,94,0,0])]:
    lines=[x.split() for x in Path("mpfr.log").read_text().splitlines()
           if x.startswith('PASS '+key)]
    check([len(lines)]+[sum(int(s[i]) for s in lines) for i in (-5,-3,-1)]==total,
          key+" counts")

# Independent enclosure of the cubic slope and second coefficient at zero.
class I:
    def __init__(self,l,h=None):
        self.b=(Q(l),Q(l if h is None else h))
        assert self.b[0]<=self.b[1]
    def __neg__(self):
        a,b=self.b
        return I(-b,-a)
    def __add__(self,y):
        a,b=self.b
        c,d=iv(y).b
        return I(a+c,b+d)
    __radd__=__add__
    def __sub__(self,y):
        return self+(-iv(y))
    def __rsub__(self,y):
        return iv(y)+(-self)
    def __mul__(self,y):
        v=[u*w for u,w in product(self.b,iv(y).b)]
        return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,y):
        a,b=iv(y).b
        assert a>0
        return self*I(1/b,1/a)
    def inside(self,l,h):
        return Q(l)<self.b[0]<=self.b[1]<Q(h)

def iv(y):return y if isinstance(y,I) else I(y)
def ex(y):
    a,b=iv(y).b
    u,v=exp_bounds(a)[0],exp_bounds(b)[1]
    grid=10**36
    return I((u*grid).__floor__()/Q(grid),(v*grid).__ceil__()/Q(grid))

r=I('5.2911495662','5.2911495663')
er=ex(r)
a=r/(er-1)
H=ex(1-a)
B=H/er
k=-(H+B-2)/2
A=(H-1)*(1-B)
W=1+H+B
c=1-H*a
d=((H-1)*(H-1)-(H+B-2)*H*(1-a))/2
q=A*(3+k*(H+B))+k*(H+B-2*H*B)*W
K=A*W/c
loss=(K*d-q)/(c*c)
check(K.inside('6.39884796','6.39884797') and
      loss.inside('3.37562853','3.37562854'),"zero-capacity coefficients")
PY
~~~

~~~sh
python3 -B - <<'PY'
from decimal import Decimal as D,getcontext
getcontext().prec=140
def a(s):return s/(s.exp()-1)
def b(s):return D('.5')+1/(s.exp()-1)-1/s
def g(s):return (1-(-s).exp())*(-a(s)).exp()
def logit(y):return (y/(1-y)).ln()
def kl(t,y):return t*(t/y).ln()+(1-t)*((1-t)/(1-y)).ln()
def check(r,z):
    r,z=D(r),D(z)
    u=(1-(-z).exp())/(1-(-r-z).exp())
    v=u*(-r).exp()
    y=g(z)/(g(r)+g(z))
    p=(y-v)/(u-v)
    C=((g(r)+g(z))/g(r+z)).ln()
    assert max(abs(kl(t,y)-C) for t in (u,v))<D('1e-85')
    e=logit(y)
    def score(step):
        y1=1/(1+(-e-step).exp())
        def solve(t):
            for _ in range(6):
                t-=(kl(t,y1)-C)/(logit(t)-logit(y1))
            return t
        r1,r2=solve(u),solve(v)
        p1=(y1-r2)/(r1-r2)
        def row(t):return t**3/y1**2+(1-t)**3/(1-y1)**2
        return p1*row(r1)+(1-p1)*row(r2)
    s=D('1e-36')
    num=(score(s)-score(-s))/(2*s)
    m=1-2*y
    f=(g(r)+g(z))/(1-(-r-z).exp())
    X=f*(a(z).exp()-(a(r)-z).exp())
    Z=f*(a(r).exp()-(a(z)-r).exp())
    A=b(r+a(r)-a(z))
    B=b(z+a(z)-a(r))
    den=(3+m*(X-Z))*(A-B)-(X-Z)/2-m*(X*B+Z*A)
    exact=(u-y)*(y-v)/(y*(1-y))*den
    print(r,z,format(abs(exact-num),'.2e'))
    assert abs(exact-num)<D('1e-38')
for t in [('.01','.003'),('.25','.125'),('.7','.5'),('1','.99'),
          ('3.1','3'),('3.025928','3.025926'),('5.2911','.1'),
          ('9.05','9'),('14','2'),('25','12'),('30','.001')]:
    check(*t)
PY
~~~
