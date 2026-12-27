# Independent code review of the finite continuum charts

27 December 2026. **No unsound acceptance path found.** The weighted Taylor remainder, both orientation tests, domain cover and recorded full-mode log agree. I reviewed taylor.hpp and interior.cpp against small-formula.md, checked replay.sh, and traced the shared primitives in ../uniform-binary/directed.hpp. I independently recompiled and reran three selected FULL_MPFR tiles and checked 350 coefficient enclosures and ten omitted-tail lower tests against exact rational calculations. I did not repeat the entire default verification or audit the other charts here.

## Scope of the guarantee

The determinant check proves strict orientation at possible zeros throughout the two finite charts. It does not assert a global sign of the determinant away from the zero set. The pivot option makes that distinction consequential. No positivity test for the separate diagonal derivative or the entire \(t=5/3\) face appears in these files. If these facts are used, they need their own arguments.

Two implementation details should remain explicit in any exposition.

* After differentiating a model through degree \(N\), the known gradient coefficients end at \(N-1\). The gradient product does **not** enjoy the original model's coefficient guarantee through degree \(N\). Missing degree-\(N\) terms can arise from one unknown gradient coefficient times the other constant. Lines 198–209 of taylor.hpp correctly treat this product as a polynomial plus a uniform function error instead. The current program thereafter applies only subtraction and an enclosure test to it. Reapplying inv, expT, Grad, or ordinary Taylor multiplication to that result would need a separate proof.
* A raw binary may run only selected tiles via its positional arguments. Invalid filters may run no tiles. The distributed wrapper rejects positional arguments after removing an optional quick flag and runs the binary without filters. Both recorded logs contain all 90 initial tiles exactly once. For future releases preserve the wrapper and require the complete list for a claimed full run.

## Taylor model and remainder proof

For a series \(a\), write \(P_a\) for truncation to total degree \(N\), \(R_a=a-P_a\), \(\|a\|\) for the absolute coefficient sum, and \(\Lambda=\sum x_i\partial_i\) for the Euler operator on the unit cube. The stored scalar \(e_a\) bounds \(\|\Lambda R_a\|\), so \(\|R_a\|\le e_a/(N+1)\). Every individual gradient tail has absolute coefficient sum at most \(e_a\). The shell indexing is bijective. The offset is the number of triples with degree below the current degree, followed by a triangular index in the first two exponents. The addition table is used only when the two degrees sum to at most \(N\).

The coordinates are the machine midpoints plus strictly positive radii times cube variables. The radii are rounded outward from the original intervals. Enlarging the chart this way covers the intended box. Its two derivative scales multiply the desired determinant by the same positive factor in both products. The third, order variable is held fixed in each of the two gradients, while its powers remain in the polynomial.

**Products.** Put \(A_i=\|a_i\|\) and \(B_j=\|b_j\|\) for homogeneous shells. The contribution of \((\Lambda a)b\) above degree \(N\) is at most
\[
 e_a\|b\|+\|\Lambda P_a\|e_b/(N+1)
 +\sum_{i=1}^{N} i A_i\sum_{j=N+1-i}^N B_j.
\]
The three terms respectively cover an omitted differentiated factor, an omitted second factor with the differentiated factor retained, and two retained shells. The increasing suffix in cross includes exactly the inner sum. Adding both orders gives the bound pe by the product rule.

**Inverse.** Write \(u=1/a\), \(P=P_u\) and \(R=1-aP\). The constant gap is a lower bound for \(|a_0|-\|a-a_0\|\). If positive, put \(\beta\) equal to an upper bound on its reciprocal. The absolutely convergent geometric expansion gives \(\|u\|\le\beta\) and \(\|\Lambda u\|\le\beta^2\|\Lambda a\|\). The triangular recurrence computes all coefficients of \(P\) by multiplying each nonconstant accumulated coefficient by \(-1/a_0\), including the final degree separately. Thus \(R\) has no coefficients through degree \(N\), and \(\|\Lambda R\|\le\mathrm{pe}(a,P)\). Since \(u-P=uR\),
\[
 \|\Lambda(u-P)\|\le
 \beta\,\mathrm{pe}(a,P)\left(1+\frac{\beta\|\Lambda a\|}{N+1}\right).
\]
This is the formula in line 136. Cancellation of the exact low coefficients follows from the recurrence, so the use of interval enclosures for those coefficients does not introduce an unaccounted residual.

**Exponential.** For \(u=\exp a\), the recurrence solves \(\Lambda u=(\Lambda a)u\) by dividing degree \(j\) by \(j\), with degree \(N\) handled in a final loop. Terms above \(N\) on the right contribute at most
\[
 \mathrm{cross}(a,P_u)+
 \|\Lambda a\|\,\|\Lambda R_u\|/(N+1).
\]
Moving the second term to the left gives exactly the guarded denominator in expT. Nonpositive gap causes subdivision.

**Special series.** For cosh, sinhc and exprel the denominators are \((2i)!\), \((2i+1)!\) and \((i+1)!\). The Horner factors and the first omitted degrees \(m=24,24,45\) are correct. With \(\|a\|\le6\), the first omitted majorant \(T_m=6^m/d_m\) bounds the tail by \(2T_m\) since all subsequent ratios are below \(1/2\). The Euler derivative tail is bounded by
\[
 \|\Lambda a\|\sum_{i\ge m}i6^{i-1}/d_i
 \le 2m T_m\|\Lambda a\|/6.
\]
The successive ratios including the extra factor \((i+1)/i\) are still below \(1/2\), the largest being at most \((46/45)(6/47)\). The code uses the looser safe bound \(2mT_m\|\Lambda a\|\). It explicitly widens the constant term, each remaining retained coefficient and the omitted-tail error, which is essential when the argument has nonzero constant term.

**Determinant enclosure.** The missing gradient-product contribution is at most \(e_a(\|P_{\partial b}\|+e_b)+e_b\|P_{\partial a}\|\), plus known products above degree \(N\). Encoding this as a function-only error multiplied by \(N+1\) is valid for the subsequent enclosure. A monomial with all three exponents even has range in \([0,1]\), while all others are bounded by \([-1,1]\). For a real zero of \(f\), the expressions \(\det\) and \(\det-k f\) coincide for any chosen finite machine number \(k\). Rounding the pivot choice need not be directed. Applying it as a constant to the enclosed model is directed.

## Matching both charts

The separated chart is precisely the square bracket in small-formula.md. For a small argument, exprel inversion gives \(a(x)=x/(e^x-1)\) and the quotient of exprel at \(-(1+t)x\) and \(-x\) gives \(E_t(x)\), including \(x=0\). The expression \(F_t(x)=tE_t(x)-(1-e^{-tx})/x\) is evaluated only at positive \(\rho,\xi\) in the required separated region. The capacity denominator uses \(g(r+z)\). With the coordinate order \(r,z,t\), the sign tested is \(f_r\mathcal E_z-f_z\mathcal E_r\).

In the centered chart the pair \(a\) evaluates at \(w+h,w-h\), so \(k=-2a_o=\tau/h\), with \(B=h^2\). Hence the pair row has entries \(w\pm(h-\tau)=\rho,\xi\). The pair \(H\) represents \(b(\rho)-1/2,b(\xi)-1/2\), making \(1+2H_e=b(\rho)+b(\xi)\). Set \(u=tk/2\). Then \(c=\cosh(hu)\) and \(s=\sinh(hu)/h\). Direct expansion of the separated expression gives
\[
 D_{\rm sep}=2h e^{-hu}
 [c F_o-s F_e+(1+2H_e)(c G_o+s G_e)] .
\]
Thus the code's centered function is \(W e^{-tw/2}D_{\rm small}\) in the notation of small-formula.md. The factor is strictly positive on \(w\ge1\). The analytic identity extends to \(h=0\). The determinant of \(\partial(w,B)/\partial(r,z)\) is \(-h\), so at a separated zero with \(h>0\) the required determinant is \(2h^2e^{-hu}\) times the centered test \(f_B\mathcal E_w-f_w\mathcal E_B\). The order and signs in sign() are correct.

The state variable \(B\) is set before any pair arithmetic in each centered call. The replay uses one thread. Neither the global pair state nor the directed MPFR scratch space is safe to share across concurrent threads within one process.

## Domain and log coverage

With \(w\ge1\), \(r\le14,\ 0\le z\le9\), split at \(r-z=1\). On the separated side, \(r\in[i,i+1]\) implies \(z\le i\) and \(i\ge1\), so exactly the initial tiles \(1\le i\le13,\ 0\le j<\min(i,9)\) suffice. Both pruning conditions use strict comparisons with outward upper bounds. On the other side \(1\le w\le9.5,\ 0\le B\le1/4\), covered by \(i=1,\ldots,9\) on \(w\in[i,i+1]\). The lower order endpoint is rounded below \(5/3\) and the upper is exactly three. Every subdivision passes the same midpoint to both children. The width heuristics only decide which coordinate to split. Unresolved cells throw an error.

| Chart | Initial tiles | Visited cells | Sign leaves | Determinant leaves | Wide splits | Max depth |
|---|---:|---:|---:|---:|---:|---:|
| Separated | 81 | 4056 | 1018 | 994 | 353 | 13 |
| Centered | 9 | 585 | 158 | 139 | 9 | 15 |

The two archived modes have identical totals. The counts omit pre-pruned exterior nodes. The complete proof across all lengths additionally requires the small chart, the \(r\ge14\) tail, and the large-\(z\) argument. This audit covers the finite charts only.

## Reviewed files

~~~text
6dc213bc6f89c791456d7ac54651d32bf39ef9a4cba5057f1d0d60d2972ec9c4  taylor.hpp
d7fec22b58c53b5739481c8f4ec5a5ece7ea0677be2f5fe73486f5bc51d1941b  interior.cpp
c6c91a45e93ecc455e4f07b95ee0c6a90bd39c4b204b04c982d41043d79a1e7f  small-formula.md
69f75ac98ae5eca4b7fbf16dba0c59cc97956c31181776631d7938427ac2cd5f  ../uniform-binary/directed.hpp
8d30d8822f0f375c0087cbd793a2824d8445db4b3ef272a7b7339d47ce351b72  replay.sh
73e9cda23a9e6f7c20924a562f2da0fc760765fc50c75f24a5d49486bce49a40  complete.log
~~~

## Independent tests

The three selected FULL_MPFR tile runs matched the recorded counts exactly. Run from the review root.

~~~sh
cd uniform-continuum
d=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -pedantic -ffp-contract=off -fno-fast-math -DFULL_MPFR interior.cpp $(pkg-config --cflags --libs mpfr gmp) -o "$d/verify"
"$d/verify" 0 13 8
"$d/verify" 1 4 0
"$d/verify" 0 3 2
~~~

For the coefficient tests below, the affine argument has three nonzero components, so all multi-indices are exercised. The oracle uses exact rational coefficients for ten analytic functions. For the inverse and the squared inverse the omitted weighted masses use the infinite sums. For other cases the comparisons through degree 44 are lower tests only. Their full justification is the algebra above. The harness also checks both orientation signs, a successful pivot where the unmodified determinant changes sign, a product of gradients with a known constant value, and rejection of an inverse through zero. Run this block from the review root.

~~~sh
d=$(mktemp -d "${TMPDIR:-/tmp}/continuum-audit.XXXXXX") || exit 1
echo "$d"
cd uniform-continuum
cat > "$d/coeff.cpp" <<'CPP'
#include "taylor.hpp"
using namespace cube;
static void print_coeff(const char *id,const T& a){
    printf("%s e %.17g\n",id,a.err);
    for(int i=0;i<M;i++){
        auto v=tab.a[i];
        if(idx(v.i,v.j,v.k)!=i || v.n!=v.i+v.j+v.k) throw runtime_error("invalid monomial");
        printf("%s c %d %d %d %.17g %.17g\n",id,v.i,v.j,v.k,a.c[i].l,a.c[i].r);
    }
}
int main(){
    T a=T::var(I(-1,1),0)/16+T::var(I(-1,1),1)/8+T::var(I(-1,1),2)/4;
    T e=expT(a), b=inv(1-a);
    print_coeff("inv",b);
    print_coeff("pow",b*b);
    print_coeff("exp",e);
    print_coeff("exprel",special(a,2));
    print_coeff("cosh",special(a,0));
    print_coeff("sinhc",special(a,1));
    print_coeff("prod",b*e);
    print_coeff("exneg",inv(e));
    print_coeff("excomp",expT(b-1));
    print_coeff("invcomp",inv(b));
    T val=product(Grad(e,0),Grad(inv(e),1));
    auto wide=enclosure(val);
    require(wide.l<=-1./128 && wide.r>=-1./128,"prod grad");
    T ax=T::var(I(-1,1),0),by=T::var(I(-1,1),1);
    require(sign(by,ax,true,0) && !sign(by,ax,true,1),"direct sign");
    require(sign(ax,by,true,1) && !sign(ax,by,true,0),"centered sign");
    // pivot test: f=x. At f=0 det=1, elsewhere det=1+3x crosses zero.
    T H=by*(1+3*ax);
    require(!sign(H,ax,false,0) && sign(H,ax,true,0),"pivot");
    bool thrown=false;
    try{(void)inv(.25+a);}catch(Wide&){thrown=true;}
    require(thrown,"singular inverse");
}
CPP
c++ -std=c++17 -Wall -Wextra -pedantic -O1 -ffp-contract=off -fno-fast-math -DFULL_MPFR -I"$PWD" "$d/coeff.cpp" $(pkg-config --cflags --libs mpfr gmp) -o "$d/coeff" &&
"$d/coeff" > "$d/out" &&
python3 -B - "$d/out" <<'PY'
from fractions import Fraction as Q
from math import factorial as f, comb
import sys
a,b,c=Q(1,16),Q(1,8),Q(1,4)
q=a+b+c
def coeff(k,n):
    if k=='inv':return Q(1)
    if k=='pow':return Q(n+1)
    if k=='exp':return Q(1,f(n))
    if k=='exprel':return Q(1,f(n+1))
    if k=='cosh':return Q(1,f(2*n))
    if k=='sinhc':return Q(1,f(2*n+1))
    if k=='prod':return sum(Q(1,f(i)) for i in range(n+1))
    if k=='exneg':return Q((-1)**n, f(n))
    if k=='excomp':
        return Q(1) if n==0 else sum(Q(comb(n-1,i-1),f(i)) for i in range(1,n+1))
    if k=='invcomp':return Q(1 if n==0 else -1 if n==1 else 0)
    raise RuntimeError(k)
cnt=0
for l in open(sys.argv[1]):
    k,mode,*t=l.split()
    if mode=='e':
        got=Q(float(t[0]))
        need=sum(n*q**n*abs(coeff(k,n)) for n in range(5,45))
        if k=='inv':need=q**5*(5-4*q)/(1-q)**2
        if k=='pow':need=2*q/(1-q)**3-sum(n*(n+1)*q**n for n in range(1,5))
        assert got>=need,(k, float(got),float(need))
    else:
        i,j,h=map(int,t[:3]);n=i+j+h
        z=coeff(k,n)*Q(f(n),f(i)*f(j)*f(h))*a**i*b**j*c**h
        assert Q(float(t[3]))<=z<=Q(float(t[4])),(k,i,j,h,z,t)
        cnt+=1
print('PASS',cnt,'coefficient enclosures and 10 tail tests')
PY
~~~

The archived tile list and counts can be checked as follows from the uniform-continuum directory.

~~~sh
python3 -B - <<'PY'
from pathlib import Path
for name in ('complete.log','screen.log'):
    a=Path(name).read_text().splitlines()
    print(name, a[:2])
    if name=='complete.log': assert a[0]=='Arithmetic FULL_MPFR'
    assert a[1]=='degree 4 lower w 1'
    seen=[]
    b=[]
    for l in a[2:]:
        tok=l.split()
        assert tok[0]=='PASS' and tok[4::2]==['cells','sign','det','splitWide','depth']
        k,i,j=tok[1:4]
        seen.append((k,int(i),int(j)))
        x=list(map(int,tok[5::2]))
        b.append(x)
        assert x[0]>=x[1]+x[2]>0 and x[3]+x[1]+x[2]<=x[0] and x[4]<=60
        # The number of discarded nodes implied by full binary recursion.
        off=x[0]+1-2*(x[1]+x[2])
        assert off>=0 and (off==0 or k=='direct')
    assert seen==[('direct',i,j)for i in range(1,14) for j in range(min(i,9))]+[('central',i,0)for i in range(1,10)]
    for k in ('direct','central'):
        g=[x for x,y in zip(b,seen) if y[0]==k]
        print(k, len(g),[sum(s) for s in zip(*g)][:4], 'depth',max(s[4] for s in g))
PY
~~~
