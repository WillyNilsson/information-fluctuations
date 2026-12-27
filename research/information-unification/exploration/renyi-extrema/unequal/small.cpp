// Lower bounds for every high row of a slack optimizer of R(423).
// The interval primitives and low-root verification are adapted from
// ../cutoff-roots/roots.cpp. See small.md for the analytic reductions.
#include <mpfr.h>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <stdexcept>
#include <limits>
using namespace std;

static_assert(numeric_limits<double>::radix==2 && numeric_limits<double>::digits==53,
              "binary64 endpoints required");
void require(bool ok,const char* why){if(!ok) throw runtime_error(why);}

// Every interval endpoint is a finite dyadic. Conversion into MPFR is
// exact. Both the operation and export use the same directed rounding.
// Native elementary functions appear only in proposals checked below.
struct Directed {
    mpfr_t a,b,v;
    Directed(){mpfr_inits2(53,a,b,v,(mpfr_ptr)0);}
    ~Directed(){mpfr_clears(a,b,v,(mpfr_ptr)0);}
    template<auto op> double calc(double x,double y,mpfr_rnd_t d){
        require(mpfr_set_d(a,x,MPFR_RNDN)==0 && mpfr_set_d(b,y,MPFR_RNDN)==0,"import");
        op(v,a,b,d);
        double z=mpfr_get_d(v,d);
        require(isfinite(z),"non-finite interval arithmetic");
        return z;
    }
    double logarithm(double x,mpfr_rnd_t d){
        require(x>0 && mpfr_set_d(a,x,MPFR_RNDN)==0,"log domain");
        mpfr_log(v,a,d);
        double z=mpfr_get_d(v,d);
        require(isfinite(z),"non-finite log");
        return z;
    }
} R;
constexpr auto down=MPFR_RNDD, up=MPFR_RNDU;
struct I {
    double l,r;
    I(double a=0):l(a),r(a){require(isfinite(a),"point");}
    I(double a,double b):l(a),r(b){require(isfinite(a)&&isfinite(b)&&a<=b,"invalid interval");}
    double mid()const{return (l+r)/2;}
    bool away()const{return l>0||r<0;}
};
I operator+(I x,I y){return {R.calc<mpfr_add>(x.l,y.l,down),R.calc<mpfr_add>(x.r,y.r,up)};}
I operator-(I x,I y){return {R.calc<mpfr_sub>(x.l,y.r,down),R.calc<mpfr_sub>(x.r,y.l,up)};}
I operator-(I x){return {-x.r,-x.l};}
I operator*(I x,I y){
    auto d=[](double a,double b){return R.calc<mpfr_mul>(a,b,down);};
    auto u=[](double a,double b){return R.calc<mpfr_mul>(a,b,up);};
    if(x.l>=0){
        if(y.l>=0)return {d(x.l,y.l),u(x.r,y.r)};
        if(y.r<=0)return {d(x.r,y.l),u(x.l,y.r)};
        return {d(x.r,y.l),u(x.r,y.r)};
    }
    if(x.r<=0)return -((-x)*y);
    if(y.l>=0)return {d(x.l,y.r),u(x.r,y.r)};
    if(y.r<=0)return {d(x.r,y.l),u(x.l,y.l)};
    return {min(d(x.l,y.r),d(x.r,y.l)),max(u(x.l,y.l),u(x.r,y.r))};
}
I operator/(I x,I y){
    require(y.away(),"division by interval containing zero");
    return x*I(R.calc<mpfr_div>(1,y.r,down),R.calc<mpfr_div>(1,y.l,up));
}
I ln(I a){return {R.logarithm(a.l,down),R.logarithm(a.r,up)};}
I ph(I x){return x*ln(x)-x+1;}
I h(I x){return (x-1)*(x-1)-2*ph(x);}

// Enclose the root in (0,1) of 2(u-1)-s log u = lambda.
// Native computations propose endpoints. Each residual sign is verified.
I low(double lambda,double s){
    require(lambda>0&&s>=2,"low parameters");
    double z=-(lambda+2)/s;
    for(int n=0;n<18;n++){
        double e=exp(z);
        z-=(2*(e-1)-s*z-lambda)/(2*e-s);
    }
    double v=exp(z);
    for(double d=0x1p-44;d<.5;d*=8){
        double l=v*(1-d),r=v*(1+d);
        if(!(l>0&&l<r&&r<1))continue;
        auto residual=[&](I x){return 2*(x-1)-s*ln(x)-lambda;};
        if(residual(l).l>0&&residual(r).r<0)return {l,r};
    }
    throw runtime_error("unverified low root");
}
I price(I H,bool upper){return upper?H-2*ln(H):h(H)/(H-1);}
I multiplier(I H,I lambda){return (2*(H-1)-lambda)/ln(H);}
int leaves;
double margin=1;
void prove(I H,bool upper,int depth=0){
    // Both chosen prices increase on the interval used for that price.
    I lam(price(H.l,upper).l,price(H.r,upper).r);
    // The high multiplier increases in H and decreases in lambda.
    double smin=max(2.,multiplier(H.l,lam.r).l);
    double smax=multiplier(H.r,lam.l).r;
    require(lam.l>0&&smin<=smax,"box");
    I u=low(lam.r,smin),L=low(lam.r,2);
    I lower=I(H.l)+u-smax;
    I higher=lam.r/(1-L)-(1-L);
    I gap=lower-higher;
    if(gap.l>0){
        margin=min(margin,gap.l);
        ++leaves;
        return;
    }
    double c=H.mid();
    require(depth<30&&H.l<c&&c<H.r,"subdivision limit");
    prove({H.l,c},upper,depth+1);
    prove({c,H.r},upper,depth+1);
}
int main(){
    I k=423,T=k*ln(k),a=1/ph(T);
    I previous=(k-1)*(k-1)/ph(k)-2;
    require(T.l>1&&a.l>0&&a.r<1&&previous.l>0,"append parameters");
    I increment=a*(T-1-2*ln(T))-(1/T+a)*previous;
    require(increment.l>(I(10863)/100000).r,"deletion bound");
    require(ln(8).l>1&&ln(6).l>1.5,"ray cutoffs");
    I z=ln(12);
    require(z.l>2&&(10/z).l>4&&(12*(1-1/(z-1))).l>3,"large highs");
    prove({(I(11)/10).l,8},false);
    prove({8,12},true);
    require(margin>(I(2)/1000000).r,"margin");
    printf("PASS R(423) with slack, deletion > .10863, H > 12, s > 6, lambda > 3.\n");
    printf("%d closed intervals, minimum directed gap %a\n",leaves,margin);
}
