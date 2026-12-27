#include <mpfr.h>
#include <algorithm>
#include <vector>
#include <cmath>
#include <cstdio>
#include <stdexcept>
#include <limits>
using namespace std;

static_assert(numeric_limits<double>::radix==2 && numeric_limits<double>::digits==53,
              "binary64 endpoints required");
void require(bool ok,const char* why){if(!ok) throw runtime_error(why);}
struct Empty {};

// Directed enclosures of basic operations by adjoining the previous
// and next representable binary64 numbers. MPFR handles log and exp.
#include <cstdint>
#include <cstring>
#include <cfenv>
static_assert(numeric_limits<double>::is_iec559, "IEC 60559 arithmetic required");
inline double nearby(double x,bool above) {
    if(x==0)return above?numeric_limits<double>::denorm_min():-numeric_limits<double>::denorm_min();
    uint64_t bits;
    memcpy(&bits,&x,sizeof(x));
    if((x>0)==above)++bits;else --bits;
    memcpy(&x,&bits,sizeof(x));return x;
}
struct Directed {
    mpfr_t a,b,v;
    Directed(){mpfr_inits2(53,a,b,v,(mpfr_ptr)0);}
    ~Directed(){mpfr_clears(a,b,v,(mpfr_ptr)0);}
    template<auto op> double calc(double x,double y,mpfr_rnd_t d){
#ifdef FULL_MPFR
        require(mpfr_set_d(a,x,MPFR_RNDN)==0 && mpfr_set_d(b,y,MPFR_RNDN)==0,"import");
        op(v,a,b,d);
        return mpfr_get_d(v,d);
#else
        double z;
        if constexpr(op==mpfr_add)z=x+y;
        else if constexpr(op==mpfr_sub)z=x-y;
        else if constexpr(op==mpfr_mul)z=x*y;
        else if constexpr(op==mpfr_div)z=x/y;
        else static_assert(op==mpfr_div,"arithmetic");
        require(isfinite(z),"non-finite interval arithmetic");
        return nearby(z,d==MPFR_RNDU);
#endif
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
    double width()const{return r-l;} // for branch scheduling only
    double mid()const{return (l+r)/2;}
    void meet(I x){l=max(l,x.l);r=min(r,x.r);if(l>r)throw Empty{};}
    void hull(I x){l=min(l,x.l);r=max(r,x.r);}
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
#include <map>
#include <tuple>
// Interval primitives above adapted from cutoff-roots/roots.cpp.
I sq(I x){return x*x;}
I exneg(I v) {
    auto endpoint=[](double z,mpfr_rnd_t d){
        require(mpfr_set_d(R.a,-z,MPFR_RNDN)==0,"import");
        mpfr_exp(R.v,R.a,d);
        return mpfr_get_d(R.v,d);
    };
    return {endpoint(v.r,down),endpoint(v.l,up)};
}
double un(double l,double s){
    double p=exp(-(l+2)/s);
    for(int i=0;i<6;i++) {
        double g=exp(-(l+2-2*p)/s);
        p+=(g-p)/(1-2*g/s);
    }
    return p;
}
void arithmetic_check(){
    require(fegetround()==FE_TONEAREST,"binary64 rounding mode");
    require(nearby(1.,true)==nextafter(1.,2.)&&nearby(-1.,false)==nextafter(-1.,-2.),"binary64 layout");
    volatile double sub=numeric_limits<double>::denorm_min();
    require(sub>0 && sub+sub>sub,"gradual underflow");
}
// At lambda>=.69 and s>=2 the low fixed-point map has Lipschitz
// constant < .75. For lambda>=3 use residual times 3/2.
I low(I l,I s){
    require(l.l>=.69&&s.l>=2,"bad parameters");
    double y=un(l.mid(),s.mid());
    require(y>=0&&y<=1,"bad proposal");
    I res=exneg((l+2-2*y)/s)-y;
    double e=((l.l>=3?I(3)/2:I(4))*max(abs(res.l),abs(res.r))).r;
    I z=I(y)+I(-e,e); z.meet({0,1});
    return z;
}
