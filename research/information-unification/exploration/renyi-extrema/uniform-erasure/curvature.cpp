// Hessian determinant for the binary symmetric upper bound, C++17 and MPFR.
// Every interval arithmetic operation is rounded outward by MPFR.
#include <mpfr.h>
#include <algorithm>
#include <limits>
#include <cmath>
#include <cstdio>
#include <stdexcept>
using namespace std;

void check(bool b){ if(!b) throw runtime_error("failed certificate"); }
static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53,
              "IEEE 754 binary64 required for interval endpoints");
struct I {
    double l,h;
    I(double a):l(a),h(a){check(isfinite(a));}
    I(double a,double b):l(a),h(b){check(isfinite(a)&&isfinite(b)&&a<=b);}
};
struct Ops{
    mpfr_t a,b,z;
    Ops(){mpfr_inits2(75,a,b,z,(mpfr_ptr)0);}
    ~Ops(){mpfr_clears(a,b,z,(mpfr_ptr)0);}
    template<auto op> double calc(double x,double y,mpfr_rnd_t d){
        check(mpfr_set_d(a,x,MPFR_RNDN)==0 && mpfr_set_d(b,y,MPFR_RNDN)==0);
        op(z,a,b,d);return mpfr_get_d(z,d);
    }
    double logarithm(double x,mpfr_rnd_t d){
        check(x>0 && mpfr_set_d(a,x,MPFR_RNDN)==0);mpfr_log(z,a,d);return mpfr_get_d(z,d);
    }
} R;
constexpr auto down=MPFR_RNDD, up=MPFR_RNDU;
I operator+(I x,I y){return {R.calc<mpfr_add>(x.l,y.l,down),R.calc<mpfr_add>(x.h,y.h,up)};}
I operator-(I x,I y){return {R.calc<mpfr_sub>(x.l,y.h,down),R.calc<mpfr_sub>(x.h,y.l,up)};}
I operator*(I x,I y){
    auto d=[](double a,double b){return R.calc<mpfr_mul>(a,b,down);};
    auto u=[](double a,double b){return R.calc<mpfr_mul>(a,b,up);};
    if(x.l>=0 && y.l>=0) return {d(x.l,y.l),u(x.h,y.h)};
    return {min({d(x.l,y.l),d(x.l,y.h),d(x.h,y.l),d(x.h,y.h)}),
            max({u(x.l,y.l),u(x.l,y.h),u(x.h,y.l),u(x.h,y.h)})};
}
I operator/(I x,I y){
    check(y.l>0);
    return x*I(R.calc<mpfr_div>(1,y.h,down),R.calc<mpfr_div>(1,y.l,up));
}
I power(I x,I t){
    check(x.l>=0 && t.l>=0); // 0^0 = 1 for the constant zeroth power
    return {R.calc<mpfr_pow>(x.l,x.l<1?t.h:t.l,down),
            R.calc<mpfr_pow>(x.h,x.h<1?t.l:t.h,up)};
}

I ln(I a){return {R.logarithm(a.l,down),R.logarithm(a.h,up)};}
const I t=I(5)/3;
int done=0,steps=0,maxd=0;
I at(I v){return ln((1+v)/(1-v))/2;}
// Verify the positive determinant after division by 1+atanh(v).
void solve(I m,I v,int d){
    check(++steps<200000 && d<70);
    I a=1-m,b=1+m,U=1-m*v,w=a*b,h=m+(1-2*m*m)*v;
    I x=(1+v)/U, y=(1-v)/U;
    I l=ln(x),f=power(x,t),g=power(y,t);
    I Z=at(v.l); if(v.h<1) Z.h=at(v.h).h;
    I o=1/(1+Z);if(v.h==1)o.l=0;
    I p=1-o;
    I E=(1-v)*(1+Z),E3(0);
    if(v.h==1){
        check(v.l>=.9375);
        I L=1+at(v.l);
        E=I(0,((I(1)-v.l)*L).h);E3=I(0,((1-I(v.l)*v.l)*L*L*L).h);
    }else{
        check(v.h<1);
        E3=E*(1+v)*(1+Z)*(1+Z);
    }
    // A, B, L, S0, T0 store log-free-in-z parts. K is already normalized.
    I A=w*(f-g)/(2*t)-2*t*m*l,Az=2*t*m*a;
    I B=w*((1+v)*f-(1-v)*g)/(2*(t+1))-2*t*((m+v)*l-v*w);
    I L=h*A-m*B,Lz=2*t*m*a*(h+1-v);
    I K=-1*v*A*o+(B-v*Az)*p-2*t*a*E*p*p;
    I R0=w*(b*(1-v)*f+a*(1+v)*g)/2-t*m*(b*b*(1-v)-a*a*(1+v));
    I S0=w*(b*f+a*g)/2-t*((b*b+a*a)*l+m*(b*b-a*a));
    I T0=w*(b*(1+v)*f+a*(1-v)*g)/2-t*(b*b*(1+v)*(2*l+m)+a*a*(1-v)*(2*l-m));
    I Rz=2*t*m*a*(m*h+U)-h*(w*(b*f+a*(1+v)*power(y,t-1)/U)/2-2*t*m*(1+m*m));
    I R=U*L+m*v*R0+E*p*Rz, Dt=h*p-m*v*o;
    I S=(L*o+Lz*p+w*K)*o-Dt*(o*S0+2*t*a*a*p);
    I T=(1+m*v)*(L*o+Lz*p)+2*U*w*K-Dt*(T0+4*t*a*a*E*p);
    if((R*T-E3*S*S).l>0){++done;maxd=max(maxd,d);return;}
    if(m.h-m.l>(v.h-v.l)*2){
      double q=(m.h+m.l)/2;solve({m.l,q},v,d+1);solve({q,m.h},v,d+1);
    }else{
      double q=(v.h+v.l)/2;solve(m,{v.l,q},d+1);solve(m,{q,v.h},d+1);
    }
}
int main(){
   I m(-.265625,.265625);
   solve(m,I(.9375,1),0);
   printf("tail %d boxes depth %d\n",done,maxd);fflush(stdout);
   solve(m,I(.75,.9375),0);
   printf("PASS %d boxes depth %d\n",done,maxd);
}
