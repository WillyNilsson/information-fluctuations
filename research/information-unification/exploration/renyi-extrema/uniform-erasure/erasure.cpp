// Directed proof for the binary erasure lower bound, C++17 and MPFR.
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
    double log2val(mpfr_rnd_t d){
        mpfr_const_log2(z,d);return mpfr_get_d(z,d);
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
const I L(R.log2val(down),R.log2val(up));
I beta(I t){return (power(2,t)-1)/(t*(t+1)*L);}
I B(I t){return (1+(L*t-1)*power(2,t))/(L*(1-L)*t*(t+1));}
constexpr double T=3.71875; // 119/32
void center(){
    check(beta(1).h<(I(73)/100).l && beta(2).h<(I(73)/100).l);
    check(B(2).h<2);
    check(beta(I(37178951629630LL)/10000000000000LL).h<1);
    check(beta(I(37178951629631LL)/10000000000000LL).l>1);
    const double knot[]={2,2.875,3.25,3.5,T};
    for(int j=0;j<4;j++){
        I a=knot[j],d=knot[j+1];
        I M=I(84)/100*a*(a+1)/2+I(78)/100*B(a);
        I C=16*(1-I(min(1.,beta(d).h)))-1+I(90)/100*(a-1)*(a-2)/2;
        I g=max((I(49)/48*d*(d-1)-B(a)).h,(B(d)-I(87)/100*a*(a-1)).h);
        I margin=4*C*M-g*g;
        check(C.l>0 && M.l>0 && g.l>0 && margin.l>0);
        printf("center [%.8g, %.8g]  margin > %.0f\n",a.l,d.h,floor(margin.l));
    }
}
long pos=0,fall=0;
int maxdepth=0;
void outer(I m,I s,I t,int dep){
    check(dep<60);
    maxdepth=max(maxdepth,dep);
    I x=(1+s)/(1-m),y=(1-s)/(1+m);
    I r=power(x,t),w=power(y,t-1),v=w*y;
    check(t.h<=2 || t.l>=2);
    I b=t.h<=2 ? I(73)/100 : I(min(1.,beta(t.h).h));
    I A=I(B(t.l).l,B(t.h).h)*m/(1-m*m);
    I G=((1-s)*r+(1+s)*v)/2-b + A*(m-s);
    if(G.l>0){++pos;return;}
    I F=((1-t*(1-s)/(1+s))*r+(t*(1+s)-(1-s))/(1+m)*w)/2 + A;
    if(F.l>0){++fall;return;}
    double a=(m.h-m.l)*2,bw=(s.h-s.l)*1.5,c=(t.h-t.l)*.5;
    int j=a>=bw&&a>=c?0:bw>=c?1:2;
    I box[]={m,s,t};
    I z=box[j];double mid=(z.h+z.l)*.5;check(z.l<mid && mid<z.h);
    box[j]=I(z.l,mid);outer(box[0],box[1],box[2],dep+1);
    box[j]=I(mid,z.h);outer(box[0],box[1],box[2],dep+1);
}
int main(){
    check(beta(T).l>1);
    center();
    outer(I(-.265625,.265625),I(.25,1),I(1,2),0);
    outer(I(-.265625,.265625),I(.25,1),I(2,T),0);
    printf("outer positive %ld decreasing %ld depth %d\nPASS\n",pos,fall,maxdepth);
}
