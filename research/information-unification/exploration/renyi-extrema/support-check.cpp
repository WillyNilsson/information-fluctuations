// Directed scalar bound for the minimum-price column when an all-low
// row is supported. See support-audit.md for the proof and replay.
// Interval primitives and the low-root test are from unequal/small.cpp.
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
I multiplier(I H,I lambda){return (2*(H-1)-lambda)/ln(H);}

I square(I x){return x*x;}
I dtest(I x,I t){
 I H=1+x,Z=ln(H);
 return 1-H*(1-(2/Z-2/x))-(H-Z)*x/Z*t;
}
I maxlam(I x){I z=ln(1+x);return 2*(x-z)/(1+z);}
long long countMin=0; double highs=0, lows=0;
bool testMin(I x,I t){
 I loX=x.l,hiX=x.r;
 I H1=1+loX,H2=1+hiX;
 I lam=square(x)*t;
 // Test the multiplier and the low cost mate before bounding T.
 if(lam.l>maxlam(hiX).r)return true;
 if(ln(H2).r<1 && (1-hiX+lam.l).l>0 && ph(1-hiX+lam.l).r<ph(H2).l)return true;
 double D=dtest(loX,t.l).r;
 if((lam.r+I(D)).r<=0)return true;
 I z2=low(lam.r,2);
 I B2=I(lam.r)/(1-z2)-(1-z2);
 double highTest=(lam.r*(D+B2)).r;
 if(highTest>(x.r<=.875?.125:(I(2)/5).l))return false;
 // Enclose the actual high multiplier and the hypothetical low.
 double m0=max(0.,(multiplier(H1,lam.r)-2).l);
 double m1=(multiplier(H2,lam.l)-2).r;
 if(m1<0)return true;
 I zmin=lam.l>1.e-10?1-low(lam.l,(I(m1)+2).r):I(0);
 I zmax=1-low(lam.r,(I(m0)+2).l);
 double A=max((loX-zmax-m1).l,(square(loX+zmin)/(3*(H2+1-zmin))).l);
 // This function alone certifies a proposed lower bound on 1-U0.
 auto pass=[&](I z){
  I v=-ln(1-z);
  I sig=(lam.r+2*z)/v;
  I B=lam.r/z+2-sig-z;
  if(B.r<A)return true;
  if(ph(1-z).r>ph(H1).l)return false;
  I c=(lam.l+2*z)/v;
  auto F=[&](I h){return square(h-1)-c*ph(h)-lam.l*(h-1)-z*(lam.l/z+2-c-z);};
  return max(F(H1).r,F(H2).r)<0;
 };
 double a=0,b=1;
 // Native proposal for the threshold B(z)=A.
 double a0=0,b0=1;
 for(int k=0;k<23;k++){
  double m=(a0+b0)*.5;
  if(lam.r/m+2+(lam.r+2*m)/log1p(-m)-m<A)a0=m;else b0=m;
 }
 if(a0>0&&a0<1&&pass(a0))a=a0;
 if(x.r>.5&&x.l<4){

  if(x.l<2){
   double aa=0,bb=1;
   for(int k=0;k<24;k++){
    double m=(aa+bb)/2;
    if((1-m)*log1p(-m)+m<(1+x.l)*log1p(x.l)-x.l)aa=m;
    else bb=m;
   }
   b=aa;
  }
  // test scalar contact
  a0=a;b0=b;
  for(int k=0;k<23&&a0<b0;k++){
    double m=(a0+b0)*.5,c=-(lam.l+2*m)/log1p(-m),w=lam.l+m*(2-c-m);
    auto F=[&](double xx){return xx*xx-c*((1+xx)*log1p(xx)-xx)-lam.l*xx-w;};
    if(max(F(x.l),F(x.r))<0)a0=m;else b0=m;
  }
  if(a0>a&&a0<1&&pass(a0))a=a0;
 }
 // Upper bounds for the low-row error.
 I z=a;
 double dt=1e6;
 if(a>0){
  I C=(lam.r+2*z)/(-ln(1-z)); I Y=1-z;
  double h=(I(min(2.,C.r))-D).r;
  I tmp=h<=0?I(0):h>=2*Y.r ? Y*(h-Y):square(I(h))/4;
  dt=min((I(lam.r)+D-1+tmp).r,(I(lam.r)/z+(I(D)-1)*z).r);
  if(x.r<1)dt=min(dt,(I(lam.r)/z+(I(D)-1)*z-(1-hiX)*(square(z)/6+I(lam.r)/2)).r);
  if(a<.6){
    I chord=Y*(C-D-Y);
    double early=(I(lam.r)+D-1+chord).r;
    double late=(I(lam.r)/I(.6)+(I(D)-1)*I(.6)).r;
    dt=min(dt,max(early,late));
  }
 }
 if(dt>(x.l>=.875?0:(I(2)/100).l))return false;
 highs=max(highs,highTest);lows=max(lows,dt);
 return true;
}

void branch(I x,I t,int dep=0){
 if(testMin(x,t)){countMin++;return;}
 if(dep>34||countMin>65000){printf("bad box %.13g %.13g %.13g %.13g\n",x.l,x.r,t.l,t.r);exit(1);}
 if((x.r-x.l)/x.l>1.3*(t.r-t.l)){branch({x.l,x.mid()},t,dep+1);branch({x.mid(),x.r},t,dep+1);}
 else{branch(x,{t.l,t.mid()},dep+1);branch(x,{t.mid(),t.r},dep+1);}
}

int main(){
 setbuf(stdout,nullptr);
 double nodes[]={.01,.05,.1,.2,.4,.6,.75,.875,1,1.3,1.6,2,3,4,6,9,16,24,49};
 for(int i=1;i<19;i++){
   branch({nodes[i-1],nodes[i]},I(0,(I(1)/3).r));
 }
 printf("PASS %lld closed boxes, largest recorded bounds %.9g and %.9g\n",countMin,highs,lows);
 return 0;
}
