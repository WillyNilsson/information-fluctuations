// Strengthened minimum-price test in strict-charge.md. MPFR machinery and
// partner slab code from ../low/charge.cpp.
// Interval arithmetic and price bounds adapted from ../support-check.cpp.
#include <mpfr.h>
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <cstdio>
#include <stdexcept>
#include <limits>
using namespace std;

static_assert(numeric_limits<double>::radix==2 && numeric_limits<double>::digits==53,
              "binary64 endpoints required");
void require(bool ok,const char* why){if(!ok) throw runtime_error(why);}

// Every interval endpoint is a finite dyadic. Conversion into MPFR is
// exact. Both the operation and export use the same directed rounding.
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
I square(I x){return x*x;}
I dtest(I x,I t){
 I H=1+x,Z=ln(H);
 return 1-H*(1-(2/Z-2/x))-(H-Z)*x/Z*t;
}
I maxlam(I x){I z=ln(1+x);return 2*(x-z)/(1+z);}

// Dyadic deficit mesh. p(z) increases from 1/2 to 1.
constexpr int N=4096;
I p[N+1];
double targetT,targetY;
long long boxes=0,pruned=0,slices=0;

struct Stats {
    long long n=0;
    double a=0,b=0;
};
// G(lambda,z) = z(s-2) decreases in z.
// B(lambda,z) = W(lambda,s)/z increases in z.
// Both increase in lambda at a fixed z. Test positive parts only.
bool slab(double L,double D,int i,int j,Stats &st){
    I a=double(i)/N,b=double(j)/N;
    double G=(L-a*p[i]*(L+2*a)).r;
    if(G<=0)return true;
    double B=(L*p[j]+b*(2*p[j]-1)+D).r;
    if(B<=0)return true;
    double u=(b*B).r,v=(I(G)*B).r;
    if(u<targetT && v<targetY){
        ++st.n; st.a=max(st.a,u);st.b=max(st.b,v);
        return true;
    }
    if(i+1==j)return false;
    int k=(i+j)/2;
    return slab(L,D,i,k,st)&&slab(L,D,k,j,st);
}

// x=r, tau=lambda/r^2. The variable C encloses a lower bound for C/r^2.
// A trial y=bisection endpoint only matters if its directed test passes.
I phi(I h){return h*ln(h)-h+1;}
I Lminus(I x){return ((1/x+I(1)/2)-1/ln(1+x))/x;}
I Lplus(I z){if(z.l==0)return I(1)/12;if(z.r>=1)return I(1)/2;return (1/z-1/(-ln(1-z))-I(1)/2)/z;}
const double forced=(I(2)/3).r;
long long visits=0;
bool ok(I x,I tau){
  I lt=maxlam(x.r);
  I l=square(x)*tau;
  if(l.l>lt.r)return true;
  l.r=min(l.r,lt.r);
  if(x.l>1.72)l.r=min(l.r,(I(x.r)-1).r);
  if(l.l>l.r)return true;
  if(ln(1+I(x.r)).r<1 && (1-I(x.r)+l.l).l>0 && phi(1-I(x.r)+l.l).r<phi(1+I(x.r)).l)return true;
  I rlambda=x*tau;
  rlambda.r=min(rlambda.r,(l.r/I(x.l)).r);
  if(rlambda.l>rlambda.r)return true;
  I C=(2-rlambda)*Lminus(x.r)+I(tau.l)/2;
  I D=dtest(x.l,tau.l);
  I Forig=I(1)-l.r-D;
  I q;
  if((C*square(x.l)).l>(1+I(l.r)).r)q=Forig;
  else {
    double y=0,b=min(1.,(1/I(x.r)).l),m=Lminus(x.r).l;
    double z=x.r, a=rlambda.r;
    for(int j=0;j<20;j++){
      double u=(y+b)/2,w=u*z, A=(1/w+1/log1p(-w)-.5)/w;
      if(u*(2*u+a)*A<(2-a)*m)y=u;else b=u;
    }
    I U=y;
    if(y<=0 || ((2-I(a))*m-U*(2*U+a)*Lplus((U*z).r)).l<0)return false;
    I B=C+(I(1)-1/U)*tau/x;
    q=B.l>0 ? min(Forig.l,((1+U)*B*square(x.l)).l) : 0;
    // contact enclosure
    if(x.r>.24&&x.l<9.){
      double u=0,v=min(1.,x.r);
      for(int j=0;j<20;j++){
        double m=(u+v)/2,h=1+x.l,c=(l.l+2*m)/(-log1p(-m));
        if((1-m)*log1p(-m)+m<=h*log(h)+1-h &&
           max(x.l*x.l-c*(h*log(h)+1-h)-l.l*x.l,x.r*x.r-c*((1+x.r)*log1p(x.r)-x.r)-l.l*x.r)<l.l+(2-c)*m-m*m)u=m;
        else v=m;
      }
      if(u>0){
        I a=u;
        I t=(l.l+2*a)/(-ln(1-a));
        I W=l.l+(2-t)*a-square(a);
        auto high=[&](I w){return square(w)-l.l*w-t*phi(1+w);};
        if(phi(1-a).r<=phi(1+I(x.l)).l&&max(high(x.l).r,high(x.r).r)<W.l){
          I S=(2-(l.r+2*a)/(-ln(1-a)))*(1-a)-l.r+square(a)-D*a;
          q=max(q.l,min(Forig.l,S.l));
        }
      }
    }
  }
  I H=1+I(x.r);
  double want=(square(I(x.r)/H)/8).r;
  if(q.l<want)return false;
  if((l.r+D).r<=0){++pruned;return true;}
  if(x.r<=.5 && (I(l.r)*(l.r+D)*forced).r<q.l)return true;
  Stats st;
  targetT=1e9;
  targetY=(q/forced).l;
  if(!slab(l.r,D.r,0,N,st))return false;
  slices+=st.n;
  return true;
}
void branch(I x,I t,int dep=0){
  ++visits;
  if(ok(x,t)){++boxes;return;}
  if(dep>40||boxes>200000){
    printf("failed at %.11g %.11g %.11g %.11g, boxes %lld\n",x.l,x.r,t.l,t.r,boxes);
    exit(2);
  }
  auto m1=x.mid(),m2=t.mid();
  require(x.l<m1 && m1<x.r && t.l<m2 && m2<t.r,"split");
  if((x.r-x.l)/x.l>1.4*(t.r-t.l)){branch({x.l,m1},t,dep+1);branch({m1,x.r},t,dep+1);}
  else{branch(x,{t.l,m2},dep+1);branch(x,{m2,t.r},dep+1);}
}
int main(){
 setbuf(stdout,nullptr);
 p[0]=.5;p[N]=1;
 for(int i=1;i<N;++i){
   I z=double(i)/N;
   p[i]=1/z-1/(-ln(1-z));
 }
 double mesh[]={.0625,.125,.25,.5,1,1.5,2,2.5,3,4,8,16,32,49};
 for(int i=1;i<14;i++){
   branch({mesh[i-1],mesh[i]},I(0,(I(1)/3).r));
   printf("to %g boxes %lld (%lld pruned) slices %lld\n",mesh[i],boxes,pruned,slices);
 }
}
