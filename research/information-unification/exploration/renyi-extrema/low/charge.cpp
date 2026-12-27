// Minimum-price column, partner multiplier s>2. See charge.md.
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
double maxT=0,maxY=0;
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

bool test(I x,I tau){
    I lo=x.l,hi=x.r;
    I lam=square(x)*tau;
    double D=dtest(lo,tau.l).r;
    // No admissible point or no positive charge in these boxes.
    if(lam.l>maxlam(hi).r || (I(lam.r)+D).r<=0){++pruned; return true;}
    Stats st;
    if(!slab(lam.r,D,0,N,st))return false;
    slices+=st.n;
    maxT=max(maxT,st.a);maxY=max(maxY,st.b);
    return true;
}

void split(I x,I tau,int depth=0){
    if(test(x,tau)){++boxes; return;}
    if(depth>40 || boxes>300000){
        printf("unresolved %.15g %.15g %.15g %.15g\n",x.l,x.r,tau.l,tau.r);
        exit(1);
    }
    if((x.r-x.l)/x.l>2*(tau.r-tau.l)){
        double m=x.mid();
        require(x.l<m&&m<x.r,"x split");
        split({x.l,m},tau,depth+1);
        split({m,x.r},tau,depth+1);
    }else{
        double m=tau.mid();
        require(tau.l<m&&m<tau.r,"tau split");
        split(x,{tau.l,m},depth+1);
        split(x,{m,tau.r},depth+1);
    }
}

int main(){
    p[0]=.5;p[N]=1;
    for(int i=1;i<N;++i){
        I z=double(i)/N;
        p[i]=1/z-1/(-ln(1-z));
    }
    targetT=(I(235)/1000).l;
    targetY=(I(16)/100).l;
    double mesh[]={.125,.25,.5,1,2,4,8,16,32,49};
    for(int i=1;i<10;++i)split({mesh[i-1],mesh[i]},I(0,1));
    printf("PASS %lld closed boxes (%lld pruned), %lld positive slices\n",boxes,pruned,slices);
    printf("Largest recorded upper bounds %.10g and %.10g\n",maxT,maxY);
}
