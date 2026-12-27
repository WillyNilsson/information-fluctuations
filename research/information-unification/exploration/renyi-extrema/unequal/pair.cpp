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
struct Empty {}; // Only a proved disjoint intersection can prune a box.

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
I low(I l,I s){
    require(l.l>=0&&s.l>=6,"bad parameters");
    double y=un(l.mid(),s.mid());
    require(y>=0&&y<=1,"bad proposal");
    I res=exneg((l+2-2*y)/s)-y;
    double e=(I(3)/2*max(abs(res.l),abs(res.r))).r;
    I z=I(y)+I(-e,e); z.meet({0,1});
    return z;
}
I k=424, r=k-1, h0=1/r;
#ifdef TIGHT_SLACK
// Only the slack kernel and its tail are used in this variant.
I B=I(6994731)/100000;
#else
I B=(r-h0)/ln(r);
#endif
I c=B/k, L=r+h0-2;
I d=B*(1-h0-h0*ln(r))/(L-(B-2)*(1-h0)-sq(1-h0));
I f(I s){return s.r<=14?s+(14-s)/10:s;}
I b(double m){return -I(m<14?95:m<96?42:m<300?24:0)/100000;}
I W(I l,I t,I v){return l-(t-2)*(1-v)-sq(1-v);}
// Unique optimum, located by a floating-point proposal and a checked bracket.
double score(double H,double s,double t,double &der) {
    double l=2*(H-1)-s*log(H);
    if(l<=0) { der=-1;return 1; }
    double v=un(l,t),u=un(l,s);
    double A=H+u-s;
    double w=l-(t-2)*(1-v)-(1-v)*(1-v);
    double z=2-s/H;
    der=(1-v)*(1-z*u/(s-2*u)-z)+z*v/(t-2*v)*A;
    return (1-v)*A-w;
}
I scoreI(I H,I s,I t){
    I l=2*(H-1)-s*ln(H);
    I v=low(l,t),u=low(l,s);
    return (1-v)*(H+u-s)-W(l,t,v);
}
map<pair<double,double>,double> memo;
double peak(double s,double t){
    auto key=make_pair(s,t);
    auto it=memo.find(key);if(it!=memo.end())return it->second;
    double a=s,z=(s+t)*20,der;
    double x=s*(log(s)+1)+sqrt(s*t);
    for(int n=0;n<65;n++){
        double y=score(x,s,t,der);
        if(y>0)a=x;else z=x;
        if(abs(y)<1e-14*x && 2*(x-1)>s*log(x))break;
        double x1=x-y/der;
        if(x==x1)break;
        x=(x1>a&&x1<z&&der<0)?x1:(a+z)*.5;
    }
    for(double eps=0x1p-42;eps<.01;eps*=8){
        double lo=x*(1-eps),hi=x*(1+eps);
        if(lo>s&&scoreI(lo,s,t).l>0&&scoreI(hi,s,t).r<0){
            I H(lo,hi),l=2*(H-1)-s*ln(H);
            I v=low(l,t),u=low(l,s);
            return memo[key]=(sq(f(s))*(1-v)/(c*(H-u))).r;
        }
    }
    printf("failed peak %.14g %.14g at %.14g\n",s,t,x);
    throw runtime_error("unverified peak");
}
I central_radius=I(1)/100;
void center(){
    // Hessian of c*D*target - s^2*W, with D=Delta.
    I s=B+I(-.01,.01), t=s;
    I l=L+I(-.25,.25),H=r+I(-.25,.25);
    require((2*(r-.25-1)-s*ln(r-.25)).r<l.l &&
            (2*(r+.25-1)-s*ln(r+.25)).l>l.r,"central H bounds");
    // Certify the peak is in the box by the derivative of its score.
    I u=low(l,s),v=low(l,t), A=H+u-s, X=H-u;
    I a=1/(2-s/H),h=u/(s-2*u),j=v/(t-2*v);
    I sl=j*A+(1-v)*(a-h-1);
    I ss=(1-v)*(a*ln(H)+h*(l+2-2*u)/s-1);
    I st=-j*(l+2-2*v)/t*A+1-v-v*(l+2-2*v)/t;
    require(sl.r<0&&(-sl*.25).l>((ss+I(-1,1)*max(abs(st.l),abs(st.r)))*.01).r&&ss.l>0,"central peak");
    I D=X*A, Ds=H*ln(H)-H+u+u*(l+2-2*u)/s;
    I z=ln(H),v1=(l+2-2*u)/s,v2=(l+2-2*v)/t;
    I Dss=a*sq(z)+h*sq(v1), Dsl=a*z-h*v1,Dll=a+h;
    I w=W(l,t,v),wt=v2*v+v-1,wl=1-v;
    I y=s-B,x=t-B;
    I aa=-I(115)/100000,bb=I(80)/100000,ab=-I(135)/1000000;
    I target=s-d*x+aa*y*y+bb*x*x+ab*x*y;
    I ts=1+2*aa*y+ab*x,tt=-d+2*bb*x+ab*y;
    I P=c*(Dss*target+2*Ds*ts+2*aa*D)-2*w;
    I Q=c*(Ds*tt+ab*D)-2*s*wt;
    I T=2*c*D*bb-sq(s)*j*sq(v2);
    I U=c*(Dsl*target+X*ts)-2*s*wl;
    I V=c*X*tt+sq(s)*j*v2;
    I Z=c*Dll*target-sq(s)*j;
    I det=(P-U*U/Z)*(T-V*V/Z)-sq(Q-U*V/Z);
    printf("Hessian bounds %.9g %.9g %.9g %.9g\n",Z.l,(P-U*U/Z).l,(T-V*V/Z).l,det.l);
    require(Z.l>0&&(P-U*U/Z).l>0&&det.l>0,"central Hessian");
    require((-(aa+bb)+b(70)-ab).l>0,"central pair");
}
long long leaves=0;
double margin=1e9;
I errorI(I s){
    // Delta_ss/Delta <= (4/(2-1/x)+.55/((s-2)x^2))/(1-1/x)/s^2
    I x=I(s.l>=50?23:s.l>=20?18:s.l>=10?14:11)/10;
    I coeff=(4/(2-1/x)+1/((s-2)*x*x))/(1-1/x);
    return coeff*sq((I(s.r)-s.l)/s.l)/8;
}
I base(double s,double t,I beta){
    return 2*(f(s)+f(t))-s-t-d*(I(s)+t-2*B)+beta*(s-B)*(t-B);
}
bool prove(I s,I t){
    I beta=b(s.mid())+b(t.mid());
    I es=errorI(s),et=errorI(t);
    if(max(es.r,et.r)>.25)return false;
    double u=0,v=0,m=1e10;
    for(double x:{s.l,s.r})for(double y:{t.l,t.r}){
        double a=peak(x,y),z=peak(y,x);
        u=max(u,a);v=max(v,z);
        I test=base(x,y,beta)-a-z;
        m=min(m,test.l);
        if(m<=0){
            printf("failure x %.12g y %.12g margin %.9g\n",x,y,m);
            throw runtime_error("failed corner");
        }
    }
    I rem=I(m)-u*es/(1-es)-v*et/(1-et);
    if(rem.l>0){margin=min(margin,rem.l);return true;}
    return false;
}
void grid(I s,I t,int dep=0){
    if(s.l>(B-central_radius).r&&s.r<(B+central_radius).l&&
       t.l>(B-central_radius).r&&t.r<(B+central_radius).l)return;
    if(prove(s,t)){++leaves;return;}
    require(dep<60,"depth");
    if(s.width()/sqrt(s.l)>=t.width()/sqrt(t.l)){
        grid({s.l,s.mid()},t,dep+1);grid({s.mid(),s.r},t,dep+1);
    }else{
        grid(s,{t.l,t.mid()},dep+1);grid(s,{t.mid(),t.r},dep+1);
    }
}
int main(){
    setbuf(stdout,nullptr);
    printf("B %.14g d %.14g\n",B.l,d.l);
    center();
    double nodes[]={6,10,14,20,50,69.94,69.955,96,300,16384};
    for(int i=0;i<9;i++){
        for(int j=i;j<9;j++)grid({nodes[i],nodes[i+1]},{nodes[j],nodes[j+1]});
        printf("from %.8g: %lld leaves, %zu peaks, margin > %.7g\n",nodes[i],leaves,memo.size(),margin);
    }
    return 0;
}
