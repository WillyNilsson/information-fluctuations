// Directed proof for the signed comparison, k = d - 2 = 428 through 900.
// Derived from unequal/pair.cpp and extreme/*.cpp, using the interval engine
// from uniform-small/interval.hpp. See comparison.md for the analytic bounds.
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
// and next representable binary64 numbers. Log uses MPFR and exp has a Taylor enclosure or MPFR.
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
#include <unordered_map>
I lg_dyadic(double z){
    static unordered_map<double,I> cache;
    auto it=cache.find(z);
    if(it!=cache.end())return it->second;
    I t(R.logarithm(z,down),R.logarithm(z,up));
    if(cache.size()>150000)cache.clear();
    cache.emplace(z,t);
    return t;
}
I ln(I a){if(a.l==a.r)return lg_dyadic(a.l);return {lg_dyadic(a.l).l,lg_dyadic(a.r).r};}
#include <map>
#include <tuple>
I sq(I x){return x*x;}
I ex_one(double z){
#ifndef FULL_MPFR
    if(z>40)return {0,0x1p-57};
    if(z<0)
#endif
    {
        require(mpfr_set_d(R.a,-z,MPFR_RNDN)==0,"import");
        mpfr_exp(R.v,R.a,down); double lo=mpfr_get_d(R.v,down);
        mpfr_exp(R.v,R.a,up); return {lo,mpfr_get_d(R.v,up)};
    }
    const int n=int(z*1.4426950408889634+0.5);
    require(n>=0 && n<=58,"binary exponent");
    double r=n*0x1.62e42fefa39efp-1-z;
    require(abs(r)<.35,"reduction");
    double p=1;
    for(int i=14;i>=1;--i)p=1+p*r/i;
    return {ldexp(p-0x1p-42,-n),ldexp(p+0x1p-42,-n)};
}
I exneg(I v) {return {ex_one(v.r).l,ex_one(v.l).r};}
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
// At lambda>=3 and s>=2 the low fixed-point map has Lipschitz
// constant <= 2/(3e) < 1/3. Multiply the residual by 3/2.
I low(I l,I s){
    require(l.l>=3&&s.l>=2,"bad parameters");
    double y=un(l.mid(),s.mid());
    require(y>=0&&y<=1,"bad proposal");
    I res=exneg((l+2-2*y)/s)-y;
    double e=(I(3)/2*max(abs(res.l),abs(res.r))).r;
    I z=I(y)+I(-e,e); z.meet({0,1});
    return z;
}

#include <cstdlib>
I k,r,h0,B,c,L,d;
bool first;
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
    I aa=-I(115)/100000*70/B,bb=I(80)/100000*70/B,ab=-I(135)/1000000*70/B;
    I target=s-d*x+aa*y*y+bb*x*x+ab*x*y;
    I ts=1+2*aa*y+ab*x,tt=-d+2*bb*x+ab*y;
    I P=c*(Dss*target+2*Ds*ts+2*aa*D)-2*w;
    I Q=c*(Ds*tt+ab*D)-2*s*wt;
    I T=2*c*D*bb-sq(s)*j*sq(v2);
    I U=c*(Dsl*target+X*ts)-2*s*wl;
    I V=c*X*tt+sq(s)*j*v2;
    I Z=c*Dll*target-sq(s)*j;
    I det=(P-U*U/Z)*(T-V*V/Z)-sq(Q-U*V/Z);

    require(Z.l>0&&(P-U*U/Z).l>0&&det.l>0,"central Hessian");
    require((-(aa+bb)+b(B.mid())*70/B-ab).l>0,"central pair");
}
long long leaves=0;
double margin=1e9;
I errorI(I s){
    // Delta_ss/Delta <= (4/(2-1/x)+.55/((s-2)x^2))/(1-1/x)/s^2
    I x=I(s.l>=50?23:s.l>=20?18:s.l>=10?14:11)/10;
    I coeff=(4/(2-1/x)+1/((s-2)*x*x))/(1-1/x);
    return coeff*sq((I(s.r)-s.l)/s.l)/8;
}
// Price comparison and clipping.
I price(I H,I s){return 2*(H-1)-s*ln(H);}
I trialLow(I l,double s){
    require(l.l>=3,"price");
    if(s==0)return 0;
    double v=un(l.mid(),s);
    require(0<=v&&v<=1,"low proposal");
    I res=exneg((l+2-2*v)/s)-v;
    I t=I(v)+I(-2,2)*max(abs(res.l),abs(res.r));
    t.meet({0,1});return t;
}
I kernel(I l,double t,int alt){
    if(t==0)return alt?I(0):l+1;
    I v=trialLow(l,t);
    if(alt)return I(t)/B*(l+1)-t+v*(t-v);
    return W(l,t,v);
}
long long extras=0;
void residual(double s,double t,int alt,I xi,double a,double b1,int dep=0){
    I l=price(a,s),m=price(b1,s);
    if(m.r<3)return;
    ++extras;
    if(l.l>=3){
        I u=trialLow(l,s),D=(a-u)*(a+u-s);
        if((xi*D-kernel(l,t,alt)).l>0&&(xi*(D+(a-u)*(m-l))-kernel(m,t,alt)).l>0)return;
    }else{
        I h(a,b1),g(3,m.r),u=trialLow(g,s);
        if((xi*(h-u)*(h+u-s)-kernel(g,t,alt)).l>0)return;
    }
    if(dep>=55){printf("bad residual %g %g %d H %g xi %g\n",s,t,alt,a,xi.l);throw runtime_error("subdivision");}
    double x=(a+b1)/2;
    residual(s,t,alt,xi,a,x,dep+1);residual(s,t,alt,xi,x,b1,dep+1);
}
map<tuple<double,double,int>,double> mem;
double upperRatio(double s,double t,int alt){
    if(alt&&t==0)return 0;
    if(!alt&&s>=6&&t>=6)return (I(peak(s,t))/sq(f(s))).r;
    auto key=make_tuple(s,t,alt);
    if(mem.count(key))return mem[key];
    double a=max(2.5,s),x=a,y=(s+t+70)*40;
    double w=alt?t/B.mid()-1:0;
    // Untrusted proposal. The curvature test and residual chords check it.
    for(int n=0;n<65;n++){
        double h=.5*(x+y),l=2*(h-1)-s*log(h);
        if(l<3){x=h;continue;}
        double u=s>0?un(l,s):0,v=t>0?un(l,t):0;
        double g=(1+w)*(l+1)-t+v*(t-v);
        if(g<=0||(1+w-v)*(h+u-s)>g)x=h;else y=h;
    }
    I H=y*(1+1e-12),l=price(H,s);
    require(l.l>3,"proposal");
    I u=trialLow(l,s),v=trialLow(l,t),D=(H-u)*(H+u-s);
    I g=kernel(l,t,alt),gp=(alt?I(t)/B:I(1))-v;
    I xi=g/D*(1+I(1)/10000000000.);
    require(xi.l>0 && H.l>s && l.l>3,"positive proposal");
    I p=xi*D-g,q1=xi*(H-u)-gp;
    for(int j=0;j<=10;j++){
        double m=j==0?3:y-(y-a)/pow(2.,j);
        I z=j==0?I(3):price(m,s);
        if(z.l<3)continue;
        I shift=l-z, chord=xi*(D-(H-u)*shift+sq(shift)/4)-kernel(z,t,alt);
        if(!shift.away()||chord.l<=0)continue;
        I gamma=(chord-p+q1*shift)/sq(shift);
        if(p.l>0&&gamma.l>0&&(4*p*gamma-q1*q1).l>0){
            if(j>0)residual(s,t,alt,xi,a,m);
            return mem[key]=(xi/c).r;
        }
    }
    xi=xi*(1+I(1)/10000);
    // W <= l+1 ; hence K <= max(1,t/B) (l+1) <= 2H max(1,t/B).
    residual(s,t,alt,xi,a,(I(s)+2*max(1.,(I(t)/B).r)/xi).r);
    return mem[key]=(xi/c).r;
}
I F(I s,I slab){if(slab.l>=12)return s;
    if(slab.l>=7)return (75*s+30)/100;
    return (63*s+47)/100;
}
I coef(I s,I slab){
    if(first)return slab.l>=8?d-b(slab.mid())*(s-B)*70/B:I(12)/100;
    return slab.l>=24?d-b(slab.mid())*(s-B)*70/B:I(slab.l<12?100:(r.l<690?126:110))/1000;}
I ceilingK(I s){
    if(first)return (68-12*(s-B))/100;
    return (64-10*(s-B))/100;}
I loss(I s){
    if(s.l>=6)return errorI(s);
    // H>=2.5, H>1.4s, log H/H <= 1/e. Delta_ss/Delta <= 1.
    return sq(I(s.r)-s.l)/8;
}
struct Bound{I val;double err;};
Bound single(double x,double y,I s,int alt){
    I z=F(x,s),h=2*z-x;
    I base=alt?(y*h+(y-B)*ceilingK(x))/B:h+coef(x,s)*(B-y);
    I v=sq(z)*upperRatio(x,y,alt);
    return {base-v,v.r};
}
bool clip(I s){return first?(s.l>=24&&s.r<=300):(s.l>=14&&s.r<=550);}
double ordinary(I s,I t,int a,int z){
    double m=1e20,u=0,v=0;
    for(double x:{s.l,s.r})for(double y:{t.l,t.r}){
        auto A=single(x,y,s,a),Z=single(y,x,t,z);
        u=max(u,A.err);v=max(v,Z.err);m=min(m,(A.val+Z.val).l);
    }
    I es=loss(s),et=loss(t);
    return (I(m)-u*es/(1-es)-v*et/(1-et)).l;
}
bool ok(I s,I t){
    if(max(loss(s).r,loss(t).r)>.24)return false;
    bool a=clip(s)&&t.r>B.l,z=clip(t)&&s.r>B.l;
    double m=1e20;
    for(int i=0;i<=a;i++)for(int j=0;j<=z;j++){
        double v=ordinary(s,t,i,j);
        if(v<=0&&clip(t)&&s.r<=B.l)v=max(v,ordinary(s,t,i,1));
        if(v<=0&&clip(s)&&t.r<=B.l)v=max(v,ordinary(s,t,1,j));
        if(v<=0)return false;
        m=min(m,v);
    }
    margin=min(margin,m);return true;
}
void subdiv(I s,I t,int dep=0){
    if(s.l>(B-central_radius).r&&s.r<(B+central_radius).l&&
       t.l>(B-central_radius).r&&t.r<(B+central_radius).l)return;
    if(ok(s,t)){++leaves;return;}
    if(dep>55){
        printf("failure %.11g %.11g : %.10g %.10g %.10g %.10g\n",s.l,t.l,ordinary(s,t,0,0),ordinary(s,t,1,0),ordinary(s,t,0,1),ordinary(s,t,1,1));
        throw runtime_error("depth");
    }
    if(s.width()/sqrt(s.l+1)>=t.width()/sqrt(t.l+1)){
        subdiv({s.l,s.mid()},t,dep+1);subdiv({s.mid(),s.r},t,dep+1);
    }else{
        subdiv(s,{t.l,t.mid()},dep+1);subdiv(s,{t.mid(),t.r},dep+1);
    }
}
vector<double> knots;

int reg(){
    for(size_t i=1;i<knots.size();i++){
        for(size_t j=i;j<knots.size();j++)subdiv({knots[i-1],knots[i]},{knots[j-1],knots[j]});

    }
    return 0;
}

I G(I s,I slab){return slab.l>=8?F(s,slab):(55*s+40)/100;}
I sw(I s){return 2*G(s.l,s)-s.l;} // h increasing
I sqrtupper(I y){
    double p=sqrt(y.r)*(1+1e-14);
    require(sq(I(p)).l>=y.r,"sqrt");return p;
}
// For price z<=3 use tangent count with j=5. For t>=6 the
// upper bound is proportional to 1/(t-2), hence convex in t.
I numer(double z,double t){
    I l=z;
    if(t>=6)return l*(l/2+5)/(I(t)-2);
    double v=min(1.,sqrtupper(3*l).r);
    if(t>=2)v=min(v,sqrtupper(l).r);
    if(t>0){
        I a=0;
        for(int i=0;i<5;i++)a=exneg((l+2-2*a)/t).l;
        v=min(v,(1-a).r);
    }
    I w=(l+v)*v;
    if(t>=2)w=min(w.r,z);
    if(t>2)w=min(w.r,(sq(l)/(2*(I(t)-2))).r);
    return w+5*I(v);
}
long long visits=0;
struct Piece{double lambda,inv;};
map<pair<double,double>,vector<Piece>> boxes;
void fill(I s,I H,vector<Piece>& out){
    ++visits;
    I x=H-1;
    I l=price(H.l,s.r),r1=price(H.r,s.l);
    if(r1.r<=0||l.l>3)return;
    double lo=max(0.,l.l),hi=min(3.,r1.r);
    if(H.r<=2.718){
        if(s.r<=2)return;
        hi=min(hi,(sq(x)/3).r);
    }
    if(lo>hi)return;
    if(H.width()>.005*min(x.l,3.0)){
        fill(s,{H.l,H.mid()},out);fill(s,{H.mid(),H.r},out);return;
    }
    I u=1;
    if(s.r==0)u=0;
    else if(lo>0)for(int j=0;j<7;j++)u=exneg((I(lo)+2-2*u)/s.r).r;
    I den=max((5*(H-u)).l,min((H*(H+5-s)).l,((H-u)*(H+u+5-s)).l));
    out.push_back({hi,(sq(G(s.r,s))/(c*den)).r});
}
map<tuple<double,double,double>,double> seen;
double mixed(I s,double t){
    auto key=make_tuple(s.l,s.r,t>=6?6:t);
    if(!seen.count(key)){
        double y=min(t,6.);
        I m=0;
        if(s.l>=40){
            // H>2.2s. Use H-u>=H-1 and H+u-s+5>=H-s.
            m=numer(3,y)/(c*(I(22)/10-I(1)/40)*I(12)/10);
        }else{
            if(s.r>2&&s.l<=2.11){
                // For 1<H<1.1 we use sqrt(3 lambda) <= .8 (H-u).
                I z=I(1)/10;
                I q=y>=6? z/3*(5+sq(z)/6)/4 :
                       (I(5)+z+sq(z)/3)*(y>=2?I(58)/100:I(8)/10);
                m=q*sq(G(min(2.11,s.r),s))/(5*c);
            }
            auto ky=make_pair(s.l,s.r);
            if(!boxes.count(ky)){
                auto &out=boxes[ky];
                fill(s,{1.099,2.718},out);fill(s,{2.718,200},out);
            }
            for(auto p:boxes.at(ky)){
                if((I(p.inv)*9).r<=m.r)continue;
                m=max(m.r,(I(p.inv)*numer(p.lambda,y)).r);
            }
        }
        seen[key]=m.r;
    }
    I v=seen[key];
    return t>=6?(4*v/(I(t)-2)).r:v.r;
}
I lowbound(I s,I t,double x,double y){
    return sw(s)+coef(x,s)*(B-y)-mixed(s,t.l>=6?y:t.l);
}
double together(I s,I t,bool both,int alt){
    double m=1e20,v=0;
    if(!both&&loss(t).r>.24)return -1;
    for(double x:{s.l,s.r})for(double y:{t.l,t.r}){
        I z=lowbound(s,t,x,y);
        if(both)z=z+lowbound(t,s,y,x);
        else{auto k1=single(y,x,t,alt);v=max(v,k1.err);z=z+k1.val;}
        m=min(m,z.l);
    }
    if(both)return m;
    I e=loss(t);
    return (I(m)-v*e/(1-e)).l;
}
bool confirm(I s,I t,bool both){
    double m=together(s,t,both,0);
    if(!both&&clip(t)&&s.r<=B.l&&m<=0)m=max(m,together(s,t,false,1));
    if(!both&&clip(t)&&s.r>B.l&&m>0)m=min(m,together(s,t,false,1));
    if(m<=0)return false;
    margin=min(margin,m);return true;
}
void tile(I s,I t,bool both,int dep=0){
    if(confirm(s,t,both)){++leaves;return;}
    if(dep>31){
        printf("fail %.10g %.10g %d at %.9g %.9g, pieces %.9g %.9g\n",s.l,t.l,both,together(s,t,both,0),together(s,t,both,1),lowbound(s,t,s.l,t.l).l,lowbound(t,s,t.l,s.l).l);
        throw runtime_error("too deep");
    }
    if(s.width()/(s.l+3)>=t.width()/(t.l+3)){
        tile({s.l,s.mid()},t,both,dep+1);tile({s.mid(),s.r},t,both,dep+1);
    }else{
        tile(s,{t.l,t.mid()},both,dep+1);tile(s,{t.mid(),t.r},both,dep+1);
    }
}

int lowcheck(){
    vector<double> a={0,1,2,3,4,5,6,7,8,10,12,14,20,24,40,50,96,220,300,550,65536};
    for(size_t i=1;i<a.size();i++){
        for(size_t j=1;j<a.size();j++){
            tile({a[i-1],a[i]},{a[j-1],a[j]},false);
            if(j>=i)tile({a[i-1],a[i]},{a[j-1],a[j]},true);
        }

    }
    return 0;
}

I capq;
struct Face {double lambda,j,h;};
I rate(I s){
    if(first)return I(s.l<12?120:(r.l<500?(s.l<14?142:s.l<24?160:180):(s.l<14?135:s.l<24?149:165)))/1000;
    return I(s.l<12?100:(r.l<690?(s.l<14?125:s.l<24?135:145):(s.l<14?115:s.l<24?117:132)))/1000;}
I rootBox(I a){
    double p=sqrt(a.l)*(1-1e-14);
    require(sq(I(p)).r<=a.l,"sqrt lower");
    return {p,sqrtupper(a).r};
}
I positiveLow(I l,double s){
    if(s==0)return 0;
    I v(0,1);
    for(int i=0;i<5;i++)v=exneg((l+2-2*v)/s);
    return v;
}
long long visits2=0;
map<pair<double,double>,vector<Face>> tabs;
void form(I s,I H,vector<Face>& out){
    I lo=price(H.l,s.r),hi=price(H.r,s.l);
    if(hi.r<.718||lo.l>hi.r)return;
    ++visits2;
    I l(max(lo.l,.718),hi.r);
    if(l.l*10000<7181)l.l=(I(718)/1000).l;
    I u(0,1);
    if(H.width()<H.l/16)u=I(0,positiveLow(l.l,s.r).r);
    if(((H-u)*(H+u-s)*c*capq).l>sq(F(s.r,s)).r && s.l>=8)return;
    if(H.width()>.002*H.l){
        form(s,{H.l,H.mid()},out);form(s,{H.mid(),H.r},out);return;
    }
    u.l=positiveLow(l.r,s.l).l;
    I X=H-u,A=H+u-s;
    for(int j:{0,5}){
        if((j==0&&l.r<3)||(j==5&&l.l>3))continue;
        I F1=j==0?F(s,s):G(s,s);
        I C=c*capq*X*(A+j);
        if(sq(F1).r<=C.l)continue;
        I F2=(72*s+30)/100;
        I f0(min(F1.l,F2.l),min(F1.r,F2.r));
        I f1=rootBox(C);
        I hj=max(double(j),(sq(f0)/(c*capq*X)-A).r);
        I h=2*max(f0.l,f1.l)-s;
        out.push_back({j==5?min(3.,l.r):l.r,hj.r,h.l});
    }
}
map<tuple<double,double,double>,double> seen2;
I adjusted(I s,double t){
    auto key=make_tuple(s.l,s.r,t);
    if(seen2.count(key))return seen2[key];
    auto g=make_pair(s.l,s.r);
    if(!tabs.count(g))form(s,{2.718,800},tabs[g]);
    double m=1e10;
    for(auto p:tabs.at(g)){
        I l=p.lambda,j=p.j;
        if((p.h-capq*(l+1+j)).l>=m)continue;
        I cost=l+1+j;
        if(t>2){
            I w=(l/2+j)*l/(I(t)-2);
            if((p.h-capq*w).l>=m)continue;
            cost=min(cost.r,w.r);
        }
        if(t>0){
            I v=positiveLow(l,t);
            I w=l+1-t+v*(t-v)+j*(1-v);
            cost=min(cost.r,w.r);
        }
        m=min(m,(p.h-capq*cost).l);
    }
    return seen2[key]=m;
}
double signedPair(I s,I t,int mode,int alt){
    double m=1e20,v=0;
    if(mode==0&&loss(t).r>.24)return -1;
    I g=adjusted(s,t.l);
    for(double x:{s.l,s.r})for(double y:{t.l,t.r}){
        I val=g+rate(s)*(B-y);
        if(mode==0){auto q=single(y,x,t,alt);v=max(v,q.err);val=val+q.val;}
        if(mode==1)val=val+lowbound(t,s,y,x);
        if(mode==2)val=val+adjusted(t,s.l)+rate(t)*(B-x);
        m=min(m,val.l);
    }
    if(mode)return m;
    I e=loss(t);
    return (I(m)-v*e/(1-e)).l;
}
void signedTile(I s,I t,int mode,int dep=0){
    double m=signedPair(s,t,mode,0);
    if(!mode&&clip(t)&&s.r<=B.l&&m<=0)m=max(m,signedPair(s,t,mode,1));
    if(!mode&&clip(t)&&s.r>B.l&&m>0)m=min(m,signedPair(s,t,mode,1));
    if(m>0){margin=min(margin,m);++leaves;return;}
    if(dep>28){
        printf("failure %.10g %.10g %d at %.9g %.9g, pieces %.9g\n",s.l,t.l,mode,signedPair(s,t,mode,0),signedPair(s,t,mode,1),adjusted(s,t.l).l);
        throw runtime_error("signed depth");
    }
    if(s.width()/(s.l+3)>=t.width()/(t.l+3)){
        signedTile({s.l,s.mid()},t,mode,dep+1);signedTile({s.mid(),s.r},t,mode,dep+1);
    }else{
        signedTile(s,{t.l,t.mid()},mode,dep+1);signedTile(s,{t.mid(),t.r},mode,dep+1);
    }
}
void floorTest(I s,int mode,int dep=0){
    if(!mode&&clip(s))return; // true by construction
    double m=1e20,v=0;
    for(double x:{s.l,s.r}){
        I test=(B-x)*(first?12:10)/100+I(first?(s.l<12?10:s.l<14?63:68):(s.l<12?10:s.l<14?60:64))/100;
        if(mode==0){auto q=single(x,0,s,0);v=max(v,q.err);test=test+q.val;}
        if(mode==1)test=test+lowbound(s,0,x,0);
        if(mode==2)test=test+adjusted(s,0)+rate(s)*B;
        m=min(m,test.l);
    }
    if(!mode){I e=loss(s);m=e.r>=.24?-1:(I(m)-v*e/(1-e)).l;}
    if(m>0){margin=min(margin,m);++leaves;return;}
    if(dep>20){printf("floor failure %.12g %d at %.9g\n",s.l,mode,m);throw runtime_error("floor");}
    floorTest({s.l,s.mid()},mode,dep+1);floorTest({s.mid(),s.r},mode,dep+1);
}
int scheck(){
    vector<double> a={0,1,2,3,4,5,6,7,8,10,12,14,20,24,40,50,96,180,220,240,300,550,65536};
    for(size_t i=1;i<a.size();i++)for(int k1=0;k1<(a[i]<=240?3:2);k1++)floorTest({a[i-1],a[i]},k1);

    for(size_t i=1;a[i]<=240;i++){
        for(size_t j=1;j<a.size();j++){
            for(int m=0;m<2+(j>=i&&a[j]<=240);m++)signedTile({a[i-1],a[i]},{a[j-1],a[j]},m);
        }

    }
    return 0;
}

void clipCap(I s){
    I e=loss(s);
    if(e.r<.1){
        double u=0,m=1e9;
        for(double x:{s.l,s.r}){
            double y=(sq(I(x))*upperRatio(x,0,0)).r;
            u=max(u,y);
            m=min(m,(I(x)+ceilingK(x)+B*28/100-y).l);
        }
        if((I(m)-u*e/(1-e)).l>0){++leaves;return;}
    }
    require(s.width()>.0001,"clip ceiling");
    clipCap({s.l,s.mid()});clipCap({s.mid(),s.r});
}
int ends(){
    center();if(first)clipCap({24,300});else clipCap({14,550});
    I S=B+I(-1,1)/100;
    require((price(r-5,S)-L).r<-.25&&(price(r+5,S)-L).l>.25,"peak bracket");
    for(int j=0;j<480;j++){
        I H=(r-6)+I(j,j+1)/40;
        I l=price(H,S),u=low(l,S);
        I rem=S+B*coef(S,S)+ceilingK(S)-sq(S)*(l+1)/(c*(H-u)*(H+u-S));
        require(rem.l>0,"center inactive");margin=min(margin,rem.l);
    }

    for(double h:{r.l-5,r.r+5})for(int i=-20;i<20;i++)for(int j=-20;j<20;j++){
        I s=B+I(i,i+1)/2000,t=B+I(j,j+1)/2000;
        I l=price(h,s),u=low(l,s),v=low(l,t);
        I p=s-B,q=t-B;
        I D=s-d*q-(I(115)*p*p-I(80)*q*q)/100000*70/B-I(135)*p*q/1000000*70/B;
        I m=D-sq(s)*W(l,t,v)/(c*(h-u)*(h+u-s))-(I(28)/100-coef(s,s))/100;
        require(m.l>0,"center gain");margin=min(margin,m.l);
    }

    return 0;
}
int main(int argc, char **argv){
    setbuf(stdout,nullptr);
    arithmetic_check();
    int start=argc>1?atoi(argv[1]):428,stop=argc>2?atoi(argv[2]):argc>1?start:900;
    require(argc<=3 && start>=428 && stop<=900 && start<=stop,"range");
    printf("k  center_boxes ordinary_boxes small_boxes signed_boxes  four_diagnostic_margins\n");
    for(int i=start;i<=stop;i++){
        r=i;k=r+1;h0=1/r;B=(r-h0)/ln(r);
        c=B/k;L=r+h0-2;d=B*(1-h0-h0*ln(r))/(L-(B-2)*(1-h0)-sq(1-h0));
        first=i<=600;
        capq=I(first?102:101)/100;
        require(c.l>(I(first?1560:1468)/10000).r,"c lower bound");
        require((B.r<95.98||B.l>96.02) && B.l>70 && B.r<133,"B range");
        require(d.r<.195 && d.l>.171,"central slope");
        for(I g:{I(8,14),I(14,24),I(24,96),I(96,300),I(300,65536)}){
            I t=coef(g,g);
            if(!first && g.l==8)t.hull(coef(12,I(12,14)));
            require(((!first && g.l<24) || t.l>(I(first?12:10)/100).r) && t.r<(I(28)/100).l,"coefficient");
        }
        knots={0,1,2,3,4,5,6,7,8,10,12,14,20,24,50,96,220,300,550,65536,B.l-.007,B.r+.007};
        sort(knots.begin(),knots.end());
        memo.clear();mem.clear();seen.clear();seen2.clear();tabs.clear();boxes.clear();
        printf("%d",i);
        vector<double> gaps;
        for(auto test:{ends,reg,lowcheck,scheck}){
            margin=1e9;leaves=extras=visits=visits2=0;
            test();
            require(leaves>0&&margin>0,"empty check");
            printf(" %lld",leaves);gaps.push_back(margin);
        }
        for(double q:gaps)printf(" %.9g",q);
        putchar('\n');
    }
    printf("PASS signed comparison for %d <= k <= %d\n",start,stop);
}
