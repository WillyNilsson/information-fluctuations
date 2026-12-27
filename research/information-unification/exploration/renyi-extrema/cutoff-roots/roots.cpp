// Certified symmetry of the relaxed optimum for k=4,5,6.
// MPFR primitives adapted from ../higher/stationary.cpp.
// See roots.tex for all mathematical reductions and proof dependencies.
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
I ph(I x){return x*ln(x)-x+1;}
I h(I x){return (x-1)*(x-1)-2*ph(x);}
I phi(I x){require(x.l>=1,"upper branch");return {ph(x.l).l,ph(x.r).r};}
I philo(I x){require(x.l>0&&x.r<=1,"lower branch");return {ph(x.r).l,ph(x.l).r};}

long long lowTests;
// For lambda>0 and m>=0, g(b)=2(b-1)-(2+m)log b-lambda decreases
// strictly on 0<b<1. Newton proposes an endpoint, never a proof.
double root(double lam,double m,bool lower){
    ++lowTests;
    require(lam>0 && m>=0,"low parameters");
    double z=-lam/(2+m);
    for(int n=0;n<12;n++){
        double e=exp(z);
        z-=(2*(e-1)-(2+m)*z-lam)/(2*e-(2+m));
    }
    double p=exp(z);
    for(double rad=0x1p-44;rad<0.5;rad*=8){
        double q=min(1.,p*(lower?1-rad:1+rad));
        if(!(q>0&&q<=1))continue;
        I g=2*(I(q)-1)-(I(2)+m)*ln(q)-lam;
        if(lower?g.l>=0:g.r<=0)return q;
    }
    throw runtime_error("unverified low endpoint");
}
I low(I la,I m){return {root(la.r,m.l,true),root(la.l,m.r,false)};}

I gap(I la,I L,I B){return la*B-(1-L)*(1-L)-h(B);}

int k;
I delta(){return I(264)/1000;}
I vmin(){return I(k==4?120069:k==5?147268:173724)/100000;}
I prev(){return I(k==4?91992:k==5?120080:147278)/100000;}
I vmax(){return prev()+I(32283)/100000;}
void witness(){
    I H=k==4?19:k==5?21:22,B=I(k==4?16:k==5?14:13)/100;
    I P=H+(k-1)*B,C=ph(H)+(k-1)*ph(B);
    require(P.l>k&&C.l>k,"witness feasibility");
    require((k*(h(H)+(k-1)*h(B)-(P-k))/(C*P)).l>vmin().r,"lower witness");
    require((vmin()-prev()).l>delta().r&&vmax().r<2,"induction thresholds");
    require((k*(I(1032)/1000)-3*vmin()).r<1,"scale sum");
    require((((k-1)*I(646)+718)/1000-17*vmin()/10).r<1,"high mass");
}

I contact(I H){
    // Use h(l)+h'(l)(r-l) as an upper line up to H.r. A native
    // calculation proposes l. The directed test validates it.
    double y=H.r, L=exp(-0.5*y-1)*y;
    for(int j=0;j<80;j++){
        L=exp(-1-(y*y-1-2*y*log(y)+(1-L)*(1-L))/(2*y)+L);
    }
    for(double rad=0x1p-34;rad<.5;rad*=4){
        I l=L*(1-rad);
        require(l.l>0&&l.r<1,"contact low");
        I la=2*(l-1-ln(l));
        I b=la-(1-l)*(1-l);
        if((b+la*(I(y)-1)-h(y)).l>0)return b;
    }
    throw runtime_error("unverified tangent");
}
long long visits=0;
// Single-column upper envelopes for scale, high mass and gain.
// The duplicated-column chord bound is affine in v, tested at both ends.
void certify(I H,bool exclude,int depth=0){
    ++visits;
    I B=contact(H), C=phi(H), F=B/C;
    if(F.r<delta().l)return;
    I x=I(27)/10,w=I(17)/10,hH=h(H),hx=h(x);
    I den=x*hH-H*hx;
    if(!exclude && den.l>0 && (1/C+3*F).r<(I(1032)/1000).l &&
        (1/H+w*F).r<(I(646)/1000).l) {
        auto check=[&](I v){return ((hH-hx-v*C*(H-x))/den+w*v).r<(I(718)/1000).l;};
        if(check(delta())&&check(F))return;
    }
    require(depth<30,"scalar partition failed");
    double c=H.mid();
    require(H.l<c&&c<H.r,"midpoint");
    certify(I(H.l,c),exclude,depth+1);
    certify(I(c,H.r),exclude,depth+1);
}
long long smallVisits;
// Necessary lower bound on F after dropping epsilon and using f_0.
void smallHigh(I H,int depth=0) {
    ++smallVisits;
    I Z=ln(H);
    I price=H-2*Z,m=(H-2)/Z;
    if(price.l>0){
        I L=low(price,0),B=low(price,m);
        I f0=1-L-price*L/(1-L);
        if((m-2*Z+2-f0-B).r<0)return;
    }
    require(depth<30,"small high cannot be excluded");
    double c=H.mid();
    require(H.l<c&&c<H.r,"small split");
    smallHigh(I(H.l,c),depth+1);smallHigh(I(c,H.r),depth+1);
}
void initial(){
    require((128/ph(128)).r<delta().l&&ln(128).l>1,"high tail");
    require(ph(I(27)/10).r<1&&ln(5).l>1.5,"log checks");
    certify(I(1.375,5),true);
    certify(I(5,80),false);
    certify(I(80,128),true);
    smallHigh(I(5,12));
    require((delta()/(I(32283)/100000)).l>(I(81)/100).r,"own cost");
    require((1/ph(12)).r<.0625,"scale cap");
    I Y=I(42)/10;
    require(((ph(Y)+5)/ph(12)).r<1&&h(Y).l>Y.r,"price floor");
    require((10/ln(12)).l>4&&(160/ln(12)).r<70,"multiplier range");
    require((I(1)/12+2*(ln(80)-1+I(1)/12)/(I(81)/100)).r<10,"epsilon range");
    require(ln(12).l>2&& (ln(12)-1-2*ln(12)*ln(12)/12).l>0,"F increasing");
    require(ln(I(4000)/542).r<2,"low derivative");
    printf("scalar partition %lld nodes, low-H exclusion %lld nodes.\n",visits,smallVisits);
}
// F is strictly increasing on [12,infinity). Proposed inverses are
// accepted only by directed bounds on F or by the proven lower cutoff.
I dataF(double x){return (I(x)-2)/ln(x)-2*ln(x)+2;}
I invF(I target){
    auto inverse=[](double t,bool lower){
        if(t<=dataF(12).l)return 12.;
        double x=20;
        for(int i=0;i<10;i++){
            double z=log(x);
            x-=((x-2)/z-2*z+2-t)*z*z/(z-1+2/x-2*z*z/x);
        }
        for(double r=0x1p-38;r<.25;r*=4){
            double y=max(12.,x*(lower?1-r:1+r));
            I z=dataF(y);
            if((lower&&(y==12||z.r<=t))||(!lower&&z.l>=t))return y;
        }
        throw runtime_error("bad F");
    };
    return {inverse(target.l,true),inverse(target.r,false)};
}
I part(I x,int i,int n) {
    auto div=[&](int a){return a==0?x.l:a==n?x.r:x.l+x.width()*a/n;};
    return {div(i),div(i+1)};
}
// Lambda for a multiplier law placing mass V/m at m and the rest at 0.
I deltaL(I m,double price,double V){
    require(m.l>V&&V>0,"two-point mixture");
    I L=low(price,0),B=low(price,m), w=V/m;
    I D=(1-w)*L+w*B;
    I den=1-D;
    require(den.l>0,"P' min");
    I l=price+I(1)-V;
    return I(V)+1-((1-w)*L*(l-L)+w*B*(l+m-B))/den;
}
I mH(double x,double ep){return (I(x)-2+ep)/ln(x);}
I lH(double x,double ep){return I(x)-2*ln(x)-ep;}
I droots(I la,I m) {
    I L=low(la,0);
    // D is increasing with m. For fixed m, view it as
    // 2L-L^2 + B^2-2B-m B log B, concave in B for m>2.
    I lo=low(la,m.l),hi=low(la,m.r);
    auto eval=[](I y,double M){return y*y-2*y-M*y*ln(y);};
    double lower=min(eval(lo.l,m.l).l,eval(lo.r,m.l).l);
    double q=.25;
    for(int j=0;j<7;j++)q-=(2*q-2-m.r*(log(q)+1))/(2-m.r/q);
    I x=max(hi.l,min(hi.r,q));
    require(x.l>0&&x.r<1&&m.l>2,"max D domain");
    I res=eval(x,m.r)+(2*x-2-m.r*(ln(x)+1))*(hi-x);
    return I(lower,res.r)+L*(2-L);
}
struct Cell {
    I H={12,80},a={0,.0625},la={1,80},m={4,70},ep={0,10},V={vmin().l,vmax().r},L,Z,C;
    void prelim(){
        Z=ln(H); C=phi(H);
        a.meet(I((I(81)/100).l,1)/C);
        ep.meet(I(0,1)/H+I(0,V.r)*(Z-1+1/H)/(I(81)/100));
        la.meet({lH(H.l,ep.r).l,lH(H.r,ep.l).r});
        m.meet({mH(H.l,ep.l).l,mH(H.r,ep.r).r});
        L=low(la,0);
    }
    // Bound a representative column against all possible other
    // columns, using the hull of individual contributions.
    void step(const vector<Cell>& all,I mAll){
        prelim();
        I SA,SD;
        bool first=true;
        for(auto& q:all) {
            I B=low(q.la,m);
            I g=droots(q.la,m);
            auto add=[&](I& z,I x){if(first)z=x;else z.hull(x);};
            add(SA,q.a*philo(B));
            add(SD,q.a*g);
            first=false;
        }
        I u=1-(k-1)*SA;u.meet({(I(81)/100).l,1});
        a.meet(u/C);
        ep.meet(L*(2-L)/H+(Z-1+1/H)*(k-1)*SD/u);
        prelim();
        // Opposite shifts in epsilon and Lambda combine monotonically
        // since Lambda is 1/2-Lipschitz. Clip extended prices below at 1.
        double lambdaLow=lH(H.l,ep.l).l,lambdaHigh=lH(H.r,ep.r).r;
        lambdaLow=max(lambdaLow,1.);lambdaHigh=max(lambdaHigh,1.);
        double lower=1e6,upper=-1e6;
        int n=12;
        for(int j=0;j<n;j++){
            I mm=part(mAll,j,n);
            lower=min(lower,deltaL(mm,lambdaLow,V.l).l);
            upper=max(upper,deltaL(mm,lambdaHigh,V.r).r);
        }
        I lhs=(1-1/Z)*ep+low(la,m);
        I rhs((I(lhs.l)+lower).l,(I(lhs.r)+upper).r);
        H.meet(invF(rhs));
        prelim();
    }
    void hull(const Cell& q){
        H.hull(q.H);a.hull(q.a);la.hull(q.la);m.hull(q.m);ep.hull(q.ep);
    }

};
Cell iterate(int cuts){
    Cell z;
    for(int it=0;it<30;it++){
        vector<Cell> all,out;
        for(int i=0;i<cuts;i++){
            Cell x=z;
            x.H=part(z.H,i,cuts);
            try{
                x.prelim();
                all.push_back(x);
            }catch(Empty&){}
        }
        for(auto x:all)try{
            x.step(all,z.m);out.push_back(x);
        }catch(Empty&){}
        require(!out.empty(),"empty contractor");
        Cell y=out[0];
        for(auto& a:out)y.hull(a);

        z=y;

    }
    return z;
}
// Upper bound on Lambda', using E m = V to account for the zero row.
I lambdaPrime(I la,Cell x){
    I L=low(la,0),c0=L/(2-2*L);
    I dm,dp,dphi;
    int n=12;
    for(int j=0;j<n;j++){
        I w=part(x.m,j,n),u=low(la,w),c=u/(2+w-2*u);
        if(!j){dm=u/w;dp=c/w;dphi=philo(u);}
        else {dm.hull(u/w);dp.hull(c/w);dphi.hull(philo(u));}
    }
    I P1=1-L-x.V*dm,P2=c0+x.V*dp;
    I P=la-(1-L)*(1-L)-x.V*dphi;
    require(P1.l>0,"P' sign");
    return I(0,(P*P2/(P1*P1)).r);
}
double margin=1;
bool pass(Cell x,I H,I ep,I slope,bool verbose){
    I m={mH(H.l,ep.l).l,mH(H.r,ep.r).r};
    I la={lH(H.l,ep.r).l,lH(H.r,ep.l).r};
    I u=low(la,m),Z=ln(H);
    I S=k*x.a;
    I qlo=low(x.la,m), Q1=1-S*philo(qlo);
    require(Q1.l>0,"Q' sign");
    I T={0,(S*droots(x.la,m)/Q1).r};
    I t={0,(m*S*(I(542)/1000)/(2+m-2*qlo)/Q1).r};
    I A=lambdaPrime(la,x);
    // First vertical, then in direction (1,slope). These are partial
    // derivatives with the common functions P and Q held fixed.
    for(int step=0;step<2;step++){
        I hh=step?1:0,ee=step?slope:I(1);
        I dz=hh/H;
        I dl=hh-2*dz-ee;
        I dm=(hh+ee-m*dz)/Z;
        I du=u*(-dl-ln(u)*dm)/(2+m-2*u);
        I b=2*u/(2+m),db=(2*du-b*dm)/(2+m);
        I f=dm-2*dz-ee-du-A*dl;
        I r=ee-2*db+du-T*(dz+db)-t*dm*(Z-1+b);
        margin=min(margin,min(r.l,step?f.l:-f.r));
        if(r.l<=0||(step?f.l<=0:f.r>=0)){
            if(verbose)printf("fail step %d H %.3g ep %.3g A %.4f T %.4f t %.4f f[%.4f,%.4f] r[%.4f,%.4f]\n",step,H.l,ep.l,A.r,T.r,t.r,f.l,f.r,r.l,r.r);
            return false;
        }
    }
    return true;
}
bool slopes(Cell x,int slope,int n,int w){
    for(int i=0;i<n;i++)for(int j=0;j<w;j++)
        if(!pass(x,part(x.H,i,n),part(x.ep,j,w),I(slope)/1000,true))return false;
    return true;
}
// After symmetry, eliminate all variables except H and epsilon. Compute
// both residuals and an enclosure of every entry of their Jacobian.
struct Func{
    I m,la,u,L,g,b,a,p,V,first,second;
    I jac[2][2];
    explicit Func(I H,I ep){
        I Z=ln(H);
        m={mH(H.l,ep.l).l,mH(H.r,ep.r).r};
        la={lH(H.l,ep.r).l,lH(H.r,ep.l).r};
        u=low(la,m);L=low(la,0);
        g=gap(la,L,u);b=la-(1-L)*(1-L);
        a=1/(phi(H)+(k-1)*philo(u));
        p=(1-L)/(H+(k-1)*u-k*L);
        V=k*a*b;
        first=H*ep-L*(2-L)-(k-1)*g;
        second=V-k*p*m;
        for(int j=0;j<2;j++){
            I dh=1-j,de=j;
            I dl=dh-2*dh/H-de;
            I dm=(dh+de-m*dh/H)/Z;
            I du=-u*(dl+ln(u)*dm)/(2+m-2*u);
            I dL=-L*dl/(2-2*L);
            I dg=(u-L)*dl-m*ln(u)*du;
            I db=(1-L)*dl;
            I da=-a*a*(dh*Z+(k-1)*ln(u)*du);
            I dp=(-dL-p*(dh+(k-1)*du-k*dL))/(H+(k-1)*u-k*L);
            jac[0][j]=dh*ep+H*de-(2-2*L)*dL-(k-1)*dg;
            jac[1][j]=k*(da*b+a*db-dp*m-p*dm);
        }
    }
};
I det(const Func& f){
    return f.jac[0][0]*f.jac[1][1]-f.jac[0][1]*f.jac[1][0];
}
void newton(I& H,I& ep){
    Func f(H,ep);
    I D=det(f);
    // A failed determinant test can only skip this contraction.
    if(!D.away())return;
    I x=H.mid(),y=ep.mid();
    require(H.l<=x.l&&x.r<=H.r&&ep.l<=y.l&&y.r<=ep.r,"box center");
    Func c(x,y);
    H.meet(x+(f.jac[0][1]*c.second-f.jac[1][1]*c.first)/D);
    ep.meet(y+(f.jac[1][0]*c.first-f.jac[0][0]*c.second)/D);
}
int scanned,leaves;
I finalH,finalE;
void isolate(I H,I ep,int depth=0){
    require(depth<50&&++scanned<10000,"symmetric search limit");
    try{
        for(int j=0;j<8;j++){
            Func f(H,ep);
            if(f.first.away()||f.second.away())throw Empty{};
            ep.meet((f.L*(2-f.L)+(k-1)*f.g)/H);
            newton(H,ep);
            if(H.width()<1e-9&&ep.width()<1e-9){
                if(!leaves){finalH=H;finalE=ep;}
                else {finalH.hull(H);finalE.hull(ep);}
                ++leaves;return;
            }
        }
        double t=H.mid();
        require(H.l<t&&t<H.r,"interior split");
        isolate({H.l,t},ep,depth+1);
        isolate({t,H.r},ep,depth+1);
    }catch(const Empty&){}
}
void show(const char* name,I x){
    mpfr_set_d(R.a,x.l,MPFR_RNDN);mpfr_set_d(R.b,x.r,MPFR_RNDN);
    mpfr_printf("  %-6s [%.17RDg, %.17RUg]\n",name,R.a,R.b);
}
void strict(I x,double lo,double hi,double den){
    require(x.l>(I(lo)/den).r&&x.r<(I(hi)/den).l,"decimal claim");
}
int main(){
    printf("MPFR %s, GMP %s\n",mpfr_get_version(),gmp_version);
    initial();
    for(k=4;k<=6;k++){
        printf("k=%d\n",k);
        witness();
        lowTests=0;
        Cell x=iterate(12);
        show("high",x.H);show("eps",x.ep);
        margin=1;
        require(slopes(x,72,48,5),"directional check");
        require(margin>(I(18)/1000).r,"margin bound");
        show("margin",margin);
        scanned=leaves=0;
        isolate(x.H,x.ep);
        require(leaves>0&&det(Func(finalH,finalE)).away(),"root enclosure");
        for(int i=0;i<3;i++)newton(finalH,finalE);
        Func f(finalH,finalE);
        printf("symmetric search nodes %d, surviving leaves %d\n",scanned,leaves);
        if(k==4)strict(f.V,120079741653.,120079741654.,1e11);
        if(k==5)strict(f.V,147277911473.,147277911474.,1e11);
        if(k==6)strict(f.V,173732834095.,173732834096.,1e11);
        require((k*f.a*philo(f.L)).r<1&&(1-k*f.p).l>0&&f.L.l>0&&f.L.r<f.u.l&&f.u.r<1,
                "slack and signs");
        show("H",finalH);show("ep",finalE);show("V",f.V);show("a",f.a);show("p",f.p);show("L",f.L);show("B",f.u);
        printf("PASS k=%d, %lld low endpoints verified.\n",k,lowTests);
    }
}
