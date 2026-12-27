// Directed proof for the terminal supporting line, C++17 and MPFR.
// Every interval arithmetic operation is rounded outward by MPFR.
#include <mpfr.h>
#include <algorithm>
#include <limits>
#include <cmath>
#include <cstdio>
#include <stdexcept>
using namespace std;

void require(bool b){ if(!b)throw runtime_error("failed certificate"); }
static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53,
              "IEEE 754 binary64 required for interval endpoints");
struct I {
    double l,h;
    I(double a):l(a),h(a){require(isfinite(a));}
    I(double a,double b):l(a),h(b){require(isfinite(a)&&isfinite(b)&&a<=b);}
};
struct Ops{
    mpfr_t a,b,z;
    Ops(){mpfr_inits2(96,a,b,z,(mpfr_ptr)0);}
    ~Ops(){mpfr_clears(a,b,z,(mpfr_ptr)0);}
    template<auto op> double calc(double x,double y,mpfr_rnd_t d){
        require(mpfr_set_d(a,x,MPFR_RNDN)==0 && mpfr_set_d(b,y,MPFR_RNDN)==0);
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
    require(y.l>0);
    return x*I(R.calc<mpfr_div>(1,y.h,down),R.calc<mpfr_div>(1,y.l,up));
}
I power(I x,I t){
    require(x.l>=0 && t.l>=0); // 0^0 = 1 for the constant zeroth power
    return {R.calc<mpfr_pow>(x.l,x.l<1?t.h:t.l,down),
            R.calc<mpfr_pow>(x.h,x.h<1?t.l:t.h,up)};
}
const I L(R.log2val(down),R.log2val(up));

#include <map>
#include <vector>
int oplog(mpfr_ptr x,mpfr_srcptr y,mpfr_srcptr,mpfr_rnd_t d){return mpfr_log(x,y,d);}
I logi(I u){require(u.l>0);return {R.calc<oplog>(u.l,0,down),R.calc<oplog>(u.h,0,up)};}

I hull(I a,I b){return {min(a.l,b.l),max(a.h,b.h)};}
double absmax(I z){return max(abs(z.l),abs(z.h));}
I atanhI(I v){return logi((1+v)/(1-v))/2;}
I H0(double v){I p=(1+I(v))/2,q=(1-I(v))/2;return 0-p*logi(p)-q*logi(q);}
I F0(double v,I t){return power((1+I(v))/2,t+1)+power((1-I(v))/2,t+1);}
I G0(double v,I t){
    if(v==0)return (t+1)*power(.5,t);
    return (power((1+I(v))/2,t+1)-power((1-I(v))/2,t+1))/v;
}
I W0(double v){ // Z(1) - Z(v)
    if(v==0)return 1-L;
    I p=(1+I(v))/2,q=(1-I(v))/2;
    return (p*logi(p)-q*logi(q))/v;
}
I H(I v){return hull(H0(v.h),H0(v.l));}
I F(I v,I t){return hull(F0(v.h,t),F0(v.l,t));}
I G(I v,I t){return hull(G0(v.h,t),G0(v.l,t));}
I W(I v){return hull(W0(v.h),W0(v.l));}
// Dyadic cutoff in the v coordinate, so (1-v)/2 = 2^{-18}.
const double topline=1-0x1p-17;
const I delta=.265625;
map<double,I> roots;
I tangency(double t){
    if(roots.count(t))return roots.at(t);
    if(t<3.717895162963){
       require((I(t)*1e13).h<=37178951629630LL);
       return I(0);
    }
    auto test=[&](double v){
        I df=(1+I(t))/2*(power((1+I(v))/2,t)-power((1-I(v))/2,t));
        return df*H0(v)-(1-F0(v,t))*atanhI(v);
    };
    double l=0,h=.99;require(test(h).l>0);
    for(int j=0;j<39;++j){
        double v=.5*(l+h);I q=test(v);
        if(q.l>0)h=v;
        else if(q.h<0)l=v;
        else break;
    }
    roots.emplace(t,I(l,h));
    return {l,h};
}
struct Params{
    I t,u,a,K;
    Params(I w):t(w),u(tangency(w.l).l,tangency(w.h).h),
      a((1-F(u,t))/H(u)),K((t-1-t*F(u,t)+G(u,t))/W(u)){}
};

// All following derivatives are with respect to r=v^2.
I Fp(double v,I t){
    if(v==0)return (t+1)*t*power(.5,t+1);
    I x=v;
    return (t+1)*(power((1+x)/2,t)-power((1-x)/2,t))/(4*x);
}
I Gp(double v,I t){
    if(v==0)return (t+1)*t*(t-1)*power(.5,t+1)/3;
    I x=v;
    return ((t+1)/2*(power((1+x)/2,t)+power((1-x)/2,t))-G0(v,t))/(2*x*x);
}
I Zp(double v){
    if(v==0)return I(1)/6;
    I x=v;
    return (atanhI(x)/x-1)/(2*x*x);
}
I nHpp(double v){
    if(v==0)return I(1)/6;
    I x=v;
    return (x/(1-x*x)-atanhI(x))/(4*x*x*x);
}
// Lower enclosure needed only. On 0<=v<=.2 use the integral bound.
I Fpp(double v,I t){
    I a=t+1, full=a*t*(t-1)*(t-2)*power(.5,t+1)/6;
    if(v<=.2){
        if(t.l>=4)return full;
        return full*power(1-I(v),t-3);
    }
    I x=v;
    return (a*t/4*(power((1+x)/2,t-1)+power((1-x)/2,t-1))-2*Fp(v,t))/(4*x*x);
}
I lowerQ(I v,I t,I a,I K,I f,I g){
    I b=v*delta, S=(K-a)*(1-b/2)+a/(2*(1+b));
    if(v.l>0 && ((t+1)*v.l-2-(t-1)*b).l>=0)return S;
    I T=(t+1)*f-(2+(t-1)*b)*g;
    if(T.l>=0)return S;
    return S + t*T/(2*power(1-b,t+2));
}
bool tail(const Params &p){
    I t=p.t,a=p.a,K=p.K,v=topline;
    I h=H0(topline),m=18*L;
    I D=a-(t+1)/m,J=t*(t+1)/m+K/v;
    I Q=(K-a)*(1-delta/2)+a/(2*(1+delta));
    return ((t+1)*v-2-(t-1)*delta).l>0 && D.l>0 && Q.l>0 && (4*Q*D-h*J*J).l>0;
}
long long direct=0,local=0,countt=0, attempted=0;
int maxt=0,maxv=0;
bool scalar(I v,const Params &p,int depth=0){
    ++attempted;
    maxv=max(maxv,depth);
    I t=p.t,u=p.u,a=p.a,K=p.K;
    I f=F(v,t),g=G(v,t),q=lowerQ(v,t,a,K,f,g);
    if(q.l>0){
        I P=f+a*H(v)-1;
        double r=absmax(t*f-g-(t-1)+K*W(v));
        if((4*q*P-I(r)*r).l>0){++direct;return true;}
        if(v.l<=u.h+.3&&v.h>=u.l-.3){
           I y=hull(v,u);
           I fp=hull(Fp(y.l,t),Fp(y.h,t)),gp=hull(Gp(y.l,t),Gp(y.h,t));
           I zp=hull(Zp(y.l),Zp(y.h));
           I fpp=t.l>=4?Fpp(y.l,t):Fpp(y.h,t);
           I b=fpp-a*nHpp(y.h);
           double e=absmax(t*fp-gp-K*zp);
           if((2*q*b-I(e)*e).l>0){++local;return true;}
        }
    }
    double vmin=max(1e-8,(t.h-t.l)/1000.);
    if(depth>32||v.h-v.l<vmin)return false;
    double m=.5*(v.h+v.l);
    require(m>v.l&&m<v.h);
    return scalar({v.l,m},p,depth+1)&&scalar({m,v.h},p,depth+1);
}

void band(I t,int depth=0){
  maxt=max(maxt,depth);
  long long d=direct,k=local;
  if(t.h-t.l<=.51){
     Params p(t);
     if((p.K-p.a).l>0&&p.a.l>0&&tail(p)&&scalar({0,topline},p)){
       ++countt;return;
     }
     if(depth>=22){
        printf("FAIL [%.15g, %.15g] u %.10g .. %.10g K %.10g a%.10g\n",t.l,t.h,p.u.l,p.u.h,p.K.l,p.a.h);
        throw runtime_error("unresolved");
     }
  }
  direct=d;local=k;
  double m=.5*(t.l+t.h);require(t.l<m&&m<t.h);
  band({t.l,m},depth+1);
  band({m,t.h},depth+1);
}
int main(){
  setbuf(stdout,nullptr);
  double a=3.71789;
  require((I(a)*1e13).h<37178951629630LL);
  for(double b:{4.,5.,6.,8.,12.,16.,20.,24.,28.,30.,32.}){
    band({a,b});
    printf("through %.3f, bands %lld direct %lld local %lld depth(t,v) %d %d visited %lld\n",b,countt,direct,local,maxt,maxv,attempted);
    a=b;
  }
  puts("PASS terminal supporting line");
}

