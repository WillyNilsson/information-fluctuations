// Enclosures of real analytic functions on the unit cube in 3 variables.
// The extra scalar bounds the absolute coefficient norm of the omitted
// tail weighted by total degree. See continuum.tex for the recurrences.
#pragma once
#include "../uniform-binary/directed.hpp"
#include <array>
#ifndef DEGREE
#define DEGREE 4
#endif
namespace cube {
constexpr int N=DEGREE;
static_assert(N>=2 && N<=10);
constexpr int count(int n){return (n+1)*(n+2)*(n+3)/6;}
constexpr int M=count(N);
constexpr int idx(int i,int j,int k){
    int n=i+j+k; return count(n-1)+(i+j)*(i+j+1)/2+i;
}
struct Mon {int i,j,k,n;};
struct Table {
    Mon a[M]{};
    int add[M][M]{};
    constexpr Table(){
        for(int i=0;i<=N;i++)for(int j=0;j<=N-i;j++)for(int k=0;k<=N-i-j;k++)
            a[idx(i,j,k)]={i,j,k,i+j+k};
        for(int i=0;i<M;i++)for(int j=0;j<count(N-a[i].n);j++)
            add[i][j]=idx(a[i].i+a[j].i,a[i].j+a[j].j,a[i].k+a[j].k);
    }
};
constexpr Table tab;
struct Wide {};
inline I expI(I a) {
    auto one=[](double x,mpfr_rnd_t d){
        require(mpfr_set_d(R.a,x,MPFR_RNDN)==0,"import");
        mpfr_exp(R.v,R.a,d);
        return mpfr_get_d(R.v,d);
    };
    return {one(a.l,down),one(a.r,up)};
}
inline double ab(I x){return max(abs(x.r),abs(x.l));}
inline double lowabs(I x){return max(0.,max(x.l,-x.r));}
inline double addp(double a,double b){return R.calc<mpfr_add>(a,b,up);}
inline double timesp(double a,double b){return R.calc<mpfr_mul>(a,b,up);}
inline double quotp(double a,double b){return R.calc<mpfr_div>(a,b,up);}


struct T {
    I c[M]{};
    double err=0;
    T(){}
    T(double d){c[0]=I(d);}
    explicit T(I d){c[0]=d;}
    static T var(I d,int j){
        T p(d.mid());
        double rad=ab(d-d.mid());
        require(rad>0,"empty chart interval");
        p.c[idx(j==0,j==1,j==2)]=I(rad);
        return p;
    }
    I range() const{
        I z=c[0];
        double w=quotp(err,N+1);
        for(int i=1;i<M;i++)w=addp(w,ab(c[i]));
        return z+I(-w,w);
    }
};
struct Norm {
    double b[N+1]{},e,a=0,d=0,q=0;
    explicit Norm(const T& x) : e(x.err) {
        for(int i=0;i<M;i++){
            int n=tab.a[i].n; b[n]=addp(b[n],ab(x.c[i]));
        }
        for(int n=1;n<=N;n++){
            a=addp(a,b[n]);d=addp(d,timesp(n,b[n]));
        }
        q=addp(a,b[0]);
    }
    double v()const{return addp(a,quotp(e,N+1));}
    double all()const{return addp(q,quotp(e,N+1));}
    double grad()const{return addp(e,d);}
};
inline double cross(const Norm& a,const Norm& b){
    // Terms of (Euler a)*b with total degree > N.
    double err=addp(timesp(a.e,b.all()),timesp(a.d,quotp(b.e,N+1)));
    double suffix=0;
    for(int i=1;i<=N;i++){
        suffix=addp(suffix,b.b[N+1-i]);
        err=addp(err,timesp(i,timesp(a.b[i],suffix)));
    }
    return err;
}
inline double pe(const Norm& a,const Norm& b){return addp(cross(a,b),cross(b,a));}
inline T operator+(const T& a,const T& b){
    T r;for(int i=0;i<M;i++)r.c[i]=a.c[i]+b.c[i];
    r.err=addp(a.err,b.err);return r;
}
inline T operator-(const T& a,const T& b){
    T r;for(int i=0;i<M;i++)r.c[i]=a.c[i]-b.c[i];
    r.err=addp(a.err,b.err);return r;
}
inline T operator-(const T& a){
    T r;for(int i=0;i<M;i++)r.c[i]=-a.c[i];
    r.err=a.err;return r;
}
inline T operator*(const T& a,const T& b){
    T r;
    for(int i=0;i<M;i++)for(int j=0;j<count(N-tab.a[i].n);j++){
        auto& m=r.c[tab.add[i][j]];
        m=m+a.c[i]*b.c[j];
    }
    r.err=pe(Norm(a),Norm(b));return r;
}
inline T scale(const T& a,I v){
    T r;for(int j=0;j<M;j++)r.c[j]=a.c[j]*v;
    r.err=timesp(a.err,ab(v));return r;
}
inline T operator*(double x,const T& a){return scale(a,I(x));}
inline T operator*(const T& a,double x){return scale(a,I(x));}
inline T operator/(const T& a,double x){return scale(a,I(1)/x);}


inline T inv(const T& a){
    Norm n(a);
    double gap=(I(lowabs(a.c[0]))-n.v()).l;
    if(gap<=0)throw Wide{};
    double beta=quotp(1,gap);
    T r(1/a.c[0]);
    // Solve the convolution triangularly in degree.
    for(int j=0;j<count(N-1);j++){
        if(j) r.c[j]=r.c[j]*(-r.c[0]);
        for(int i=1;i<count(N-tab.a[j].n);i++){
            auto& m=r.c[tab.add[i][j]];
            m=m+a.c[i]*r.c[j];
        }
    }
    for(int j=count(N-1);j<M;j++)r.c[j]=r.c[j]*(-r.c[0]);
    r.err=timesp(timesp(beta,pe(n,Norm(r))),addp(1,quotp(timesp(beta,n.grad()),N+1)));
    return r;
}
inline T operator/(const T& a,const T& b){return a*inv(b);}
inline T expT(const T& a){
    Norm n(a);
    double gap=(I(1)-I(n.grad())/(N+1)).l;
    if(gap<=0)throw Wide{};
    T r(expI(a.c[0]));
    I u[M];
    for(int i=1;i<M;i++)u[i]=a.c[i]*tab.a[i].n;
    for(int j=0;j<count(N-1);j++){
        if(j) r.c[j]=r.c[j]/tab.a[j].n;
        for(int i=1;i<count(N-tab.a[j].n);i++){
            auto& m=r.c[tab.add[i][j]];
            m=m+u[i]*r.c[j];
        }
    }
    for(int j=count(N-1);j<M;j++)r.c[j]=r.c[j]/N;
    r.err=quotp(cross(n,Norm(r)),gap);
    return r;
}


// cosh(sqrt(x)), sinhc(sqrt(x)), or exprel(x). Use series at zero.
// |x|_1<=6. Bound terms beyond the cutoff by geometric majorants.
inline T special(const T& a,int mode){
    require(0<=mode && mode<=2,"mode");
    Norm n(a);if(n.all()>6)throw Wide{};
    int end=mode==2?44:23;
    T r(1);
    auto fac=[&](int i){return mode==2? i+1 : (2*i+mode)*(2*i+mode-1);};
    for(int i=end;i>=1;i--) r=1+(a*r)/fac(i);
    double term=1;
    for(int i=1;i<=end+1;i++)term=quotp(timesp(6,term),fac(i));
    double err=timesp(2,term);
    r.c[0]=r.c[0]+I(-err,err);
    // This tail can affect low-degree coefficients too. Distribute an
    // interval to each, and keep a separate derivative remainder.
    double de=timesp(timesp(err,end+1),n.grad());
    for(int j=1;j<M;j++)r.c[j]=r.c[j]+I(-de,de);
    r.err=addp(r.err,de);return r;
}

struct Grad {
    I c[count(N-1)]{};
    double err;
    Grad(const T& a,int j):err(a.err){
        for(int i=0;i<count(N-1);i++){
          auto m=tab.a[i];
          int l=idx(m.i+(j==0),m.j+(j==1),m.k+(j==2));
          c[i]=a.c[l]*(j==0?m.i+1:(j==1?m.j+1:m.k+1));
        }
    }
    double weight()const{
        double v=0;
        for(auto z:c)v=addp(v,ab(z));
        return v;
    }
};


inline T product(const Grad& a,const Grad& b){
    T r;
    double tail=addp(timesp(a.err,addp(b.err,b.weight())),timesp(b.err,a.weight()));
    for(int i=0;i<count(N-1);i++)for(int j=0;j<count(N-1);j++){
        I v=a.c[i]*b.c[j];
        if(tab.a[i].n+tab.a[j].n>N){ tail=addp(tail,ab(v)); continue; }
        auto& m=r.c[tab.add[i][j]]; m=m+v;
    }
    // Store just a function-value error encoded as err/(N+1).
    // Only addition and sign tests may be applied to this result.
    r.err=timesp(tail,N+1);return r;
}

inline I enclosure(const T& a){
    I v=a.c[0]; double w=quotp(a.err,N+1);
    for(int i=1;i<M;i++){
        auto m=tab.a[i];
        if((m.i|m.j|m.k)&1)w=addp(w,ab(a.c[i]));
        else v=v+I(min(0.,a.c[i].l),max(0.,a.c[i].r));
    }
    return v+I(-w,w);
}
inline bool sign(const T& e,const T& f,bool pivot,int chart){
    Grad ex(e,0),ey(e,1),fx(f,0),fy(f,1);
    T det=chart==1?product(fy,ex)-product(fx,ey):product(fx,ey)-product(fy,ex);
    if(enclosure(det).l>0)return true;
    if(!pivot)return false;
    for(int i=1;i<=3;i++){
        double d=f.c[i].mid();
        if(abs(d)<1e-14)continue;
        double k=det.c[i].mid()/d;
        if(enclosure(det-k*f).l>0)return true;
    }
    return false;
}
}
