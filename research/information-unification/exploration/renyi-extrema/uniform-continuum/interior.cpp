// Joint-order certificate. The tests certify a positive orientation at
// each possible critical point in the two finite charts. See continuum.tex.
#include "taylor.hpp"
using namespace cube;
using std::array;

inline T aT(const T& x){
    if(x.c[0].l<.5)return inv(special(x,2));
    T m=expT(-x);
    return x*m/(1-m);
}
inline T bT(const T& x){
    T m=expT(-x);
    return .5 + m/(1-m)-inv(x);
}
inline T gT(const T& x,const T& a){return (1-expT(-x))*expT(-a);}
inline T upper(const T& x,const T& t){
    if(x.c[0].l<.5)
        return special(-(1+t)*x,2)/special(-x,2);
    return (1-expT(-(1+t)*x))/((1+t)*(1-expT(-x)));
}
inline T remainderF(const T& x,const T& t){
    return t*upper(x,t)-(1-expT(-t*x))/x;
}
// 1 means excluded sign, 2 means orientation, 0 means subdivide.
int separated(const T& r,const T& z,const T& t){
    T ar=aT(r),az=aT(z),tau=az-ar,xi=z+tau,rho=r-tau;
    T k=expT(-t*tau);
    T f=k*remainderF(rho,t)-remainderF(xi,t)
        +(bT(rho)+bT(xi))*(upper(r,t)-k*upper(z,t));
    if(enclosure(f).away())return 1;
    T e=(gT(r,ar)+gT(z,az))/gT(r+z,aT(r+z));
    return sign(e,f,true,0)?2:0;
}


static T B;
struct Pair{ T e,o; };
inline Pair operator+(const Pair& p,const Pair& q){return {p.e+q.e,p.o+q.o};}
inline Pair operator-(const Pair& p,const Pair& q){return {p.e-q.e,p.o-q.o};}
inline Pair operator-(const Pair& p){return {-p.e,-p.o};}
inline Pair operator*(const Pair& p,const Pair& q){
    return {p.e*q.e+B*p.o*q.o,p.e*q.o+p.o*q.e};
}
inline Pair operator*(const T& v,const Pair& p){return {v*p.e,v*p.o};}
inline Pair rec(const Pair& p){
    T a=inv(p.e*p.e-B*p.o*p.o);
    return {a*p.e,-a*p.o};
}
inline Pair ep(const Pair& p){
    T x=B*p.o*p.o;
    T a=expT(p.e);
    return {a*special(x,0),a*p.o*special(x,1)};
}
int centered(const T& w,const T& y,const T& t){
    B=y;
    Pair axis{w,1},one{1,0},b=ep(-axis),a=axis*b*rec(one-b);
    T k=-2*a.o; // tau=h*k
    Pair row{w,1-k},m=ep(-row);
    Pair H=m*rec(one-m)-rec(row);
    Pair G=inv(1+t)*((one-ep((-(1+t))*axis))*rec(one-b));
    Pair F=(t/(1+t))*((one-ep((-(1+t))*row))*rec(one-m))
            -(one-ep((-t)*row))*rec(row);
    T u=t*k/2,q=B*u*u;
    T c=special(q,0),s=u*special(q,1);
    T val=c*F.o-s*F.e+(1+2*H.e)*(c*G.o+s*G.e);
    if(enclosure(val).away())return 1;
    T e=(2*((one-b)*ep(-a)).e)/gT(2*w,aT(2*w));
    return sign(e,val,true,1)?2:0;
}


static long long calls=0, proved[3]={},deep=0,wide=0;
#ifndef START_W
#define START_W 1
#endif
int mode=0;
void run(I x,I y,I t,int dep){
    if(mode==0 && ((I(x.r)-y.l).r<1 || (I(x.r)+y.r).r<2*START_W))return;
    if(++calls>50000000)throw runtime_error("node limit");
    if(dep>deep)deep=dep;
    try{
        T a=T::var(x,0),b=T::var(y,1),c=T::var(t,2);
        int h=(mode==0?separated(a,b,c):centered(a,b,c));
        if(h){++proved[h];return;}
    }catch(Wide&){++wide;}
    if(dep>=60){
        fprintf(stderr,"unresolved %d: [%.18g,%.18g] [%.18g,%.18g] [%.18g,%.18g]\n",
            mode,x.l,x.r,y.l,y.r,t.l,t.r);
        throw runtime_error("depth");
    }
    const double scaleA=mode==0?1:1,scaleB=mode==0?1:3.5;
    double m=max(x.width()*scaleA,max(y.width()*scaleB,t.width()*1.7));
    if(x.width()*scaleA==m){
        run({x.l,x.mid()},y,t,dep+1);run({x.mid(),x.r},y,t,dep+1);
    }else if(y.width()*scaleB==m){
        run(x,{y.l,y.mid()},t,dep+1);run(x,{y.mid(),y.r},t,dep+1);
    }else{
        run(x,y,{t.l,t.mid()},dep+1);run(x,y,{t.mid(),t.r},dep+1);
    }
}


int main(int argc,char **argv){
#ifdef FULL_MPFR
    puts("Arithmetic FULL_MPFR");
#else
    puts("Arithmetic IEC 60559 outward + MPFR");
#endif
    require(fegetround()==FE_TONEAREST,"incorrect rounding mode");
    printf("degree %d lower w %d\n",N,START_W);
    I t((I(5)/3).l,3);
    int m=argc>=2?atoi(argv[1]):-1;
    int a=argc>=3?atoi(argv[2]):-1;
    int b=argc>=4?atoi(argv[3]):-1;
    for(mode=0;mode<=1;mode++)if(m<0||m==mode){
        for(int i=mode?START_W:1;i<(mode?10:14);i++)if(a<0||a==i){
            for(int j=0;j<(mode?1:min(i,9));j++)if(b<0||b==j){
                I x(i,i+1),y=mode?I(0,.25):I(j,j+1);
                run(x,y,t,0);
                printf("PASS %s %d %d cells %lld sign %lld det %lld splitWide %lld depth %lld\n",
                  mode?"central":"direct",i,j,calls,proved[1],proved[2],wide,deep);
                fflush(stdout);deep=0;calls=wide=proved[1]=proved[2]=0;
            }
        }
    }
}
