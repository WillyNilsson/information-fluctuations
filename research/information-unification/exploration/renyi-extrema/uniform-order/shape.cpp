// Shape of the equal-cost rare-column coefficient. See order.tex.
// The proof needs signs on boxes only. No fitted input files or root solver.
#define FULL_MPFR
#include "../uniform-binary/directed.hpp"
#include <array>
I ex(I a) {
    auto one=[](double x,mpfr_rnd_t d){
        require(mpfr_set_d(R.a,x,MPFR_RNDN)==0,"import");
        mpfr_exp(R.v,R.a,d);
        return mpfr_get_d(R.v,d);
    };
    return {one(a.l,down),one(a.r,up)};
}
constexpr int N=64;
using Ser=array<I,N+1>;
Ser S(I t){
    Ser c{}; c[0]=1;
    for(int n=1;n<=N;n++) c[n]=c[n-1]*t*t/(2*n*(2*n+1));
    return c;
}
Ser series_ratio(){
    // A=2z S'(z)/S(z), with S(z)=sinh(sqrt(z))/sqrt(z).
    auto c=S(1);
    Ser a{};
    for(int k=1;k<=N;k++){
        a[k]=2*k*c[k];
        for(int i=1;i<k;i++)a[k]=a[k]-a[i]*c[k-i];
    }
    return a;
}
Ser eminus(I t){
    static const Ser a=series_ratio();
    Ser e{};e[0]=1;
    for(int k=1;k<=N;k++){
        I h=0;
        for(int i=1;i<=k;i++)h=h+i*a[i]*e[k-i];
        e[k]=-t*h/k;
    }
    return e;
}
Ser product(const Ser& a,const Ser& b){
    Ser c{};
    for(int k=0;k<=N;k++)for(int i=0;i<=k;i++)c[k]=c[k]+a[i]*b[k-i];
    return c;
}
Ser den(){
    auto c=S(1),e=eminus(1);
    for(int k=0;k<=N;k++)c[k]=c[k]-e[k];
    return c;
}
Ser num(I t){
    auto s=S(1),a=S(t+1),b=product(eminus(1),S(t));
    for(int k=0;k<=N;k++)a[k]=(1+t)*a[k]-t*b[k];
    auto c=product(eminus(t),a);
    for(int k=0;k<=N;k++)c[k]=c[k]-s[k];
    return c;
}
struct Eval{I f,d,dd;};
Eval values(const Ser& a,I z){
    // Simultaneous Horner evaluation after removing the zero constant.
    I f=0,d=0,dd=0;
    for(int j=N;j>=1;j--){
        dd=dd*z+2*d; d=d*z+f; f=f*z+a[j];
    }
    // Cauchy bound for all three discarded tails on 0 <= z <= 1.
    const I tail(-0x1p-36,0x1p-36);
    return {f+tail,d+tail,dd+tail};
}
long long blocks=0,series_count=0,direct_count=0;
bool series_box(const Ser& p,I z,int depth){
    static const Ser j=den();
    auto a=values(p,z),b=values(j,z);
    if((a.dd*b.f-a.f*b.dd).r<0 || (a.d*b.f-a.f*b.d).away()){
        ++series_count; return true;
    }
    if(!depth)return false;
    return series_box(p,{z.l,z.mid()},depth-1) && series_box(p,{z.mid(),z.r},depth-1);
}
void series_test(I t,int depth){
    auto nc=series_count;
    if(series_box(num(t),{0,1},10)){++blocks;return;}
    series_count=nc;
    require(depth>0,"order subdivision");
    series_test({t.l,t.mid()},depth-1);
    series_test({t.mid(),t.r},depth-1);
}
struct Point{ I gap,charge,cap,k,p,H,B; };
Point direct(I w,I t){
    I s=ex(-w),m=ex(-t*w),r=1-s,j=w-1+s;
    I a=w*s/r,b=s*j/(r*r),L=1-a,H=ex(L),B=H*s;
    I v=s*(1-m)/r,l=(1-m*(1+t*r))/j;
    I Z=t-(t*(H-1)+H)*v+(H-1)*l;
    I c=1-H*a,F=1-(H-1)*v;
    I gap=Z*c-L*(H*F-ex((1-t)*L));
    I lp=r*(t*(t+1)*m-l)/j;
    I Zp=b*((t*(H-1)+2*H)*l-(t+1)*H*v)+(H-1)*lp;
    I charge=Zp+b*(t-1-1/L)*Z;
    return {gap,charge,c,c.l>0?(ex(t*L)*F-1)/c:I(0),(1-B)/(H-B),H,B};
}
void direct_test(I w,I t,int depth){
    auto x=direct(w,t);
    if(x.gap.away() || x.charge.r<0){++direct_count;return;}
    require(depth>0,"direct subdivision");
    if(w.width()>3*t.width()){
        direct_test({w.l,w.mid()},t,depth-1);
        direct_test({w.mid(),w.r},t,depth-1);
    }else{
        direct_test(w,{t.l,t.mid()},depth-1);
        direct_test(w,{t.mid(),t.r},depth-1);
    }
}

void sample(){
    auto f=[](I t){return t-ex(1)*(1-ex(-t));};
    I l=I(2493753530376LL)/1000000000000LL;
    I r=I(2493753530377LL)/1000000000000LL;
    require(f(l).r<0 && f(r).l>0,"limit bracket");
    printf("PASS 2.493753530376 < t_c < 2.493753530377\n");
    l=I(52911495662LL)/10000000000LL;
    r=I(52911495663LL)/10000000000LL;
    require(direct(l,2).gap.l>0 && direct(r,2).gap.r<0,"maximum bracket");
    auto x=direct({l.l,r.r},2);
    require(x.k.l>6.398847965 && x.k.r<6.398847967 &&
            x.p.l>.374715792 && x.p.r<.374715794,"sample bounds");
    printf("PASS 5.2911495662 < w(2) < 5.2911495663\n");
    for(auto t:{make_pair("H",x.H),make_pair("B",x.B),make_pair("p",x.p),make_pair("K3",x.k)})
        printf("%s in [%.17g, %.17g]\n",t.first,t.second.l,t.second.r);
}
int main(){
    sample();
    const I t(1.65625,2.5);
    series_test(t,22);
    printf("PASS series %lld order slabs, %lld boxes\n",blocks,series_count);fflush(stdout);
    for(double w=2; w<16; ++w) direct_test({w,w+1},t,50);
    printf("PASS direct %lld boxes\n",direct_count);
}
