// Endpoint derivative along binary capacity levels.  See edge.tex.
#define FULL_MPFR
#include "../uniform-binary/directed.hpp"
#include <array>
#include <map>

I ex(I a) {
    auto one=[](double x,mpfr_rnd_t d){
        require(mpfr_set_d(R.a,x,MPFR_RNDN)==0,"import");
        mpfr_exp(R.v,R.a,d);
        return mpfr_get_d(R.v,d);
    };
    return {one(a.l,down),one(a.r,up)};
}

// J_n(s) = integral_0^1 v^n exp(-s v) dv, n=0,1,2.
using Vec = array<I,3>;
Vec js(double x) {
    static map<double,Vec> cache;
    auto q=cache.find(x);if(q!=cache.end())return q->second;
    I s=x,W=ex(-s);
    Vec a;
    if(abs(x)>=.5) {
        a[0]=(1-W)/s;
        a[1]=(a[0]-W)/s;
        a[2]=(2*a[1]-W)/s;
    } else {
        I term=1;
        for(int i=0;i<=20;i++) {
            for(int j=0;j<=2;j++)a[j]=a[j]+term/(i+1+j);
            term=term*(-s)/(i+1);
        }
        for(I& y:a)y=y+I(-0x1p-84,0x1p-84);
    }
    cache[x]=a;
    return a;
}
Vec js(I x) {
    auto a=js(x.r),b=js(x.l);
    for(int j=0;j<=2;j++)a[j]=I(a[j].l,b[j].r);
    return a;
}

// The value and its first two z-derivatives, with t fixed.
struct J {I v,d,f;
    J(I v=0,I d=0,I f=0):v(v),d(d),f(f){}
    J(double x):v(x){}
};
J operator-(J a){return {-a.v,-a.d,-a.f};}
J operator+(J a,J b){return {a.v+b.v,a.d+b.d,a.f+b.f};}
J operator-(J a,J b){return a+(-b);}
J operator*(J a,J b){
    return {a.v*b.v,a.d*b.v+a.v*b.d,a.f*b.v+2*a.d*b.d+a.v*b.f};
}
J chain(J a,I v,I d,I f){return {v,d*a.d,f*a.d*a.d+d*a.f};}
J inv(J a){I x=1/a.v;return chain(a,x,-x*x,2*x*x*x);}
J jfun(J a){auto x=js(a.v);return chain(a,x[0],-x[1],x[2]);}
J efun(J a){I x=ex(a.v);return chain(a,x,x,x);}

J F(I Z,I T){
    J z(Z,1),t(T),k=inv(jfun(z)),a=inv(jfun(-z)),s=efun(-k),h=jfun(k);
    J W=efun(-a*t),V=efun(-k*t);
    return h-1+(1-W)*J(1/T)+(1-s)*W+(1-s-a)*W*jfun(z*t)-(h-s)*V;
}
I C(I z){
    I a=1/js(-z)[0];
    return ln(1+(1-ex(-z))*ex(-a));
}

long long nodes=0,boxes=0;
void test(I z,I t,int dep){
    J f=F(z,t);
    ++nodes;
    if(f.v.away()||f.d.away()||f.f.l>0) {++boxes;return;}
    if(!dep)printf("FAIL z %.15g %.15g t %.15g %.15g fzz %.15g %.15g\n",z.l,z.r,t.l,t.r,f.f.l,f.f.r);
    require(dep>0,"double-zero test");
    if(z.width()>=t.width()){
        test({z.l,z.mid()},t,dep-1);
        test({z.mid(),z.r},t,dep-1);
    }else{
        test(z,{t.l,t.mid()},dep-1);
        test(z,{t.mid(),t.r},dep-1);
    }
}
int slabs=0;
void bracket(I z,int dep){
    if(F(z,2).v.l>0&&F(z,6).v.r<0){++slabs;return;}
    require(dep>0,"bracket test");
    bracket({z.l,z.mid()},dep-1);
    bracket({z.mid(),z.r},dep-1);
}
I rat(long long n,long long d){return I(double(n))/I(double(d));}
I ten(long long n){return rat(n,10000000000LL);}
I twelve(long long n){return rat(n,1000000000000LL);}
void signs(){
    I l=ten(3504445356LL),r=ten(3504445358LL);
    I a=twelve(2473362321195LL),b=twelve(2473362321197LL);
    I z(l.l,r.r),t(a.l,b.r);
    require(F(l,a).v.l>0&&F(l,b).v.r<0&&F(r,a).v.l>0&&F(r,b).v.r<0,"bracket at minimum");
    require(F(l,t).d.r<0&&F(r,t).d.l>0,"opposite derivatives");
    require((F(l,a).v+(z-l)*F(z,a).d).l>0,"minimum lower bound");
    require(C(l).l>ten(1206813425LL).r&&C(r).r<ten(1206813428LL).l,"minimum capacity");
    printf("PASS minimum .3504445356 < z < .3504445358, 2.473362321195 < t < 2.473362321197\n");
    printf("PASS minimum .1206813425 < C < .1206813428\n");

    I tc(twelve(2493753530376LL).l,twelve(2493753530377LL).r);
    require(F(0,twelve(2493753530376LL)).v.l>0&&F(0,twelve(2493753530377LL)).v.r<0,"slope root");
    require(F(0,tc).d.r<0,"slope derivative");
    auto edge=[](const char *name,I t,I l,I r,I a,I b,int sign){
        require((sign*F(l,t).v).r<0&&(sign*F(r,t).v).l>0,"crossing signs");
        require(C(l).l>a.r&&C(r).r<b.l,"crossing capacity");
        printf("PASS t %s, %.11f < C < %.11f, direction %+d\n",name,a.mid(),b.mid(),sign);
    };
    edge("2.48",rat(62,25),ten(1482182493LL),ten(1482182496LL),ten(530445163LL),ten(530445166LL),-1);
    edge("2.48",rat(62,25),ten(5573613926LL),ten(5573613929LL),ten(1843403990LL),ten(1843403994LL),1);
    edge("t_c",tc,ten(7152027397LL),ten(7152027400LL),ten(2292284635LL),ten(2292284638LL),1);
    auto el=[](long long n){return rat(n,100000000000LL);};
    edge("3",3,el(218115105242LL),el(218115105244LL),el(51404562607LL),el(51404562609LL),1);

    // Separation from the symmetric two-output transition (phase.tex, Section 1).
    I R0=1.75,T0=2.25,v=ex(-2*R0),x=(1-v)/(1+v),S2=(1-v)*(1-v)/(4*v*R0*R0);
    I w=ex(-2*T0*R0),BR=1/x-1/R0,BT=(1+w)/(1-w)-1/(T0*R0);
    I c=ln(2)-2*R0*v/(1+v)-ln(1+v);
    I d=BT-x+2*(1-x/R0)/(S2-1)*(T0*BT-BR)/(1+T0);
    require(c.l>rat(56,100).r&&d.l>rat(2,100).r,"symmetric separation");
    printf("PASS symmetric test c(tanh(7/4)) > .56, D(9/4,7/4) > .02\n");
    printf("PASS 2.493753530376 < t_c < 2.493753530377 and F_z(0,t_c) < 0\n");
}
int main(){
    signs();
    bracket({0,4},20);
    printf("PASS bracket 2 < t < 6 on %d z slabs\n",slabs);
    test({0,4},{2,6},40);
    printf("PASS %lld boxes, %lld total nodes\n",boxes,nodes);
}
