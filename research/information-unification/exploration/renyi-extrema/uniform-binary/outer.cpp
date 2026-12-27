// Certificate for the tilted inequality at order 8/3.
#include "directed.hpp"
#include <map>
#include <array>
namespace {
const I t=I(5)/3, alpha=1+t;
const I local=I(4)/15;
I span(I a,I b){a.hull(b);return a;}
I square(I x){return x*x;}
double sizeOf(I x){return max(abs(x.l),abs(x.r));}
I root3(I x){
    auto f=[](double z,mpfr_rnd_t d){
        require(mpfr_set_d(R.a,z,MPFR_RNDN)==0,"import");
        mpfr_cbrt(R.v,R.a,d);
        return mpfr_get_d(R.v,d);
    };
    return {f(x.l,down),f(x.r,up)};
}
I powT(I x){return x*square(root3(x));}
I xln(I z) { return z.l==0&&z.r==0 ? I(0):z*ln(z); }

struct Sym {
    I v, u, c, f, h, beta, c1, f1, h1, c2, f2;
    I pos, neg, lp, ln_, pt, nt, pa, na;
    explicit Sym(double z):v(z) {
        u=v*v;
        pos=1+v; neg=z==1?I(0):1-v;
        lp=xln(pos); ln_=xln(neg);
        pt=powT(pos);nt=powT(neg);pa=pos*pt;na=neg*nt;
        c=(lp+ln_)/2;
        f=(pa+na-2)/(2*t*alpha);
        if(z==0){
            c=f=0; beta=h=1; c1=f1=I(.5); h1=I(20)/27;
            c2=I(1)/6; f2=-I(1)/54;
            return;
        }
        h=((pa-na)/(2*alpha)-t*(lp-ln_-2*v))/v;
        f1=(pt-nt)/(4*t*v);
        if(z==1){beta=0;return;}
        c1=(ln(pos)-ln(neg))/(4*v);
        beta=f1/c1;
        h1=((pt+nt)/2-t*(ln(pos)+ln(neg))-h)/(2*u);
        c2=(1/(1-u)-2*c1)/(4*u);
        f2=((square(root3(pos))+square(root3(neg)))/2-2*f1)/(4*u);
    }
};
const Sym& sym(double v){
    static map<double,Sym> table;
    return table.try_emplace(v,v).first->second;
}

// Increasing functions on [-.27,.27] used in the coefficient of m^2.
struct Aux {
    I d,dp,q,qp;
    explicit Aux(double arg){
        if(!arg){d=0;dp=.5;q=.25;qp=(t+2)/12;return;}
        I v=arg, a=1-v, delta=-ln(a)/v;
        d=(delta-1)/a; dp=((1/a-delta)/v+d)/a;
        auto y=1/powT(a);
        q=(y-1-t*v)/(2*t*alpha*v*v);
        qp=((y/a-1)/(2*alpha*v)-2*q)/v;
    }
};
struct Input {
    I m, l,n,dl,dn;
    Aux p,h;
    explicit Input(double z):m(z),p(z),h(-z) {
        if(z==0){l=-.5;n=dl=0;dn=I(1)/3;return;}
        I den=1-square(m);
        l=-ln(den)/(2*square(m))-1;
        n=((ln(1+m)-ln(1-m))/2-m)/square(m);
        dl=(1/den-2*(l+1))/m;
        dn=((1/den-1)/m-2*n)/m;
    }
};
const Input& input(double v){
    static map<double,Input> table;
    return table.try_emplace(v,v).first->second;
}
struct Range {
    I m,d,dp,q,qp,l,n,dl,dn;
    Range(const Input& a,const Input& b,int sign) {
        m=span(a.m,b.m);l=span(a.l,b.l);n=span(a.n,b.n);
        dl=span(a.dl,b.dl);dn=span(a.dn,b.dn);
        auto &aa=sign==1?a.p:a.h; auto &bb=sign==1?b.p:b.h;
        d=span(aa.d,bb.d); dp=span(aa.dp,bb.dp);
        q=span(aa.q,bb.q); qp=span(aa.qp,bb.qp);
    }
};
I evalU(const Sym& S,const Sym& x,const Input& M,int e) {
    I s=e*S.v;
    auto &a=e==1?M.p:M.h, &b=e==1?M.h:M.p;
    return x.h+x.beta*(M.l+M.n*s)
           +t*(S.lp/(1-e*M.m)+S.ln_/(1+e*M.m)+S.pos*a.d+S.neg*b.d)
           -S.pa*a.q-S.na*b.q;
}
// e is the sign of s, A the interval for |s|.  U increases with x.
double lowerU(I A,I M,int e,const Sym& x){
    auto &L=sym(A.l), &H=sym(A.r);
    Range a(input(M.l),input(M.r),e),b(input(M.l),input(M.r),-e);
    I s=e*A, plus=span(L.pos,H.pos),minus=span(L.neg,H.neg);
    I pl=span(L.lp,H.lp),ml=span(L.ln_,H.ln_);
    if(minus.l<=.37 && minus.r>=.36)ml.hull(-.37);
    I pa=span(L.pa,H.pa),na=span(L.na,H.na);
    I rp=1/(1-e*M),rn=1/(1+e*M);
    I mm=evalU(sym(A.mid()),x,input(M.mid()),e);
    I basic=x.h+x.beta*(a.l+a.n*s)+t*(pl*rp+ml*rn+plus*a.d+minus*b.d)-pa*a.q-na*b.q;
    if(A.r==1)return basic.l;
    I dm=x.beta*(a.dl+a.dn*s)
           +t*e*(pl*square(rp)-ml*square(rn)+plus*a.dp-minus*b.dp)
           -e*(pa*a.qp-na*b.qp);
    I da=x.beta*e*a.n+t*((1+ln(plus))*rp-(1+ln(minus))*rn+a.d-b.d)
           -alpha*(span(L.pt,H.pt)*a.q-span(L.nt,H.nt)*b.q);
    I taylor=mm+(M-M.mid())*dm+(A-A.mid())*da;
    return max(basic.l,taylor.l);
}
double first(double a,double b) {
    if(a==b){require(a<1,"infinite derivative");return sym(a).h1.r;}
    auto &A=sym(a), &B=sym(b);
    return ((A.h-B.h)/(A.u-B.u)).r;
}
double second(I b,double a,double x){
    auto &S=sym(min(a,x));
    auto lo=((b*S.c2-S.f2)/2).l;
    if(a!=x) {
        auto &A=sym(a), &X=sym(x);
        auto d=A.u-X.u;
        I w=(b*(A.c-X.c-X.c1*d)-(A.f-X.f-X.f1*d))/square(d);
        lo=max(lo,w.l);
    }
    return max(lo,(b/12+I(1)/108).l);
}
struct Box {I A,X,M; int e;};
long long leaves[8]={};
long long testCount=0;
int maxdepth=0;

int test(Box B){
    auto [A,X,M,e]=B;
    I s=e*A;
    if(X.r<=local.l && sizeOf(s+M)<=local.l) return 1;
    auto &L=sym(X.l), &H=sym(X.r);
    double u=lowerU(A,M,e,L);
    // Raw inequality on the rectangle. J is smallest at nearest endpoints.
    double floor=0;
    if(X.r<A.l || A.r<X.l){
        auto &V=X.r<A.l?H:L;
        auto &W=sym(X.r<A.l?A.l:A.r);
        I J=V.f-W.f+V.beta*(W.c-V.c);
        floor=max(floor,J.l);
    }
    I ht=span(L.h,H.h)-span(sym(A.l).h,sym(A.r).h);
    if((floor+M*(s*ht+M*u)).l>0)return 2;
    if(A.l>=.99609375&&X.l>=.99609375){
        if((4*I(1.625)*u-square(2*t)).l>0)return 3;
    }
    if(A.r==1&&X.r==1)return 0;
    I a=second(H.beta,A.l,X.l);
    I b=first(A.r,X.r);
    require(a.l>0&&b.l>0,"curvature");
    I l=-b*A.r;
    I D=e*(X*X-A*A);
    if((4*a*u-square(l)).l>0)return 4;
    if(D.l>=0){
        I d=I(D.l)/M.r;
        if((d*(a*d)+u).l>0)return 5;
    }
    if(D.r<0){
        I d=I(-D.r)/M.r;
        if((2*a*d+l).l>=0&&(d*(a*d+l)+u).l>0)return 6;
    }
    if(M.l>0&&D.l<0){
        I d=I(-D.l)/M.l;
        if((2*a*d+l).r<=0&&(d*(a*d+l)+u).l>0)return 7;
    }
    return 0;
}
void solve(Box B,int depth){
    maxdepth=max(maxdepth,depth);
    ++testCount;
    int how=test(B);
    if(how){++leaves[how];return;}
    if(depth>65||testCount>25000000){
        printf("Failure e=%d A=[%.14g,%.14g] x=[%.14g,%.14g] m=[%.14g,%.14g] depth=%d testCount=%lld\n",
              B.e,B.A.l,B.A.r,B.X.l,B.X.r,B.M.l,B.M.r,depth,testCount);
        fflush(stdout);
        throw runtime_error("unresolved");
    }
    I Box::* axis=&Box::A;
    if(B.X.width()>B.A.width())axis=&Box::X;
    if(B.M.width()*1.5>(B.*axis).width())axis=&Box::M;
    auto C=B;
    (B.*axis).r=(C.*axis).l=(B.*axis).mid();
    solve(B,depth+1);
    solve(C,depth+1);
}
}
int main(){
    require(fegetround()==FE_TONEAREST,"rounding");
    for(int e:{1,-1}){
        solve({I(0,1),I(0,1),I(0,.265625),e},0);
        printf("Through sign %d, %lld tests and depth %d\n",e,testCount,maxdepth);
        fflush(stdout);
    }
    for(int i=1;i<=7;++i)printf("Leaf type %d: %lld\n",i,leaves[i]);
    puts("PASS tilted inequality");
}

