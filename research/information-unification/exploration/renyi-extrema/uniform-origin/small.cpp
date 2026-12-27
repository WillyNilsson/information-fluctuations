// Directed test of the small chart in ../uniform-continuum/small-formula.md.
#include "../uniform-binary/directed.hpp"
struct Wide {};
I reciprocal(I t){if(t.l<=0)throw Wide{}; return 1/t;}
I ex(I a) {
    auto one=[](double x,mpfr_rnd_t d){
        require(mpfr_set_d(R.a,x,MPFR_RNDN)==0,"import");
        mpfr_exp(R.v,R.a,d);
        return mpfr_get_d(R.v,d);
    };
    return {one(a.l,down),one(a.r,up)};
}
I absv(I a){return max(abs(a.l),abs(a.r));}
// Enclose a scalar as v + x*u1 + y*u2 + t*u3 with shared signed
// variables |ui|<=1. All four coefficients may be intervals.
// val(1/2) encloses the average of this expression and its v term.
struct S{
    I v,x,y,t;
    S(double f=0):v(f){}
    S(I f,I g=0,I h=0,I j=0):v(f),x(g),y(h),t(j){}
    I val(double a=1)const{
        double b=(absv(x)+absv(y)+absv(t)).r;
        return v+I(-b,b)*a;
    }
};
S operator+(S a,S b){return {a.v+b.v,a.x+b.x,a.y+b.y,a.t+b.t};}
S operator-(S a,S b){return {a.v-b.v,a.x-b.x,a.y-b.y,a.t-b.t};}
S operator-(S a){return {-a.v,-a.x,-a.y,-a.t};}
S operator*(S a,S b){
    I u=a.val(.5),v=b.val(.5);
    return {a.v*b.v,a.x*v+u*b.x,a.y*v+u*b.y,a.t*v+u*b.t};
}
S reciprocal(S a){
    I m=reciprocal(a.v), p=-m*reciprocal(a.val());
    return {m,p*a.x,p*a.y,p*a.t};
}
S ex(S a){
    I p=ex(a.val());
    return {ex(a.v),p*a.x,p*a.y,p*a.t};
}
// Value and derivatives in W, B and t, each enclosed as an S.
struct V {
    S v,x,y,t;
    V(double d=0):v(d),x(0),y(0),t(0){}
    V(I d):v(d),x(0),y(0),t(0){}
    V(S d,S a=0,S b=0,S c=0):v(d),x(a),y(b),t(c){}
};
V operator+(V a,V b){return {a.v+b.v,a.x+b.x,a.y+b.y,a.t+b.t};}
V operator-(V a,V b){return {a.v-b.v,a.x-b.x,a.y-b.y,a.t-b.t};}
V operator-(V a){return {-a.v,-a.x,-a.y,-a.t};}
V operator*(V a,V b){return {a.v*b.v,a.x*b.v+a.v*b.x,a.y*b.v+a.v*b.y,a.t*b.v+a.v*b.t};}
V inv(V u){S b=reciprocal(u.v),d=-b*b; return {b,d*u.x,d*u.y,d*u.t};}
V operator/(V a,V b){return a*inv(b);}
V expo(V a){S b=ex(a.v); return {b,b*a.x,b*a.y,b*a.t};}
V sq(V a){return a*a;}
V pad(V a){
    const I tail(-0x1p-58,0x1p-58);
    return {a.v+tail,a.x+tail,a.y+tail,a.t+tail};
}
// A pair is e +/- k*o. The current base means k^2.
struct P {
    V e,o;
    P(V v=0,V w=0):e(v),o(w){}
    P(I v):e(v),o(0){}
};
V base;
P operator+(P p,P q){return {p.e+q.e,p.o+q.o};}
P operator-(P p,P q){return {p.e-q.e,p.o-q.o};}
P operator-(P p){return {-p.e,-p.o};}
P operator*(P p,P q){return {p.e*q.e+base*p.o*q.o,p.e*q.o+p.o*q.e};}
P operator*(V a,P q){return {a*q.e,a*q.o};}
P rec(P p){V s=inv(p.e*p.e-base*p.o*p.o); return {p.e*s,-p.o*s};}
P pad(P a){return {pad(a.e),pad(a.o)};}
// For |base|, |partial base| <= 1, use the pair norm |e|+|o|.
// The degree choices are checked by check_tail below.
int order(P a){
    I q=absv(a.e.v.val())+absv(a.o.v.val());
    if(q.r>17 || (absv(a.e.x.val())+absv(a.o.x.val())).r>64 ||
       (absv(a.e.y.val())+absv(a.o.y.val())).r>64 ||
       (absv(a.e.t.val())+absv(a.o.t.val())).r>64)throw Wide{};
    return q.r<=1?10:q.r<=2?12:q.r<=4?13:q.r<=8?15:18;
}
I ccos[19],csin[19],caux[19];
void check_tail(int M,int n){
    // For j>=n+1 the ratio of successive majorants is at most
    // 2M/((2j+1)(2j+2)) < 1/2, decreasing in j.
    int j=n+1;
    require(4*M<(2*j+1)*(2*j+2),"tail ratio");
    I b=1;
    for(int k=1;k<=j;k++)b=b*M/((2*k)*(2*k-1));
    require((2*j*(1+I(64)/M)*b).r<0x1p-58,"Taylor tail");
}
void setup(){
    check_tail(1,10);check_tail(2,12);check_tail(4,13);
    check_tail(8,15);check_tail(17,18);
    ccos[0]=csin[0]=1;
    for(int k=1;k<=18;k++){
        ccos[k]=csin[k-1]/(2*k);
        csin[k]=ccos[k]/(2*k+1);
    }
    for(int k=0;k<=18;k++)caux[k]=csin[k]/(4*(2*k+3));
}
template<class T> T horner(T a,const I* v){
    int n=order(a);
    T f(v[n]);
    for(int j=n-1;j>=0;j--)f=T(v[j])+a*f;
    return pad(f);
}
P expair(P p){
    V q=base*sq(p.o),b=expo(p.e);
    return {b*horner(q,ccos),b*p.o*horner(q,csin)};
}
struct Answer{V D,E;};
Answer calc(I iw,I ib,I it){
    V w(S(iw.mid(),absv(iw-iw.mid())),1,0),b(S(ib.mid(),0,absv(ib-ib.mid())),0,1),
      t(S(it.mid(),0,0,absv(it-it.mid())),0,0,1),wb=w*b;
    // First pair with k=w*h: x=(w +/- h)^2, variables w,b below
    // store W=w^2 and B=h^2, not their square roots.
    base=wb;
    P x(w+b,2);
    P v1=horner(.25*x,csin), iv=rec(v1);
    P r=x*horner(.25*x,caux)*iv;
    P u=horner((.25*sq(1+t))*x,csin)*iv;
    P a=v1*expair(-r);
    V d=2*r.o;
    V vw=horner(w,csin),rw=4*w*horner(w,caux)/vw;
    V E=(a.e+b*a.o)*expo(rw)/vw;
    // Second pair with k=h. Its l holds 1 +/- h*d.
    base=b;
    P l(1,d),l2=l*l,q=(.25*w)*l2,qt=sq(t)*q;
    P bigL=horner(q,caux)*rec(horner(q,csin));
    // By the sinh addition identity there is no division by W.
    P bigP=(t/(1+t))*(t*horner(qt,caux)+horner(qt,csin)*bigL);
    P f=l2*bigP, g=l*bigL;
    V qb=.25*sq(t)*b, qd=qb*w*sq(d);
    V D=t*(horner(qb,ccos)*f.o-.5*t*horner(qb,csin)*f.e)
        +2*g.e*(horner(qd,ccos)*u.o-.5*t*d*horner(qd,csin)*u.e);
    return {D,E};
}
long long low=0,high=0,nodes=0;
double mxT=-1,miW=1,miB=1,miEW=1,mxEB=-1;
bool accept(Answer a,bool upper){
    double t=a.D.t.val().r;
    if(t>=0)return false;
    if(upper){
        ++high;
    }else{
        double w=a.D.x.val().l,b=a.D.y.val().l,ew=a.E.x.val().l,eb=a.E.y.val().r;
        if(w<=0||b<=0||ew<=0||eb>=0)return false;
        miW=min(miW,w);miB=min(miB,b);miEW=min(miEW,ew);mxEB=max(mxEB,eb);++low;
    }
    mxT=max(mxT,t);return true;
}
void verify(I w,I b,I t,int dep,bool upper){
    if(w.r<b.l)return;
    w.l=max(w.l,b.l); b.r=min(b.r,w.r);
    if(++nodes>20000)throw runtime_error("node limit");
    try{
        if(accept(calc(w,b,t),upper))return;
    }catch(Wide&){}
    require(dep>0,"bisection depth");
    I *h=&w;
    if(b.width()>w.width())h=&b;
    if(t.width()*3>h->width())h=&t;
    I old=*h;
    require(old.l<old.mid()&&old.mid()<old.r,"split");
    *h=I(old.l,old.mid());
    verify(w,b,t,dep-1,upper);
    *h=I(old.mid(),old.r);
    verify(w,b,t,dep-1,upper);
}
int main(){
    setup();
    require(fegetround()==FE_TONEAREST,"rounding mode");
    // E is independent of t, hence its gradient needs only the first range.
    I t=I(9)/5;
    I peak=calc(1,1,t).D.v.val();
    require(peak.r<0,"high t sign");
    verify({0,1},{0,1},{(I(5)/3).l,t.r},35,false);
    verify({0,1},{0,1},{t.l,3},35,true);
    require(miW>0x1p-13 && miB>0x1p-13 && miEW>0x1p-4 && mxEB< -0x1p-4 &&
            mxT< -0x1p-8 && peak.r< -0x1p-7,"numerical margins");
    printf("PASS Taylor tails and strict margins\n");
    printf("PASS nodes %lld low-order leaves %lld high-order leaves %lld\n",nodes,low,high);
    printf("Minimum certified lower bounds D_W %a D_B %a E_W %a\n",miW,miB,miEW);
    printf("Maximum certified upper bounds E_B %a D_t %a D(1,1,9/5) %a\n",mxEB,mxT,peak.r);
}
