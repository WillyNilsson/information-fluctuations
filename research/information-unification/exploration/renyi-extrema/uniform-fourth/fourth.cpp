// Certificate for the sign of the fixed-capacity fourth-moment derivative.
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
struct V {
    I v,x,y;
    V(double d):v(d),x(0),y(0){}
    V(I d,I a=0,I b=0):v(d),x(a),y(b){}
};
V operator+(V a,V b){return {a.v+b.v,a.x+b.x,a.y+b.y};}
V operator-(V a,V b){return {a.v-b.v,a.x-b.x,a.y-b.y};}
V operator-(V a){return {-a.v,-a.x,-a.y};}
V operator*(V a,V b){return {a.v*b.v,a.x*b.v+a.v*b.x,a.y*b.v+a.v*b.y};}
V inv(V u){I b=reciprocal(u.v),d=-b*b; return {b,d*u.x,d*u.y};}
V operator/(V a,V b){return a*inv(b);}
V expo(V a){I b=ex(a.v); return {b,b*a.x,b*a.y};}
struct Answer{V f;I cx,cy;};

// (r,z) variables for separated arguments. a(z) near zero is
// the reciprocal of sum z^i/(i+1)!, including the derivative tail.
V aa(V z){
    if(z.v.r>.625) return z/(expo(z)-1);
    require(z.v.l>=0,"argument sign");
    V p=1;
    for(int k=20;k>=1;k--)p=1+z*p/(k+1);
    I t(0,0x1p-62);
    p.v=p.v+t;p.x=p.x+t*z.x;p.y=p.y+t*z.y;
    return inv(p);
}
V smallg(V z,V a){return (1-expo(-z))*expo(-a);}
V hyp(V t){return .5+inv(expo(t)-1)-inv(t);}
V derivative(V m,V X,V Y,V A,V B){
    V K=(1+3*m*m)/4, d=X-Y;
    return (6+4*m*d+K*(X*X+Y*Y))*(A-B)-2*d
               -m*(d*d+X*Y)-(4*m+2*K*d)*(X*B+Y*A);
}
Answer direct(I ir,I iz){
    V r(ir,1,0),z(iz,0,1);
    V a=aa(r),b=aa(z),g=smallg(r,a),u=smallg(z,b);
    V m=(g-u)/(g+u);
    V fact=(g+u)/(1-expo(-r-z));
    V X=fact*(expo(b)-expo(a-z)),Y=fact*(expo(a)-expo(b-r));
    V A=hyp(r+a-b),B=hyp(z+b-a);
    V val=derivative(m,X,Y,A,B);
    V v=(g+u)/smallg(r+z,aa(r+z)); // e^C, with its derivatives
    return {val,v.x,v.y};
}

// Pairs denote E +/- sqrt(y) O, with independent variables (w,y).
// Used on y = B in [0,1/64] to avoid loss of the diagonal factor.
struct Pair{V e,o;};
V y(0.);
Pair operator+(Pair p,Pair q){return {p.e+q.e,p.o+q.o};}
Pair operator-(Pair p,Pair q){return {p.e-q.e,p.o-q.o};}
Pair operator-(Pair p){return {-p.e,-p.o};}
Pair operator*(Pair p,Pair q){return {p.e*q.e+y*p.o*q.o,p.e*q.o+p.o*q.e};}
Pair rec(Pair p){
    V s=inv(p.e*p.e-y*p.o*p.o);
    return {p.e*s,-p.o*s};
}
Pair expair(Pair p){
    V z=y*p.o*p.o;
    if(z.v.r>.5 || z.v.l<-.5)throw Wide{};
    V c=1,s=1;
    for(int k=12;k>=1;k--){
        c=1+z*c/((2*k)*(2*k-1));
        s=1+z*s/((2*k)*(2*k+1));
    }
    const I tail(-0x1p-76,0x1p-76);
    c.v=c.v+tail; c.x=c.x+tail*z.x;c.y=c.y+tail*z.y;
    s.v=s.v+tail; s.x=s.x+tail*z.x;s.y=s.y+tail*z.y;
    V b=expo(p.e);return {b*c,b*p.o*s};
}
Answer central(I iw,I iy){
    y=V(iy,0,1);
    V w(iw,1,0);
    Pair one{1,0},t{w,1},b=expair(-t),a=t*b*rec(one-b);
    Pair g=(one-b)*expair(-a);
    V mu=g.o/g.e;
    Pair rt=t+a-Pair{a.e,-a.o};
    Pair h=rec(expair(rt)-one)-rec(rt)+Pair{.5,0};
    V fact=(2*g.e)/(1-expo(-2*w));
    Pair E=expair(a);
    Pair F=(Pair{E.e,-E.o}-Pair{b.e,-b.o}*E)*Pair{fact,0};
    V K=(1+3*y*mu*mu)/4;
    V val=2*h.o*(6+8*y*mu*F.o+2*K*(F.e*F.e+y*F.o*F.o))-4*F.o
        -mu*(F.e*F.e+3*y*F.o*F.o)
        -8*(mu+K*F.o)*(F.e*h.e-y*F.o*h.o);
    V v=(2*g.e)/smallg(2*w,aa(2*w));
    return {val,v.x,v.y};
}

long long leaves=0, signs=0, sens=0;
void verify(I x,I z,bool center,int dep){
    if(!center && ((I(x.r)-z.l).r<.25 || (I(x.r)+z.r).r<.5))return;
    if(center && x.l>9.125)return;
    Answer a{V(0),0,0};

    try{
        a=center?central(x,z):direct(x,z);

        if(a.f.v.away()){++leaves;return;}
        I det=center?(a.f.y*a.cx-a.f.x*a.cy):(a.f.x*a.cy-a.f.y*a.cx);
        if(det.l>0 && (!center || z.l>0 || a.f.x.l>0)){++signs;return;}
        const V& b=a.f;
        I s=(center?central(x.mid(),z.mid()):direct(x.mid(),z.mid())).f.v;
        if((s+(x-x.mid())*b.x+(z-z.mid())*b.y).away()){++sens;return;}
    }catch(Wide&){}
    if(dep<=0){
        fprintf(stderr,"unresolved center=%d, x=[%.17g %.17g], y=[%.17g %.17g]  F %.15g %.15g\n",
            center,x.l,x.r,z.l,z.r,a.f.v.l,a.f.v.r);
        throw runtime_error("depth");
    }
    const double ratio=center?3.:1.;
    if(x.width()>ratio*z.width()){
        verify({x.l,x.mid()},z,center,dep-1);
        verify({x.mid(),x.r},z,center,dep-1);
    }else{
        verify(x,{z.l,z.mid()},center,dep-1);
        verify(x,{z.mid(),z.r},center,dep-1);
    }
}
// At t=1/r use the smooth extensions of exp(-1/t) and exp(-1/t)/t.
// E_k=t^(-k) exp(-1/t) is increasing here for 0 <= k <= 3.
I ek(double t,int k){
    if(t==0)return 0;
    I r=1/I(t), v=ex(-r);
    while(k-->0) v=v*r;
    return v;
}
Answer edge(I it,I iz){
    auto bound=[&](int k){return I(ek(it.l,k).l,ek(it.r,k).r);};
    V t(it,1,0),z(iz,0,1),e(bound(0),bound(2),0),u(bound(1),bound(3)-bound(2),0);
    V a=u/(1-e), b=aa(z), g=(1-e)*expo(-a), h=smallg(z,b);
    V m=(g-h)/(g+h), ez=expo(-z), k=1-e*ez, f=(g+h)/k;
    V X=f*(expo(b)-ez*expo(a)),Y=f*(expo(a)-e*expo(b));
    V erho=e*expo(b-a);
    V A=.5+erho/(1-erho)-t/(1+t*(a-b)),B=hyp(z+b-a);
    V v=f*expo((u+e*z)*ez/k);
    return {derivative(m,X,Y,A,B),v.x,v.y};
}

long long edgezeros=0;
void tail(I t,I z,int d){
    if(d==0) throw runtime_error("tail");
    try{
        Answer b=edge(t,z);
        if(b.f.v.away()){++leaves;return;}
        if((b.f.x*b.cy-b.f.y*b.cx).r<0 && (t.l>0||b.f.y.l>0)){
            ++signs; if(t.l==0)++edgezeros; return;
        }
        I s=edge(t.mid(),z.mid()).f.v;
        if((s+(t-t.mid())*b.f.x+(z-z.mid())*b.f.y).away()){++sens;return;}
    }catch(Wide&){}
    if(42*t.width()>z.width()){
         tail({t.l,t.mid()},z,d-1);tail({t.mid(),t.r},z,d-1);
    } else{
         tail(t,{z.l,z.mid()},d-1);tail(t,{z.mid(),z.r},d-1);
    }
}
void show(const char* label){
    printf("PASS %s direct %lld centered %lld determinant %lld\n",label,leaves,sens,signs);
    fflush(stdout); leaves=signs=sens=0;
}
void critical(){
    I lo=I(506309771975LL)/100000000000LL;
    I hi=I(506309771978LL)/100000000000LL;
    require(central(lo,0).f.v.r<0 && central(hi,0).f.v.l>0,"diagonal enclosure");
    auto cap=[](I w){return ln(2*smallg(w,aa(w)).v/smallg(2*w,aa(2*w)).v);};
    require((cap(lo)-I(65501369286LL)/100000000000LL).l>0,"C upper lower endpoint");
    require((cap(hi)-I(65501369288LL)/100000000000LL).r<0,"C upper upper endpoint");
    printf("PASS 5.06309771975 < w_s < 5.06309771978, 0.65501369286 < C_s < 0.65501369288\n");
    I l=I(218115105242LL)/100000000000LL;
    I r=I(218115105244LL)/100000000000LL;
    require(edge(0,l).f.v.r<0 && edge(0,r).f.v.l>0,"zero entry transition");
    auto cz=[](I z){return ln(1+smallg(z,aa(z)).v);};
    require((cz(l)-I(51404562607LL)/100000000000LL).l>0,"C zero lower endpoint");
    require((cz(r)-I(51404562609LL)/100000000000LL).r<0,"C zero upper endpoint");
    printf("PASS 2.18115105242 < z_0 < 2.18115105244, 0.51404562607 < C_0 < 0.51404562609\n");
}
int main(int argc,char **argv){
#ifdef FULL_MPFR
    puts("Arithmetic FULL_MPFR");
#else
    puts("Arithmetic quick mode");
#endif
    critical();
    int mode=argc>1?atoi(argv[1]):0;
    require(mode>=0 && mode<=3,"invalid mode");
    if(!mode||mode==1){
        for(int i=0;i<36;i++)tail({0,(I(1)/14).r},{i*.25,(i+1)*.25},42);
        printf("PASS %lld derivative boxes meeting t=0\n",edgezeros);
        show("infinite strip");
    }
    if(!mode||mode==2){
        for(int i=1;i<=36;i++){
            verify({i*.25,(i+1)*.25},{0,1./64},true,54);
            show("diagonal");
        }
    }
    if(!mode||mode==3){
        for(int i=0;i<14;i++){
            for(int j=0;j<=min(i,8);j++)
                verify({double(i),double(i+1)},{double(j),double(j+1)},false,60);
            show("separated");
        }
    }
}
