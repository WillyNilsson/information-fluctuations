// Quartic sign on the two-output critical order curve. See quartic-sign.md.
// All proof arithmetic uses outward-rounded MPFR via directed.hpp.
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

I root_test(I r, I t){
    I s=ex(-2*r),x=(1-s)/(1+s),S2=(1-s)*(1-s)/(4*s*r*r);
    I q=ex(-2*t*r),br=1/x-1/r,btr=(1+q)/(1-q)-1/(t*r);
    return btr-x+2*(1-x/r)/(S2-1)*(t*btr-br)/(1+t);
}
I root(double r){
    static map<double,I> cache;
    if(cache.count(r))return cache.at(r);
    double l=1.625,h=4096;
    require(root_test(r,l).r<0&&root_test(r,h).l>0,"root bracket");
    for(int i=0;i<28;i++){
        double m=(l+h)/2;
        I d=root_test(r,m);
        if(d.r<0)l=m;
        else if(d.l>0)h=m;
        else break;
    }
    return cache[r]=I(l,h);
}


// Series at r=0 through degree 144. Eight guard coefficients allow division by r.
constexpr int degree=152;
struct V {
    array<I,degree+1> x{};
    V()=default;
    V(I c){x[0]=c;}
    V(double c){x[0]=c;}
};
V operator+(const V& a,const V& b){
    V c;for(int k=0;k<=degree;k++)c.x[k]=a.x[k]+b.x[k];return c;
}
V operator-(const V& a,const V& b){
    V c;for(int k=0;k<=degree;k++)c.x[k]=a.x[k]-b.x[k];return c;
}
V operator-(const V& a){return V()-a;}
V operator*(const V& a,const V& b){
    V c;
    for(int k=0;k<=degree;k++)for(int j=0;j<=k;j++){
        I u=a.x[j],v=b.x[k-j];
        if((u.l==0&&u.r==0)||(v.l==0&&v.r==0))continue;
        c.x[k]=c.x[k]+u*v;
    }
    return c;
}
V operator*(I k,const V& a){
    V c;for(int i=0;i<=degree;i++)c.x[i]=k*a.x[i];return c;
}
V operator/(const V& a,const V& b){
    V c;
    for(int k=0;k<=degree;k++){
        I p=a.x[k];
        for(int i=1;i<=k;i++)p=p-b.x[i]*c.x[k-i];
        c.x[k]=p/b.x[0];
    }
    return c;
}
V divr(const V& a){
    require(!a.x[0].away(),"removable series value");
    V c;for(int k=0;k<degree;k++)c.x[k]=a.x[k+1];return c;
}
V expser(I k){
    V c(1);for(int j=1;j<=degree;j++)c.x[j]=c.x[j-1]*k/j;return c;
}
struct Jets{
  V g,h,j,k,p1,p3;
  Jets(){
    V hcos=I(.5)*(expser(1)+expser(-1)),hsin=I(.5)*(expser(1)-expser(-1));
    V u=I(.5)*(V(1)+expser(-2)),x=hsin/hcos,U=hcos*hcos;
    g=divr(x);
    h=-divr(I(.5)*g*g*U-g+V(.5));
    j=divr(g*h*U+x*g*g*g*U*U/V(3)-h-x/V(3));
    k=-divr(I(.5)*(h*h-I(2)*g*j)*U+x*g*g*h*U*U
      +(V(1)+I(3)*x*x)*g*g*g*g*U*U*U/V(12)+j-g/V(3)+V(.25));
    p1=divr(g-V(1))/g;
    p3=divr(-j-p1*h)/g;
    g=-g*u;h=h*u;j=j*u;k=k*u;
  }
};
// Extract degree 4 in m, subtracting degree 2 when requested.
template<class V> V coeff(I t,V a,V b,V c,V d,V p1,V p3,bool subtract){
    I T=1+t;
    V y1=T*a;
    V y2=T*(b+(t/2)*a*a);
    V y3=T*(c+t*a*b+(t*(t-1)/6)*a*a*a);
    V y4=T*(d+t*a*c+(t/2)*b*b+(t*(t-1)/2)*a*a*b
               +(t*(t-1)*(t-2)/24)*a*a*a*a);
    I f1=t,f2=t*T/2,f3=t*T*(t+2)/6,f4=t*T*(t+2)*(t+3)/24;
    V h1=y1+f1;
    V h3=y3+f1*y2+f2*y1+f3;
    V h4=y4+f1*y3+f2*y2+f3*y1+f4;
    V v=h4+p1*h3+p3*h1;
    if(subtract)v=v-(y2+f1*y1+f2+p1*h1);
    return v;
}

int counts=0;
void direct(double l,double h,int depth){
    I r(l,h),t(root(l).l,root(h).r);
    I s=ex(-2*r),x=(1-s)/(1+s),g=x/r,e=1-g,U=(1+s)*(1+s)/(4*s);
    I a=-(g*g*U/2-g+0.5)/r;
    I b=(g*a*U+x*g*g*g*U*U/3-a-x/3)/r;
    I c=-((a*a-2*g*b)*U/2 + x*g*g*a*U*U
      +(1+3*x*x)*g*g*g*g*U*U*U/12 + b-g/3+0.25)/r;
    I p1=-e/x,p3=(-b-p1*a)/x;
    auto half=[&](I z,I sign){
       return coeff(t,-g*z,sign*a*z,b*z,sign*c*z,sign*p1,sign*p3,false);
    };
    I v=half((1+s)/2,1)+ex(-2*(t+1)*r)*half((1+s)/(2*s),-1);
    if(v.r<0){++counts;return;}
    if(!depth)printf("FAIL r %.12g..%.12g t %.12g..%.12g Q %.12g..%.12g\n",l,h,t.l,t.r,v.l,v.r);
    require(depth>0,"direct quartic subdivision");
    double m=(l+h)/2;
    direct(l,m,depth-1);direct(m,h,depth-1);
}

// Polynomial in t of degree at most four, expanded at t = 7/4.
struct Poly{
    V p[5];
    Poly(){
        Jets a;
        auto at=[&](I z){return coeff(z,a.g,a.h,a.j,a.k,a.p1,a.p3,true);};
        V L=at(-.25),l=at(.75),c=at(1.75),h=at(2.75),H=at(3.75);
        p[0]=c;p[1]=(I(8)*(h-l)-(H-L))/V(12);
        p[2]=(I(16)*(h+l)-(H+L)-I(30)*c)/V(24);
        p[3]=(H-L-I(2)*(h-l))/V(12);
        p[4]=(H+L-I(4)*(h+l)+I(6)*c)/V(24);
    }
    V eval(I t)const{
        V y=p[4];
        for(int i=3;i>=0;i--)y=(t-1.75)*y+p[i];
        return expser(t+1)*y;
    }
};
long long tboxes=0,rboxes=0;
bool serbox(const V& p,I r2,int depth){
    I a=0;
    for(int i=144;i>=6;i-=2)a=a*r2+p.x[i];
    if(a.r<-0x1p-28){++rboxes;return true;}
    if(!depth)return false;
    return serbox(p,I(r2.l,r2.mid()),depth-1)&&serbox(p,I(r2.mid(),r2.r),depth-1);
}
void series(I t,int depth){
    static const Poly poly;
    V p=poly.eval(t);
    auto n=rboxes;
    if(serbox(p,{0,.5625},8)){++tboxes;return;}
    rboxes=n;
    if(!depth)printf("FAIL series %.12g..%.12g\n",t.l,t.r);
    require(depth>0,"series subdivision");
    series({t.l,t.mid()},depth-1);
    series({t.mid(),t.r},depth-1);
}

// Compare the local and uniform-prior threshold orders.
I capacity(I r){
    I s=ex(-2*r);
    return ln(2)-2*r*s/(1+s)-ln(1+s);
}
I uniform_test(I r,I t){
    I s=ex(-2*r),z=s/(1+s),E=ex(-2*r*t);
    return capacity(r)*(1+t)*(1-E)/(2*r)-(1-z)-z*E+ex(-t*ln(2*(1-z)));
}
void meeting(){
    require(root_test(2,3).l>0,"below 2");
    auto sep=[](I l,I h,I t){
        require(root_test(h,t).l>0&&uniform_test(l,t).r<0,"separation");
    };
    sep(2,3,4.5);sep(3,3.5,6);sep(3.5,3.75,8);sep(3.75,4,9.5);
    require(root_test(4,8).r<0,"large order cutoff");
    I l=I(41812861047LL)/10000000000LL;
    I h=I(41812861048LL)/10000000000LL;
    I a=I(110944213004LL)/10000000000LL;
    I b=I(110944213010LL)/10000000000LL;
    sep(l,l,a);
    require(root_test(h,b).r<0&&uniform_test(h,b).l>0,"crossing");
    require(capacity(l).l>(I(6909620355750LL)/10000000000000LL).r&&
            capacity(h).r<(I(6909620355756LL)/10000000000000LL).l,"meeting capacity");
    printf("PASS meeting 4.1812861047 < r < 4.1812861048, 11.0944213004 < t < 11.0944213010\n");
    printf("PASS meeting .6909620355750 < C < .6909620355756\n");
}

int main(){
    meeting();
    require(root(.75).r<1.75,"small order cutoff");
    series({1.625,1.75},16);
    printf("PASS series %lld order slabs, %lld total boxes\n",tboxes,rboxes);fflush(stdout);
    direct(.75,1,28);direct(1,2,28); direct(2,4,28); direct(4,8,28);
    printf("PASS direct %d boxes\n",counts);
}
