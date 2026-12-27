// Scalar certificate for every high with 2<s<6 except the least price.
// All proof arithmetic is directed. Native iterations propose low roots.
#define main previous_main
#include "../support-check.cpp"
#undef main
#include <map>
#include <vector>
#include <utility>

I b,cap,beta,Rbar;
struct Line{I a,j;};
vector<Line> lines;
void audit(){
    double knots[]={1.0625,1.125,1.1875,1.25,1.375,1.5,1.625,1.875,2.5,3.75,6.25,8.75,16};
    const I nu=I(16)/100;
    for(double z: {4.,5.,6.,7.,8.,9.,10.,11.,12.,13.,14.,16.,18.,20.,22.,24.,27.,30.,35.,40.,50.,60.}){
        double intercept=(z*nu).l;
        for(double r:knots){
            I g=r==1.0625?I(0):r==16?nu:nu*square(1-1/I(r));
            intercept=min(intercept,(1/I(r)+z*g).l);
        }
        lines.push_back({beta*intercept,beta*z/b});
    }
}
I deficit(double l,double t){
    if(t==0)return 1;
    if(t>=2)return 1-low(l,t);
    double q=-(l+2)/t;
    for(int i=0;i<22;i++)q-=(2*(exp(q)-1)-t*q-l)/(2*exp(q)-t);
    double v=exp(q);
    for(double d=0x1p-43;d<.1;d*=8){
        double r=v*(1+d),u=v*(1-d);
        auto val=[&](I x){return 2*(x-1)-t*ln(x)-l;};
        if(!(r>0&&r<1))break;
        if(val(r).r<0 && (u<=0 || val(u).l>0))
            return 1-I(max(0.,u),r);
    }
    if((2*(I(0x1p-40)-1)-t*ln(0x1p-40)-l).r<0)return I(1-0x1p-40,1);
    throw runtime_error("deficit");
}
struct Env{double w,z,ew,ez;};
map<pair<double,double>,Env> cache;
double zcap(double l){
    if(l>=.72)return 1;
    double a=0,b=1;
    for(int i=0;i<36;i++){
        double m=(a+b)*.5;
        auto ff=[](double t){return t*log(t)-t+1;};
        if(ff(1-m)<ff(1+m+l))a=m;else b=m;
    }
    for(double d=1e-10;d<.01;d*=10){
        double z=b+d;
        if(z<1&&ph(1-I(z)).l>ph(1+I(z)+l).r)return z;
    }
    return 1;
}
Env envelope(I l){
    auto key=make_pair(l.l,l.r);auto it=cache.find(key);
    if(it!=cache.end())return it->second;
    I Z=deficit(l.r,2),W=l.r-square(Z);
    double ew=0,ez=0;
    if(l.l>5)return cache[key]={W.r,Z.r,(I(32)/100).r,1};
    I zlo=deficit(l.l,2);
    double minS=0;
    double z=zcap(l.r);
    if(z<1)minS=((l.l+2*I(z))/(-ln(1-I(z)))).l;
    
    for(int n=l.r>=.718?-512:0;n<256;n++){
        double m=n<0?64.:128.,t=n/m,u=(n+1)/m;
        if(u<minS)continue;
        I p=t>=0?(72+130*I(u))/(615+16*I(u)):(72+10*I(u))/(615-104*I(u));if(u<2)p=I(min(p.r,(I(32)/100/(2-I(u))).r));
        I z=deficit(l.r,max(0.,t)),w=l.r+(2-I(t))*z-square(z);
        ew=max(ew,(p*(w-W)).r);ez=max(ez,(p*(z-zlo)).r);
    }
    return cache[key]={W.r,Z.r,ew,ez};
}
double margin=100;
long long visits=0,leaves=0;
bool bound(I h,I l){
    if((h.l>1.72 ? (I(h.r)-1).r : (square(h.r)/3).r)<l.l)return true;
    double m1=min(4.,(multiplier(1+I(h.r),l.l)-2).r);
    double m0=max(0.,(multiplier(1+I(h.l),l.r)-2).l);
    if(m1<=0||m0>m1)return true;
    I u=low(l.l,(2+I(m1)).r);
    I X=1+I(h.l)-u;
    double D=max((X*(1+I(h.l)+low(l.r,(2+I(m0)).l)-2-m1)).l,
                 (X*X*X/(3*(1+I(h.r)+u))).l);
    I A=1+I(h.l)+low(l.r,(2+I(m0)).l)-2-m1;
    double zub=zcap(l.r);
    if(l.r<.718){
        I B0=1+I(l.r);
        if(zub<1)B0=I(l.r)/zub+2-zub-(I(l.r)+2*zub)/(-ln(1-I(zub)));
        if(A.l>B0.r)return true;
    }
    Env E=envelope(l);
    I ZZ=I(zub);
    I W0=I(l.l)-square(deficit(l.l,2));
    I Wi=I(l.r)-m0*deficit(l.r,(2+I(m0)).r)-square(deficit(l.r,(2+I(m0)).r));
    double D2=(I(D)-Wi+W0*(1-I(m1)/Rbar)).l;
    double X2=(I(h.l)+deficit(l.l,2)*(1-I(m1)/Rbar)).l;
    // m+min(.235,.16/m) increases. Use the adverse endpoint.
    I a=I(m1)+min((I(235)/1000).r,(I(16)/100/m1).r),j=1-I(m1)/b;
    auto check=[&](auto&& self,double left,double right,int depth)->bool{
        for(auto line:lines){
            I i=line.a,k=line.j;
            auto fits=[&](I v,I f,I e,double den){
                I p=(1-i)*v+i*f+e,q=k*(v-f);
                if(q.l<=0)return false;
                // Upper bound (a-jG)(p+qG) on this interval.
                I t=(a*q-p*j)/(2*j*q);
                double y=max(left,min(right,t.mid()));
                I top=(a-I(y)*j)*(p+I(y)*q);
                if(t.r>left&&t.l<right)top=top+square(t-y)*j*q;
                double slack=(cap-top/den).l;
                if(slack>0){margin=min(margin,slack);return true;}
                return false;
            };
            if(fits(E.w,square(l.r)/(2*Rbar),E.ew,max(D2,D)))return true;
            if(fits(ZZ,0,I(l.r)/Rbar,(I(h.l)+ZZ*(1-I(m1)/Rbar)).l))return true;
            if(l.r<=1.5&&fits(E.z,I(l.r)/Rbar,E.ez,max(X2,X.l)))return true;
        }
        if(depth>=9)return false;
        double mid=(left+right)*.5;
        return self(self,left,mid,depth+1)&&self(self,mid,right,depth+1);
    };
    return check(check,0,5,0);
}
void step(I h,I l,int n=0){
    ++visits;
    if(bound(h,l)){++leaves;return;}
    if(n>=50){printf("failure h %.12g %.12g price %.12g %.12g\n",h.l,h.r,l.l,l.r);throw runtime_error("depth");}
    if((h.r-h.l)/h.l> .6*(l.r-l.l)/l.l){
        step({h.l,h.mid()},l,n+1);step({h.mid(),h.r},l,n+1);
    }else{
        step(h,{l.l,l.mid()},n+1);step(h,{l.mid(),l.r},n+1);
    }
}

void run(I lower,I floor,I X0,int ceiling){
 b=lower;beta=floor;Rbar=I(17)/16*X0;cap=I(ceiling)/1000;
 lines.clear();margin=1;leaves=0;
 audit();
 double knots[]={0x1p-18,.01,.0625,.125,.25,.375,.5,.75,1,1.5,2,4,8,16,32};
 for(int i=1;i<15;i++){
    step({.03125,31},{knots[i-1],knots[i]});

 }
 printf("cap %d/1000: %lld leaves, margin %.9g\n",ceiling,leaves,margin);
}
int main(){
 setbuf(stdout,nullptr);
 run(I(388)/10,I(792)/1000,I(489)/10,166);
 run(I(432)/10,I(805)/1000,I(536)/10,161);
 run(I(505)/10,I(824)/1000,I(612)/10,155);
}
