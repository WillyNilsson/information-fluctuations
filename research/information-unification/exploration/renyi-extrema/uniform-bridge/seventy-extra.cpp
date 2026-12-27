// Scalar certificate for every high with 2<s<5.34 except the least price.
// All proof arithmetic is directed. Native iterations propose low roots.
#include "interval.hpp"
I ph(I x){return x*ln(x)-x+1;}
// Enclose the root in (0,1) of 2(u-1)-s log u = lambda.
// Native computations propose endpoints. Each residual sign is verified.
I low0(double lambda,double s){
    require(lambda>0&&s>=2,"low parameters");
    double z=-(lambda+2)/s;
    for(int n=0;n<18;n++){
        double e=exp(z);
        z-=(2*(e-1)-s*z-lambda)/(2*e-s);
    }
    double v=exp(z);
    for(double d=0x1p-44;d<.5;d*=8){
        double l=v*(1-d),r=v*(1+d);
        if(!(l>0&&l<r&&r<1))continue;
        auto residual=[&](I x){return 2*(x-1)-s*ln(x)-lambda;};
        if(residual(l).l>0&&residual(r).r<0)return {l,r};
    }
    throw runtime_error("unverified low root");
}
I multiplier(I H,I lambda){return (2*(H-1)-lambda)/ln(H);}

I square(I x){return x*x;}
I b,cap,beta,Rbar,pre,scale;
struct Line{I a,j,R;};
vector<Line> lines;
void audit(){
    double knots[]={1.0625,1.125,1.1875,1.25,1.375,1.5,1.625,1.875,2.25,2.5,3.75,6.25,8.75,16};
    int gs[]={0,1728,3490,5600,14802,23209,30825,46518,62621,72746,102178,134064,149053,215332};
    const I nu=scale*I(gs[13])/1000000;
    for(double z: {7.,8.,12.,16.,6.,10.,20.,25.,5.,4.,11.,6.5,7.5,5.25,5.5,5.75,6.25,6.75}){
        double intercept=(z*nu).l;
        for(int i=0;i<14;i++){
            double r=knots[i];
            I g=scale*I(gs[i])/1000000;
            intercept=min(intercept,(1/I(r)+z*g).l);
        }
        lines.push_back({beta*intercept,beta*z/b,Rbar*16/(17*I(intercept))});
    }
}
I deficit(double l,double t){
    if(t==0)return 1;
    if(t>=2)return 1-low0(l,t);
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
constexpr double slopes[]={0.,.375,.5,.75,1.};
constexpr int Nsl=sizeof(slopes)/sizeof(double);
struct Env{double w,z,ew[Nsl],ez[Nsl];};
I pmin,pmax;
constexpr int sign1=-512,sign2=256;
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
    Env E={};E.w=W.r;E.z=Z.r;

    I zlo=deficit(l.l,2);
    double minS=0;
    double z=zcap(l.r);
    if(z<1)minS=((l.l+2*I(z))/(-ln(1-I(z)))).l;

    for(int n=l.r>=.718?sign1:max(sign1,0);n<sign2;n++){
        double m=n<0?64.:128.,t=n/m,u=(n+1)/m;
        if(u<minS)continue;
        I p=t>=0?(I(395)+1000*I(u))/(I(3742)-201*I(u)):(I(395)+100*I(u))/(I(3742)-1000*I(u));if(u<2)p=I(min(p.r,(I(401)/1000/(2-I(u))).r));
        if(p.r<pmin.l)continue;
        p=I(min(p.r,pmax.r));
        I z=deficit(l.r,max(0.,t)),w=l.r+(2-I(t))*z-square(z);
        for(int j=0;j<Nsl;j++){
            E.ew[j]=max(E.ew[j],(p*(w-W-slopes[j])).r);
            E.ez[j]=max(E.ez[j],(p*(z-zlo-slopes[j])).r);
        }
    }
    return cache[key]=E;
}
double margin=100;
long long visits=0,leaves=0;
bool bound(I h,I l){
    if((h.l>1.72 ? (I(h.r)-1).r : (square(h.r)/3).r)<l.l)return true;
    double m1=min((I(334)/100).r,(multiplier(1+I(h.r),l.l)-2).r);
    double m0=max(0.,(multiplier(1+I(h.l),l.r)-2).l);
    if(m1<=0||m0>m1)return true;
    I u=low0(l.l,(2+I(m1)).r);
    I X=1+I(h.l)-u;
    double D=max((X*(1+I(h.l)+low0(l.r,max(2.,(2+I(m0)).l))-2-m1)).l,
                 (X*X*X/(3*(1+I(h.r)+u))).l);
    I A=1+I(h.l)+low0(l.r,max(2.,(2+I(m0)).l))-2-m1;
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

    I tmax=min((I(235)/1000).r,(I(16)/100/m1).r);
    auto check=[&](auto&& self,double left,double right,int depth)->bool{
        for(auto line:lines){
            I i=line.a,k=line.j,Rmin=line.R;
            I r=l.r<=.718?I(17)/100:I(5)/100;
            I umax=l.r<=.718?I(4):I(6);
            I charge0=1+r*(1-umax/Rmin);
            I chargeG=1+r*(1-umax/b);
            I cut=0;
            {
                I qmax=1-charge0*pmin-max(0.,(i-k*right).l);
                if(qmax.r<=0)return true; // no weak rows with positive mass
                cut=(I(2)/3*pmin*(1-(I(334)/100)/Rmin)/qmax.r);
            }
            I a=I(m1)+tmax*max(0.,(1-cut*m0).r),j=1-I(m1)/b+3*cut/2*chargeG;
            auto fits=[&](I v,I f,I e,double den){
                I p=(1-i)*v+i*f+e,q=k*(v-f);
                if(q.l<=0)return false;
                // Upper bound (a-jG)(p+qG) on this interval.
                I t=(a*q-p*j)/(2*j*q);
                double y=max(left,min(right,t.mid()));
                I top=(a-I(y)*j)*(p+I(y)*q);
                if(t.r>left&&t.l<right)top=top+square(t-y)*j*q;
                double slack=(I(min(pre.l,(cap+I(9)/1000*left).l))-top/den).l;
                if(slack>0){margin=min(margin,slack);return true;}
                return false;
            };

            if(fits(ZZ,0,I(l.r)/Rmin,(I(h.l)+ZZ*(1-I(m1)/Rmin)).l))return true;
            for(int j=0;j<Nsl;j++){
                I a=I(slopes[j])/charge0;
                I add=a*(1-I(m1)/Rmin);
                I f=square(l.r)/(2*Rmin);
                I ew=E.ew[j];
                if(fits(E.w+a,f,ew,(max(D2,D)+add).l))return true;
                if(l.r<=1.5&&fits(E.z+a,I(l.r)/Rmin,E.ez[j],(max(X2,X.l)+add).l))return true;
            }
        }
        if(depth>=6)return false;
        double mid=(left+right)*.5;
        return self(self,left,mid,depth+1)&&self(self,mid,right,depth+1);
    };
    return check(check,0,5,0);
}
void step(I h,I l,int n=0){
    ++visits;
    if(bound(h,l)){++leaves;return;}
    if(n>=35||visits>30000){printf("failure h %.12g %.12g price %.12g %.12g\n",h.l,h.r,l.l,l.r);throw runtime_error("depth");}
    if((h.r-h.l)/h.l> .6*(l.r-l.l)/l.l){
        step({h.l,h.mid()},l,n+1);step({h.mid(),h.r},l,n+1);
    }else{
        step(h,{l.l,l.mid()},n+1);step(h,{l.mid(),l.r},n+1);
    }
}

void run(I lower,I floor,I X0,int ceiling,int before){
 b=lower;beta=floor;Rbar=I(17)/16*X0;cap=I(ceiling)/10000;pre=I(before)/10000;
 visits=0;lines.clear();margin=1;leaves=0;
 audit();
 double knots[]={0x1p-18,.01,.0625,.125,.25,.375,.5,.718,1,1.5,2,4,8,16,32};
 for(int i=1;i<15;i++){
    step({.03125,31},{knots[i-1],knots[i]});

 }
 printf("cap %d/10000: %lld leaves, margin %.9g\n",ceiling,leaves,margin);
}
int main(){
    setbuf(stdout,nullptr);
    arithmetic_check();
    int a[]={0,4,8,14,20,25,30,36,45,100};
    for(int m=0;m<9;m++){
        pmin=I(a[m])/100;pmax=I(a[m+1])/100;
        cache.clear();
        printf("mass in [%d,%d] / 100\n",a[m],a[m+1]);


        scale=1;
        run(I(146)/10,I(642)/1000,I(228)/10,2025,2075);
        run(I(155)/10,I(652)/1000,I(238)/10,2005,2055);
        run(I(164)/10,I(662)/1000,I(248)/10,1989,2036);
        scale=I(96)/100;
        run(I(172)/10,I(670)/1000,I(257)/10,1973,2018);
        run(I(181)/10,I(678)/1000,I(267)/10,1957,2002);
        run(I(190)/10,I(686)/1000,I(276)/10,1942,1986);
    }
}
