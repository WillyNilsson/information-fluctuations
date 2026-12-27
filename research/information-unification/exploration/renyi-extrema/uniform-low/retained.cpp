// Compressed pair certificate. See compression.md and retained.md.
// The regular sector adapts ../uniform-small/centered.cpp.
#include "../uniform-small/interval.hpp"
#include <deque>
I q(int n,int d){return I(n)/d;}
I ab(I a){return I(-1,1)*max(abs(a.l),abs(a.r));}
double mag(I v){return max(abs(v.l),abs(v.r));}
I phi(I u,I z){return 1-u+u*z;}
int idx;
I k,X,b,c,Hc,ec,lc;
// Two scalar equations and their interval Jacobian.
struct Root {
    I m,la,u,L,g,w,C,p,first,second,df[2][2];
    explicit Root(I H,I ep){
        I Z=ln(H);
        m=(H-2+ep)/Z;la=H-2*Z-ep;u=low(la,m+2);L=low(la,2);
        I lu=(2*u-2-la)/(m+2);
        g=L*(2-L)+u*(u-2-m*lu);w=la-sq(1-L);
        C=phi(H,Z)+(k-1)*phi(u,lu);
        p=(1-L)/(H+(k-1)*u-k*L);
        first=H*ep-L*(2-L)-(k-1)*g;
        second=w-p*m*C;
        for(int j=0;j<2;j++){
            I dh=1-j,de=j;
            I dl=dh-2*dh/H-de;
            I dm=(dh+de-m*dh/H)/Z;
            I du=-u*(dl+lu*dm)/(2+m-2*u);
            I dL=-L*dl/(2-2*L);
            I dg=(u-L)*dl-m*lu*du;
            I dw=(1-L)*dl;
            I dC=dh*Z+(k-1)*lu*du;
            I dp=(-dL-p*(dh+(k-1)*du-k*dL))/(H+(k-1)*u-k*L);
            df[0][j]=dh*ep+H*de-(2-2*L)*dL-(k-1)*dg;
            df[1][j]=dw-dp*m*C-p*dm*C-p*m*dC;
        }
    }
};
// Native Newton only proposes the center and the preconditioner.
// The Brouwer test on the whole candidate rectangle proves existence.
void root(){
    double H=idx*1.25+15,e=.8;
    for(int j=0;j<10;j++){
        Root r(H,e);
        auto &f=r.df;
        I det=f[0][0]*f[1][1]-f[0][1]*f[1][0];
        H-=((r.first*f[1][1]-r.second*f[0][1])/det).mid();
        e-=((r.second*f[0][0]-r.first*f[1][0])/det).mid();
    }
    Root r(H,e);auto &f=r.df;
    double m=f[0][0].mid(),n=f[0][1].mid(),o=f[1][0].mid(),p=f[1][1].mid(),D=m*p-n*o;
    I B[2][2]={{p/D,-n/D},{-o/D,m/D}};
    require((B[0][0]*B[1][1]-B[0][1]*B[1][0]).away(),"B nonsingular");
    I h=I(-1,1)*H*1e-11,t=I(-1,1)*1e-10;
    Root z(H+h,e+t);
    auto image=[&](int i){
        I a=B[i][0],b1=B[i][1];
        return -a*r.first-b1*r.second+
          ((1-i)-a*z.df[0][0]-b1*z.df[1][0])*h+
          (i-a*z.df[0][1]-b1*z.df[1][1])*t;
    };
    I hh=image(0),tt=image(1);
    require(h.l<hh.l&&hh.r<h.r&&t.l<tt.l&&tt.r<t.r,"existence");
    Hc=I(H)+hh;ec=I(e)+tt;
    Root u(Hc,ec);
    X=u.m;lc=u.la;c=u.w/u.C;b=c*k;
    require(Hc.l>12&&X.l>4&&lc.l>3&&u.p.l>0&&(k*u.p).r<1&&
        (u.C-k*phi(u.L,(2*u.L-2-lc)/2)).l>0&&c.l>0,"witness feasibility");
}
I scaledz;
double radius;
I invHi(I l,I s){
    auto solve=[](double t,double p){
        double h=t+p*log(p);
        for(int i=0;i<8;i++)h-=(2*(h-1)-p*log(h)-t)/(2-p/h);
        require(h>p&&p>=5.99,"high proposal");
        I err=2*(I(h)-1)-p*ln(h)-t;
        I res=I(h)+ab(err);
        require(res.l>p,"high bracket");return res;
    };
    return I(solve(l.l,s.l).l,solve(l.r,s.r).r);
}
// Hessian of c Delta T - x K. The constant zz is frozen at each target pair.
struct Hess {
    I pp,qq,pq,pl,ql,ll;
    Hess(I p,I t,I l,I a,I d,I zz){
        I x=X*(1+p),y=X*(1+t),s=x+2,w=y+2;
        I H=invHi(l,s),u=low(l,s),v=low(l,w),L=low(l,2);
        I Z=ln(H),m=(l+2-2*u)/s,n=(l+2-2*v)/w;
        I A=1/(2-s/H),h=u/(s-2*u),j=v/(w-2*v);
        I D=(H-u)*(H+u-s),Dp=X*(H*Z-H+u+u*m),Dl=H-u;
        I Dpp=sq(X)*(A*sq(Z)+h*sq(m)),Dpl=X*(A*Z-h*m),Dll=A+h;
        I Q=y*(1-v)+v*(v-2)+L*(2-L);
        I Kt=b/y*(X/y)*(Q-y*(1-v-v*n)),Ktt=b/y*sq(X)*j*sq(n)-2*(X/y)*Kt;
        I Ktl=b/y*(X/y)*(v-L-y*j*n);
        I Kl=1-L-b/y*(v-L),Kll=(1-b/y)*L/(2-2*L)+b/y*j;
        I T=1+a*(p-t)+d*(sq(p)-sq(t))-zz*p*t;
        I Tp=a+2*d*p-zz*t,Tt=-a-2*d*t-zz*p;
        pp=c*(Dpp*T+2*Dp*Tp+2*d*D);
        pq=c*(Dp*Tt-D*zz)-X*Kt;
        qq=-2*c*d*D-x*Ktt;
        pl=c*(Dpl*T+Dl*Tp)-X*Kl;
        ql=c*Dl*Tt-x*Ktl;
        ll=c*Dll*T-x*Kll;
    }
};
bool central(double r){
    I u=low(lc,X+2),D=(Hc-u)*(Hc+u-X-2);
    I a=1-X*(Hc*ln(Hc)-Hc+u+u*(lc+2-2*u)/(X+2))/D;
    I zz=I(.25,.255000001)*scaledz;
    Hess h(0,0,lc,a,0,sq(zz));
    I d=I(((h.qq-h.pp+(sq(h.pl)-sq(h.ql))/h.ll)/(4*c*D)).mid());
    I p(-r,r),x=X*(1+p),s=x+2,y=x;
    I shift=4*r*lc, l=lc+ab(shift);
    require(y.l>b.r,"center sign");
    Hess m(p,p,l,a,d,sq(zz/(1+p)));
    if(m.ll.l<=0)return false;
    I aa=m.pp-sq(m.pl)/m.ll,bb=m.qq-sq(m.ql)/m.ll,cc=m.pq-m.pl*m.ql/m.ll;
    if(aa.l<=0||bb.l<=0||(aa*bb-sq(cc)).l<=0)return false;
    if((m.ll*shift-r*(I(mag(m.pl))+mag(m.ql))).l<=0)return false;
    I T=1+a*(p-p)+d*(sq(p)-sq(p))-sq(zz/(1+p))*p*p;
    I v=low(l,y+2),L=low(l,2);
    I Kll=(1-b/y)*L/(2-2*L)+b/y*v/(y+2-2*v);
    if(T.l<=0||(c*T/2-x*Kll).l<=0)return false;
    I l0=lc-shift,H=invHi(l0,s),u0=low(l0,s);
    I D0=(H-u0)*(H+u0-s),slope=H-u0,curv=1/(2-s/H)+u0/(s-2*u0);
    I v3=low(3,y+2),L3=low(3,2);
    I K3=3-sq(1-L3)-b/y*(y*(1-v3)+v3*(v3-2)+L3*(2-L3));
    I test=c*T*(D0-slope*(l0-3)+curv*sq(l0-3)/2)-x*K3;
    return l0.l>3&&test.l>0;
}
void center(){
    scaledz=1;
    radius=.005;
    for(int i=0;i<16;i++,radius/=2)if(central(radius))return;
    throw runtime_error("center failed");
}

// Shifted multiplier test for the retained rows.
I rr,capZ,B,CC;
int stage;
I xeff(I x){return x+rr+capZ/x;}
I press(I x){return rr*I((x.l>6.01)?q(132,100):x.l>5.01?q(143,100):q(162,100));}
I boundp(I y){
    I a=b/(y+q(23,100)/(y+q(6,10))),v=(b+q(15,100))/(y+q(15,100)+q(23,100)/(y+q(6,10)));
    return I(min(a.l,v.l),min(a.r,v.r));
}
I strength(){
    if(idx<10)return q(9,100);
    if(idx<20)return q(15,100);
    if(idx<30)return q(17,100);
    if(idx<60)return q(18,100);
    return q(16,100);
}
// Bound K/Delta for the complete price ray at one corner.
struct Peak {
    I x,y,s,t,l,u,v,L,K,Kp,D,xi;
    double proposal(){
        double a=s.mid(),end=(s.mid()+B.mid()+2)*40, h=a*(log(a)+1)+B.mid();
        double z=t.mid(),w=B.mid()/y.mid();
        for(int iter=0;iter<21;iter++){
            double l=2*(h-1)-s.mid()*log(h);
            if(l<3){a=h;h=(h+end)/2;continue;}
            double u=un(l,s.mid()),v=un(l,z),L=un(l,2);
            double K=l+press(x).mid()-(1-L)*(1-L)-w*((z-2)*(1-v)+v*(v-2)+L*(2-L));
            double Kp=1-L-w*(v-L);
            double A=h+u-s.mid(),sl=2-s.mid()/h;
            double m=Kp*A-K;
            double der=sl*((1-w)*L/(2-2*L)+w*v/(z-2*v))*A+Kp*(1-sl*u/(s.mid()-2*u)-sl);
            if(m>0||K<=0)a=h;else end=h;
            if(K>0&&fabs(m)<1e-12*h)return h;
            double z1=h-m/der;
            h=(der<0&&a<z1&&z1<end)?z1:(a+end)/2;
        }
        for(int j=0;j<50;j++){
            h=(a+end)/2;
            double l=2*(h-1)-s.mid()*log(h);
            if(l<3){a=h;continue;}
            double u=un(l,s.mid()),v=un(l,z),L=un(l,2);
            double K=l+press(x).mid()-(1-L)*(1-L)-w*((z-2)*(1-v)+v*(v-2)+L*(2-L));
            if(K<=0||(1-L-w*(v-L))*(h+u-s.mid())>K)a=h;else end=h;
        }
        return end;
    }
    I actual(I a,I v,I L){return a+press(x)-sq(1-L)-B/y*(y*(1-v)+v*(v-2)+L*(2-L));}
    // A convex majorant agreeing with K and K' at l.
    I Kmaj(I a){
        I L0=low(a,2);
        I tang=a-l;
        I dif=sq(1-L)-sq(1-L0)+L*tang;
        return actual(a,low(a,t),L0)+I(0,max(0.,(B/y-1).r))*I(0,max(0.,dif.r));
    }
    I calc(I a){return actual(a,low(a,t),low(a,2));}
    // The local tangent of W2 is used only when its coefficient is negative.
    bool left(double r,double w,int dep) {
        I a(r),q(w);
        I h=invHi(a,s),m=low(a,s),d=(h-m)*(h+m-s),L0=low(a,2);
        I Ka=calc(a);
        if((xi*d-Ka).l<=0)return false;
        I Lt=low(q,2);
        I dif=sq(1-L0)-sq(1-Lt)+L0*(q-a);
        I Kt=calc(q)+I(0,max(0.,(B/y-1).r))*I(0,max(0.,dif.r));
        if((xi*(d+(h-m)*(q-a))-Kt).l>0)return true;
        if(dep>=35)return false;
        double mid=(r+w)/2;
        return left(r,mid,dep+1)&&left(mid,w,dep+1);
    }
    double direct(){
        for(int iter=0;iter<50;iter++){
            xi=xi*(1+I(1)/1000);
            if(left(3,max(4.,(4/xi).r),0))return (xeff(x)*xi/CC).r;
        }
        throw runtime_error("direct cap");
    }
    double get(I x0,I y0){
        x=x0;y=y0;s=x+2;t=y+2;
        I H=proposal();
        l=2*(H-1)-s*ln(H);
        require(l.l>=3&&H.l>s.r,"proposal");
        u=low(l,s);v=low(l,t);L=low(l,2);
        K=actual(l,v,L);
        Kp=1-L-B/y*(v-L);
        D=(H-u)*(H+u-s);
        xi=K/D*(1+I(1)/10000000000.);
        require(xi.l>0,"positive price");
        I p=xi*D-K,q1=xi*(H-u)-Kp;
        I curv=xi/2-(max(0.,(1-B/y).r)*L/(2-2*L)+B/y*v/(t-2*v));
        if(!(p.l>0&&curv.l>0&&(2*p*curv-sq(q1)).l>0)){
            return direct();
        }
        for(int j=0;j<=16;j++){
            I a=j==0?I(3):I(l.mid()-(l.mid()-3)*ldexp(1.,-j));
            I z=l-a;
            require(z.l>0,"left distance");
            I chord=xi*(D-(H-u)*z+sq(z)/4)-Kmaj(a);
            if(chord.l<=0)continue;
            I gamma=(chord-p+q1*z)/sq(z);
            if(gamma.l>0&&(4*p*gamma-sq(q1)).l>0){
                if(j>0&&!left(3,a.l,0))return direct();
                return (xeff(x)*xi/CC).r;
            }
        }
        return direct();
    }
};
map<pair<double,double>,double> memo;
double peak(double x,double y){
    auto key=make_pair(x,y);
    auto it=memo.find(key);
    if(it!=memo.end())return it->second;
    Peak p;
    return memo[key]=p.get(x*X,y*X);
}

double knots[]={0,.125,.25,.375,.5,.625,.75,1,1.0625,1.125,1.1875,1.25,1.375,1.5,1.625,1.875,2.5,3.75,6.25,8.75,12,16};
I gfun(double x){
    I a=1,b=1;
    auto val=[](I t){return t.r<=1.0625?I(0):strength()*sq(1-1/t);};
    for(double z:knots){
        if(z<=1.0625){if(x<=1.0625)return I(0);a=1.0625;continue;}
        b=z;if(x<=z)return ((b-x)*a*val(a)+(x-a)*b*val(b))/((b-a)*x);
        a=b;
    }
    return val(16.);
}
struct Fn{
    I g,z;
    Fn(double r){
        constexpr double nodes[]={0,.125,.25,.375,.5,.625,.75,1,1.25,1.875,2.5,3.75,6.25,8.75};
        constexpr int zs[]={-450,-450,-380,-315,-226,-154,-85,0,50,118,145,160,170,170};
        int i=1;
        while(i<14&&r>nodes[i])i++;
        if(i==14)z=I(zs[13])/1000;
        else{
            I a=nodes[i-1],d=nodes[i];
            z=(a*zs[i-1]*(d-r)+d*zs[i]*(r-a))/((d-a)*r*1000);
        }
        g=gfun(r)+(stage==1?q(4,10):q(51,100))*rr/B;
        if(!stage){
            constexpr int gs[]={0,0,0,0,0,0,0,0,0,20,55,98,134,140};
            if(i==14)g=I(gs[13])/1000;
            else{
                I a=nodes[i-1],d=nodes[i];
                g=(a*gs[i-1]*(d-r)+d*gs[i]*(r-a))/((d-a)*r*1000);
            }
            g=g*q(7,10);
        }
    }
};
// Error in the first coordinate of r*t*F, for a fixed arbitrary price.
I error(I r){
    I lo=I(r.l)*X+2;
    I t=q(lo.l>=50?23:lo.l>=20?18:lo.l>=10?14:11,10);
    I coeff=(4/(2-1/t)+1/((lo-2)*t*t))/(1-1/t);
    return coeff*sq((I(r.r)-r.l)*X/lo)/8;
}
long long rects;
double margin;
bool pass(I r,I t){
    I er=error(r),et=error(t);
    if(max(er.r,et.r)>.35)return false;
    double ma=0,mb=0,m=1e15;
    for(double p:{r.l,r.r})for(double q1:{t.l,t.r}){
        Fn x(p),y(q1);
        double a=peak(p,q1),z=peak(q1,p);
        I s=2+x.g*(boundp(q1*X)-1)+y.g*(boundp(p*X)-1)-2*x.z*y.z-a-z;
        if(s.l<=0){
            fprintf(stderr,"bad k%d r%.14g t%.14g margin%.9g\n",idx,p,q1,s.l);
            throw runtime_error("bad corner");
        }
        I xy=I(p)*q1;
        m=min(m,(xy*s).l);
        ma=max(ma,(xy*a).r);mb=max(mb,(xy*z).r);
    }
    I spare=I(m)-ma*er/(1-er)-mb*et/(1-et);
    if(spare.l<=0)return false;
    margin=min(margin,(spare/(r*t)).l);++rects;
    return true;
}
void grid(I p,I t,int dep=0){
    if(!stage&&(p-1).l>=-radius&&(p-1).r<=radius&&(t-1).l>=-radius&&(t-1).r<=radius)return;
    if(pass(p,t))return;
    require(dep<60,"grid depth");
    if(p.width()/p.l>t.width()/t.l){
        grid({p.l,p.mid()},t,dep+1);
        grid({p.mid(),p.r},t,dep+1);
    }else{
        grid(p,{t.l,t.mid()},dep+1);
        grid(p,{t.mid(),t.r},dep+1);
    }
}
constexpr double T=8192;
I tail;
// For the one-sided tail it suffices to replace K by lambda.
double smooth(double r){
    I x=r*X,s=x+2;
    double m=s.mid(),h=m*(log(m)+1);
    for(int i=0;i<15;i++){
        double l=2*(h-1)-m*log(h);
        if(l<3){h*=2;continue;}
        double u=un(l,m);
        h-=(l-h-u+m)/((2-m/h)*(1+u/(m-2*u))-1);
    }
    I H=h,l=2*(H-1)-s*ln(H);
    require(l.l>=3&&h>s.r,"ray proposal");
    I u=low(l,s),D=(H-u)*(H+u-s);
    I xi=l/D*(1+I(1)/100000000);
    I p=xi*D-l,q1=xi*(H-u)-1;
    require(p.l>0&&(xi*p-sq(q1)).l>0,"ray peak");
    return (xeff(x)*xi/CC).r;
}
long long raycount;
void ray(I r,int dep=0){
    I e=error(r);
    if(e.r<.35){
        double m=1e15,ma=0;
        Fn y(T);
        for(double p:{r.l,r.r}){
            Fn x(p);
            double a=smooth(p);
            I s=2-tail+y.g*(boundp(p*X)-1)-x.g-2*x.z*y.z-a;
            if(s.l<=0){
                printf("ray k%d p%.10g gap%.9g\n",idx,p,s.l);
                throw runtime_error("tail corner");
            }
            m=min(m,(p*s).l);
            ma=max(ma,(I(p)*a).r);
        }
        if((I(m)-ma*e/(1-e)).l>0){++raycount;return;}
    }
    require(dep<30,"ray depth");
    ray({r.l,r.mid()},dep+1);ray({r.mid(),r.r},dep+1);
}
void tails(vector<double> &nodes){
    tail=q(481,1000);
    I g=q(48,100)*c,ss=T*X+2;
    require((tail*(ss-2)-q(48,100)*xeff(ss-2)).l>0,"tail shift");
    require((ln(ss)-10).l>0 && (4*g*ln(5*ss)-sq(2+g)).l>0,"tail price");
    Fn y(T);
    require((2-2*tail-2*y.g-2*sq(y.z)).l>0,"tail pair");
    raycount=0;
    for(size_t i=1;i<nodes.size();i++)ray({nodes[i-1],nodes[i]});
}

// Weak x<4. Normalized pressure direction 0=q, 1=q+W, 2=W.
struct Ldata{I u,z,W;};
using DD=pair<double,double>;
map<DD,Ldata> lowMap;
map<DD,I> hmap;
long long trials=0,mixed=0,weakpair=0;
I highroot(double x,double m){
    DD key{x,m};auto it=hmap.find(key);if(it!=hmap.end())return it->second;
    I t=I(x)+2;
    double s=x+2,H=1+2*x+m+sqrt(m);
    for(int i=0;i<20;i++)H-=(2*(H-1)-s*log(H)-m)/(2-s/H);
    for(double e=1.e-12;e<.001;e*=2){
        I a=H-e,z=H+e;
        if(a.l<=1)break;
        if((2*(a-1)-t*ln(a)-m).r<0&&(2*(z-1)-t*ln(z)-m).l>0)return hmap[key]=I(a.l,z.r);
    }
    throw runtime_error("weak high");
}
I deflow(double m,I t){
    if(m==0&&t.l>=2)return I(1);
    double s=t.mid();
    double u=exp(-(m+2)/s);
    for(int j=0;j<20;j++){
        double v=exp(-(m+2-2*u)/s);
        u+=(v-u)/(1-2*v/s);
    }
    for(double e=1.e-13;e<.01;e*=2){
        I a=max(0.,u-e),z=min(1.,u+e);
        if((a.l==0||(exneg((I(m)+2-2*a)/t)-a).l>0)&&(exneg((I(m)+2-2*z)/t)-z).r<0)
           return I(a.l,z.r);
    }
    throw runtime_error("weak low");
}
Ldata lows(double m,double y){
    DD key{m,y};
    auto it=lowMap.find(key);if(it!=lowMap.end())return it->second;
    I s=y<0?q(14,10):(y==0?I(2):I(y)+2);
    I u=deflow(m,s),z=1-u;
    return lowMap[key]=Ldata{u,z,I(m)+(2-s)*z-sq(z)};
}
I wphi(I r){return r*ln(r)-r+1;}
I minI(I a,I d){return I(min(a.l,d.l),min(a.r,d.r));}
I wroot(I m){
    double a=sqrt(m.l),d=sqrt(m.r);
    while(a>0&&sq(I(a)).r>m.l)a=nextafter(a,0);
    while(sq(I(d)).l<m.r)d=nextafter(d,INFINITY);
    return I(a,d);
}
I costsec(int j,I m,double y){
    if(y>1.e6)return 0;
    Ldata a=lows(m.l,0),b1=lows(m.l,y);
    I v=0;
    if(j!=0)v=v+(a.W-b1.W)/y;
    if(j!=2)v=v+minI((a.z-b1.z)/y,(lows(m.r,0).z-lows(m.r,y).z)/y);
    return v;
}
struct Pbox{
    I m;
    int j;
    I intercept,slope;
};
vector<Pbox> mgrid;
void panels(){
    auto add=[](I l,I h,int j,I o,I p){
        mgrid.push_back(Pbox{I(l.l,h.r),j,o,p});
    };
    add(0,q(3,1000),0,0,0);
    add(q(3,1000),q(25,1000),0,0,0);
    add(q(25,1000),q(8,100),0,0,0);
    add(q(8,100),q(2,10),0,q(5,100),q(65,100));
    add(q(2,10),q(25,100),0,q(5,100),q(65,100));
    add(q(25,100),q(35,100),0,q(4,100),q(58,100));
    add(q(35,100),q(60,100),0,q(3,100),q(52,100));
    add(q(6,10),1,0,q(3,100),q(35,100));
    add(1,q(5,2),1,0,q(184,100));
    add(q(5,2),10,2,0,q(17,10));
    add(10,16,2,0,q(132,100));
}

// Entries here depend only on the x and price intervals. The price
// numerator and multiplier are prepared separately at all three shifts.
struct Cell{
 int l=0,r=0;
 I m;
 int j,cj;
 double weight[3],top[3];
 bool prune;
 Cell(I mm,I x,int panel):m(mm),j(mgrid[panel].j),cj(panel),prune(false){
        I H0=highroot(x.l,m.l),H1=highroot(x.r,m.r),rl=H0-1,rh=H1-1;
        prune=true;
        if((3*I(m.l)-sq(rh)).l>0)return;
        if(rl.l>=1.72&&(I(m.l)+1-rh).l>0)return;
        I zcap=lows(m.r,-1).z;
        I Bmax=I(m.r)/zcap+q(6,10)-zcap;
        if((rl-x.r-m.r/rl-Bmax).l>0)return;
        if(j==0&&(sq(rh)-I(m.l)*rl-q(14,10)*wphi(H0)-lows(m.l,-1).W).r<0 &&
          (wphi(H0)-wphi(lows(m.r,-1).u)).l>=0)return;
        prune=false;
        Ldata low0=lows(m.l,x.l),p=lows(m.r,0);
        I Y=H0-low0.u,A=H0+low0.u-I(x.l)-2;
        I den=j==0?Y:j==1?Y*(1+A):Y*A;
        require(den.l>0,"den");
        I M=I(m.r),alpha=q(8,100)+M/2;
        I C=minI(q(23,100),alpha)/(I(x.l)+q(6,10));
        for(int i=0;i<3;i++){
          I Xup,h=i==0?I(0):i==1?q(23,320):q(15,100);
          I price=j==0?p.z:j==1?p.W+p.z:p.W;
          if(cj<=2){
            I rc=(cj==0?q(12,10):q(72,100))*M;
            Xup=x.r+rc+minI(q(32,10)*rc/x.l,C);
            price=price+(cj<=1?q(85,100):q(38,100))*wroot(M);
          }else{
            I cap=cj<=4?minI(q(72,100)*M,q(125,1000)+q(28,1000)*M):h;
            Xup=x.r+cap+C;
            I p0=mgrid[cj].intercept+mgrid[cj].slope*h;
            if(cj==4)p0=(p0+q(62,1000)/wroot(I(m.l)))/2;
            price=price+p0;
          }
          weight[i]=(Xup/den).r;top[i]=price.r;
        }
 }
};
deque<Cell> tree;
map<DD,int> roots;

struct PriceTest{
    I x;
    double y;
    double tt;
    bool ok(int id,int dep=0){
        ++trials;
        Cell &p=tree[id];
        if(p.prune)return true;
        I m=p.m;
        I d=costsec(p.j,m,y);
        I v=I(p.top[stage])-(p.cj<3?b:B)*d;
        if((I(p.weight[stage])*v).r<tt)return true;
        if(dep>=18||m.width()<.11*x.width()*max(.15*x.r*x.r,m.l)/x.r)return false;
        if(!p.l){p.l=(int)tree.size();tree.emplace_back(I(m.l,m.mid()),x,p.cj);}
        if(!ok(p.l,dep+1))return false;
        if(!p.r){p.r=(int)tree.size();tree.emplace_back(I(m.mid(),m.r),x,p.cj);}
        return ok(p.r,dep+1);
    }
};
bool weakrow(I x,double y,double goal){
    I f=x.r<=2?q(9,10):I(1);
    I tt=(I(goal)-2+2*f)*CC/sq(f);
    if(tt.l<=0)return false;
    if(x.r<=.01)return goal>q(6,10).r;
    auto it=roots.find(DD{x.l,x.r});
    int id;
    if(it!=roots.end())id=it->second;
    else{
        id=roots[{x.l,x.r}]=(int)tree.size();
        for(size_t n=0;n<mgrid.size();n++)tree.emplace_back(mgrid[n].m,x,n);
    }
    PriceTest a{x,y,tt.l};
    for(size_t n=0;n<mgrid.size();n++)if(!a.ok(id+n))return false;
    return true;
}
I lowcorr(I x){
    // x<=4. z increasing, g=0 on the weak row.
    I r=x/X;
    return I(Fn(max(r.l,.001)).z.l,Fn(max(r.r,.001)).z.r);
}

map<DD,double> pjm;
double rpeak(double t,double x){
    DD key{t,x};
    auto it=pjm.find(key);if(it!=pjm.end())return it->second;
    Peak p;
    return pjm[key]=p.get(I(t)*X,I(x));
}
bool mix(I x,I t,bool far=false,int depth=0){
    I er=far?I(0):error(t),zx=lowcorr(x),px=boundp(x.r);
    double goal=0,ma=0;
    if(er.r<.15){
        double r1=far?tail.r:rpeak(t.l,x.r),r2=far?tail.r:rpeak(t.r,x.r);
        ma=max((I(t.l)*r1).r,(I(t.r)*r2).r);
        bool good=true;
        for(double a:{t.l,t.r}){
            Fn y(a);
            double rf=a==t.l?r1:r2;
            goal=(2+y.g*(px-1)-2*zx*y.z-rf-ma*er/(1-er)/a).l;
            if(!weakrow(x,far?1.e8:(I(a)*X).r,goal)){good=false;break;}
        }
        if(good){++mixed;return true;}
    }
    if(depth>30){fprintf(stderr,"mixed x=%g:%g t=%g:%g goal=%g er=%g\n",x.l,x.r,t.l,t.r,goal,er.r);throw runtime_error("mixed failed");}
    if(!far&&(er.r>.013||er.r>.19*x.width()/(.1+x.r))){
       mix(x,{t.l,t.mid()},far,depth+1);
       mix(x,{t.mid(),t.r},far,depth+1);
    }else{
       mix({x.l,x.mid()},t,far,depth+1);
       mix({x.mid(),x.r},t,far,depth+1);
    }
    return true;
}
void twoweak(I x,I y,int dep=0){
    I goal=2-2*lowcorr(x)*lowcorr(y);
    double l=0,h=goal.l;
    for(int i=0;i<6;i++){
      double m=(l+h)/2;
      if(weakrow(x,y.r,m)){
        if(weakrow(y,x.r,(goal-m).l)){++weakpair;return;}
        h=m;
      }else l=m;
    }
    if(dep>25){fprintf(stderr,"weak x=%.8g:%.8g y=%.8g:%.8g goal=%g m=%g\n",x.l,x.r,y.l,y.r,goal.l,l);throw runtime_error("weak fail");}
    if(x.width()/(.1+x.r)>y.width()/(.1+y.r)){
       twoweak({x.l,x.mid()},y,dep+1);
       twoweak({x.mid(),x.r},y,dep+1);
    }else{
       twoweak(x,{y.l,y.mid()},dep+1);
       twoweak(x,{y.mid(),y.r},dep+1);
    }
}
void weaktest(vector<double>& nodes){
    if(lowMap.size()>250000)lowMap.clear();
    trials=weakpair=mixed=0;
    pjm.clear();
    require(c.l>q(209,1000).r,"c min");
    double xx[]={0,.01,.125,.25,.5,1,1.5,2,2.5,3,3.5,4};
    vector<I> vs;
    for(size_t i=1;i<sizeof(xx)/sizeof(xx[0]);i++)vs.emplace_back(xx[i-1],xx[i]);
    for(I x:vs){
        mix(x,I(T),true);
        for(size_t i=1;i<nodes.size();i++)mix(x,{nodes[i-1],nodes[i]});
    }
    for(I x:vs)for(I y:vs)if(y.l>=x.l)twoweak(x,y);

}

void run(int state){
    stage=state;
    k=idx;root();center();
    rr=stage==0?I(0):stage==1?q(23,320):q(15,100);
    capZ=stage==0?I(0):q(23,100);B=b+rr;CC=B/k;
    memo.clear();rects=0;margin=1;
    vector<double> nodes={(4/X).l};
    require((X*nodes.front()).l>q(399,100).r,"lower edge");
    for(double z:knots)if(z>nodes.back()){
        if(z==1&&!stage){nodes.push_back(1-radius*.999);nodes.push_back(1);nodes.push_back(1+radius*.999);}
        else nodes.push_back(z);
    }
    nodes.push_back(T);
    if(stage){
        nodes.push_back((5/X).r);nodes.push_back((6/X).r);sort(nodes.begin(),nodes.end());
        require(((5/X).r*X).r<5.01&&((6/X).r*X).r<6.01,"regular splits");
    }
    tails(nodes);
    weaktest(nodes);
    int n=nodes.size()-1;
    require(is_sorted(nodes.begin(),nodes.end()),"knot order");
    for(int i=0;i<n;i++)for(int j=i;j<n;j++)
        grid({nodes[i],nodes[i+1]},{nodes[j],nodes[j+1]});

    printf("%d %d %lld %zu %lld %lld %zu %lld %lld %.6g\n",idx,stage,
           rects,memo.size(),raycount,mixed,pjm.size(),weakpair,trials,margin);
}
void check_constants(){
    for(auto bounds:vector<pair<int,int>>{{599,11},{1000,14},{2000,18},{5000,23}}){
        I s=q(bounds.first,100),z0=q(bounds.second,10);
        require((2*(z0*s-1)-s*ln(z0*s)).r<3,"interpolation threshold");
    }
    require((2*exneg(-2)-2-2*q(599,100)).r<3,"high larger than exp(2)");
    require((2*q(45,100)-2-2*ln(q(45,100))).r<q(6,10).l,"deficit derivative");
    require((-q(45,100)*ln(q(45,100))/(2-2*q(45,100))).r<q(35,100).l,"deficit derivative");
    require((2*q(2,10)-2-2*ln(q(2,10))).r<3,"regular W");
    require(((I(18)-I(1)/18)/ln(18)).l>6,"weak H");
}
int main(int argc,char**argv){
    setbuf(stdout,nullptr);arithmetic_check();check_constants();panels();
    puts("k stage regular peaks rays mixed peaks weak price_checks regular_margin");
    auto certify=[](int n){
        require(n>=7&&n<=69,"dimension");
        idx=n;
        for(int s=0;s<3;s++)run(s);
    };
    if(argc==1)for(int n=7;n<=69;n++)certify(n);
    else for(int i=1;i<argc;++i)certify(atoi(argv[i]));
    puts("PASS compressed pair checks");
}

