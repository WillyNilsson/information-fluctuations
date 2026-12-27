#include "fifty-knots.hpp"
#include "interval.hpp"
// Centered pair comparison for retained highs.
// The associated proof and arithmetic assumptions are in fifty.md.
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
I scaledz,eta,crossing,extra;
bool charge;
double lowcut;
double add11,add13,add15;
int slab;
void setcharge(double x){
    slab=x<add11?360:x<add13?80:x<add15?36:x<lowcut?16:0;
    extra=q(slab,1000);charge=slab!=0;
}
double tier;
double radius;
I invHi(I l,I s){
    auto solve=[](double t,double p){
        double h=t+p*log(p);
        for(int i=0;i<8;i++)h-=(2*(h-1)-p*log(h)-t)/(2-p/h);
        require(h>p&&p>=4.79,"high proposal");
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
        I T=1+a*(p-t)+d*(sq(p)-sq(t))-zz*p*t-eta/2*(sq(p)+sq(t));
        I Tp=a+(2*d-eta)*p-zz*t,Tt=-a-(2*d+eta)*t-zz*p;
        pp=c*(Dpp*T+2*Dp*Tp+(2*d-eta)*D);
        pq=c*(Dp*Tt-D*zz)-X*Kt;
        qq=-c*(2*d+eta)*D-x*Ktt;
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
    I T=1+a*(p-p)+d*(sq(p)-sq(p))-sq(zz/(1+p))*p*p-eta*sq(p);
    I v=low(l,y+2),L=low(l,2);
    I Kll=(1-b/y)*L/(2-2*L)+b/y*v/(y+2-2*v);
    if(T.l<=0||(c*T/2-x*Kll).l<=0)return false;
    I l0=lc-shift,H=invHi(l0,s),u0=low(l0,s);
    I D0=(H-u0)*(H+u0-s),slope=H-u0,curv=1/(2-s/H)+u0/(s-2*u0);
    I v3=low(2.,y+2),L3=low(2.,2);
    I K3=I(2.)-sq(1-L3)-b/y*(y*(1-v3)+v3*(v3-2)+L3*(2-L3));
    I test=c*T*(D0-slope*(l0-2.)+curv*sq(l0-2.)/2)-x*(K3+q(7,1000));
    I vl=low(60,y+2),Ll=low(60,2);
    I K60=60-sq(1-Ll)-b/y*(y*(1-vl)+vl*(vl-2)+Ll*(2-Ll))+q(7,1000);
    I Sl=1-Ll-b/y*(vl-Ll);
    I Hl=invHi(60,s),ul=low(60,s);
    I d1=c*T*(Hl-ul)-x*Sl, p1=c*T*(Hl-ul)*(Hl+ul-s)-x*K60;
    I c60=1/(2-s/Hl)+ul/(s-2*ul),v60=I(60)-2.;
    I test60=c*T*((Hl-ul)*(Hl+ul-s)-(Hl-ul)*v60+c60*sq(v60)/2)-x*(K3+q(7,1000));
    return test60.l>0&&l0.l>60&&test.l>0&&p1.l>0&&d1.r<0;
}
void center(){
    eta=q(51,10000);crossing=q(4,1000);extra=q(30,100);
    scaledz=q(840,1000);
    radius=.005;
    for(int i=0;i<16;i++,radius/=2)if(central(radius)){eta=q(5,1000);return;}
    throw runtime_error("center failed");
}
// Bound K/Delta for the complete price ray at one corner.
struct Peak {
    I x,y,s,t,l,u,v,L,K,Kp,D,xi;
    double proposal(){
        double a=s.mid(),end=(s.mid()+b.mid()+2)*40, h=a*(log(a)+1)+b.mid();
        double z=t.mid(),w=b.mid()/y.mid();
        for(int iter=0;iter<21;iter++){
            double l=2*(h-1)-s.mid()*log(h);
            if(l<2.0001){a=h;h=(h+end)/2;continue;}
            double u=un(l,s.mid()),v=un(l,z),L=un(l,2);
            double K=l-(1-L)*(1-L)-w*((z-2)*(1-v)+v*(v-2)+L*(2-L))+(charge?extra.mid():0.);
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
            if(l<2.0001){a=h;continue;}
            double u=un(l,s.mid()),v=un(l,z),L=un(l,2);
            double K=l-(1-L)*(1-L)-w*((z-2)*(1-v)+v*(v-2)+L*(2-L))+(charge?extra.mid():0.);
            if(K<=0||(1-L-w*(v-L))*(h+u-s.mid())>K)a=h;else end=h;
        }
        return end;
    }
    I actual(I a,I v,I L){return a-sq(1-L)-b/y*(y*(1-v)+v*(v-2)+L*(2-L))+(charge?extra:I(0));}
    // A convex majorant agreeing with K and K' at l.
    I Kmaj(I a){
        I L0=low(a,2);
        I tang=a-l;
        I dif=sq(1-L)-sq(1-L0)+L*tang;
        return actual(a,low(a,t),L0)+I(0,max(0.,(b/y-1).r))*I(0,max(0.,dif.r));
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
        I Kt=calc(q)+I(0,max(0.,(b/y-1).r))*I(0,max(0.,dif.r));
        if((xi*(d+(h-m)*(q-a))-Kt).l>0)return true;
        if(dep>=35)return false;
        double mid=(r+w)/2;
        return left(r,mid,dep+1)&&left(mid,w,dep+1);
    }
    double direct(){
        for(int iter=0;iter<50;iter++){
            xi=xi*(1+I(1)/1000);
            if(left(2.,max(4.,(4/xi).r),0))return (x*xi/c).r;
        }
        throw runtime_error("direct cap");
    }
    double get0(I x0,I y0){
        x=x0;y=y0;s=x+2;t=y+2;
        I H=proposal();if((2*(H-1)-s*ln(H)).l<2.)H=H+q(1,10000);
        l=2*(H-1)-s*ln(H);
        require(l.l>=2.&&H.l>s.r,"proposal");
        u=low(l,s);v=low(l,t);L=low(l,2);
        K=actual(l,v,L);
        Kp=1-L-b/y*(v-L);
        D=(H-u)*(H+u-s);
        xi=K/D*(1+I(1)/10000000000.);
        require(xi.l>0,"positive price");
        if(charge){
            I m=low(2.,s),l7=2.;
            double lo=s.mid(),hi=s.mid()*5+50;
            for(int j=0;j<52;j++){
                double h=(lo+hi)/2;
                if(2*(h-1)-s.mid()*log(h)<2.)lo=h;else hi=h;
            }
            I trial=calc(l7)/((hi-m)*(hi+m-s));
            if(trial.r>xi.l){xi=trial.r;return direct();}
        }
        I p=xi*D-K,q1=xi*(H-u)-Kp;
        I curv=xi/2-(max(0.,(1-b/y).r)*L/(2-2*L)+b/y*v/(t-2*v));
        if(!(p.l>0&&curv.l>0&&(2*p*curv-sq(q1)).l>0)){
            return direct();
        }
        for(int j=0;j<=16;j++){
            I a=j==0?I(2.):I(l.mid()-(l.mid()-2.)*ldexp(1.,-j));
            I z=l-a;
            require(z.l>0,"left distance");
            I chord=xi*(D-(H-u)*z+sq(z)/4)-Kmaj(a);
            if(chord.l<=0)continue;
            I gamma=(chord-p+q1*z)/sq(z);
            if(gamma.l>0&&(4*p*gamma-sq(q1)).l>0){
                if(j>0&&!left(2.,a.l,0))return direct();
                return (x*xi/c).r;
            }
        }
        return direct();
    }
    double get(I x0,I y0){
        double v=get0(x0,y0);
        if(charge)return v;
        charge=true;extra=q(7,1000);
        I t0=min(60.,l.mid()),h0=invHi(t0,s),v0=low(t0,s);
        double trial=(calc(t0)/((h0-v0)*(h0+v0-s))).r;
        if(xi.l<trial)xi=trial;
        for(int i=0;i<16;i++){
            if(left(2.,60,0)){charge=false;extra=0;return max(v,(x*xi/c).r);}
            xi=xi*(1+q(1,100000));
        }
        throw runtime_error("mid-price");
    }
};
map<tuple<double,double,int>,double> memo;
double peak(double x,double y){
    auto key=make_tuple(x,y,slab);
    auto it=memo.find(key);
    if(it!=memo.end())return it->second;
    Peak p;
    return memo[key]=p.get(x*X,y*X);
}
double knots[]={0,.125,.25,.375,.5,.625,.75,1,1.25,1.875,2.5,3.75,6.25,8.75};
// Interpolate r*g and r*z, with r=x/X.
struct Fn{
    I g,z;
    Fn(double r){
        double Gk[]={1.0625,1.125,1.1875,1.25,1.375,1.5,1.625,1.875,2.25,2.5,3.75,6.25,8.75,16};
        const int*zs=ztable[(idx-50)/5],*gs=gtable[(idx-50)/5];
        auto get=[&](double *v,const int *vals){
            if(r<=v[0])return q(vals[0],1000000);
            for(int j=1;j<14;j++)if(r<=v[j]){
                I a=v[j-1],d=v[j];
                return (a*vals[j-1]*(d-r)+d*vals[j]*(r-a))/((d-a)*r*1000000);
            }
            return q(vals[13],1000000);
        };
        z=get(knots,zs);g=get(Gk,gs);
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
I loss(double r){return r<1?eta*sq(1-I(r))/r:eta*sq(1-1/I(r));}

bool pass(I r,I t){
    I er=error(r),et=error(t);
    if(max(er.r,et.r)>.35)return false;
    double ma=0,mb=0,m=1e15;
    for(double p:{r.l,r.r})for(double q1:{t.l,t.r}){
        Fn x(p),y(q1);
        setcharge(r.l);double a=peak(p,q1);setcharge(t.l);double z=peak(q1,p);
        I s=2+x.g*(b/(q1*X)-1)+y.g*(b/(p*X)-1)-2*x.z*y.z-a-z;
        if(s.l<=0){
            fprintf(stderr,"bad k%d r%.14g t%.14g margin%.9g\n",idx,p,q1,s.l);
            throw runtime_error("bad corner");
        }
        s=s-loss(p)-loss(q1);
        if((r.l<tier && t.l>=.75 && t.r<=1.5)||
           (t.l<tier && r.l>=.75 && r.r<=1.5))s=s-crossing;
        if(s.l<=0){
            fprintf(stderr,"bad loss k%d r%.14g t%.14g margin%.9g\n",idx,p,q1,s.l);
            throw runtime_error("bad loss");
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
    if((p-1).l>=-radius&&(p-1).r<=radius&&(t-1).l>=-radius&&(t-1).r<=radius)return;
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
        if(l<2.){h*=2;continue;}
        double u=un(l,m);
        h-=(l-h-u+m)/((2-m/h)*(1+u/(m-2*u))-1);
    }
    I H=h,l=2*(H-1)-s*ln(H);
    require(l.l>=.7&&h>s.r,"ray proposal");
    I u=low(l,s),D=(H-u)*(H+u-s);
    I xi=l/D*(1+I(1)/100000000);
    I p=xi*D-l,q1=xi*(H-u)-1;
    require(p.l>0&&(xi*p-sq(q1)).l>0,"ray peak");
    return (x*xi/c).r;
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
            I s=2-tail+y.g*(b/(p*X)-1)-x.g-2*x.z*y.z-a-loss(p)-eta;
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
    tail=idx<150?q(48,100):q(55,100);
    I g=tail*c,ss=T*X+2;
    require((ln(ss)-10).l>0 && (4*g*ln(5*ss)-sq(2+g)).l>0,"tail price");
    Fn y(T);
    require((2-2*tail-2*y.g-2*sq(y.z)-2*eta).l>0,"tail pair");
    raycount=0;
    for(size_t i=1;i<nodes.size();i++)ray({nodes[i-1],nodes[i]});
}
void run(){
    k=idx;root();center();memo.clear();rects=0;margin=1;
    vector<double> nodes={(q(280,100)/X).l};
    require((X*nodes.front()).l>q(279,100).r,"lower edge");
    for(double z:knots)if(z>nodes.back()){
        if(z==1){nodes.push_back(1-radius*.999);nodes.push_back(1);nodes.push_back(1+radius*.999);}
        else nodes.push_back(z);
    }
    add11=(11/X).r;add13=(13/X).r;add15=(15/X).r;lowcut=(17/X).r;tier=(q(138,10)/X).r;
    for(double y:{1.0625,1.125,1.1875,1.375,1.5,1.625,16.,lowcut,tier,add11,add13,add15,2.25})nodes.push_back(y);
    nodes.push_back(T);
    sort(nodes.begin(),nodes.end());
    nodes.erase(unique(nodes.begin(),nodes.end()),nodes.end());
    require(lowcut<1-radius&&tier<.75&&nodes.front()==(q(280,100)/X).l,"cutoff");
    tails(nodes);
    int n=nodes.size()-1;
    require(is_sorted(nodes.begin(),nodes.end()),"knot order");
    for(int i=0;i<n;i++)for(int j=i;j<n;j++)
        grid({nodes[i],nodes[i+1]},{nodes[j],nodes[j+1]});
    printf("PARAM %d %.0f %.0f %.0f %.0f %.0f %.0f\n",idx,
           floor((X*1000000).l),ceil((X*1000000).r),floor((b*1000000).l),ceil((b*1000000).r),
           floor((c*1000000).l),ceil((c*1000000).r));
    I E=b+2,base=idx==1?I(2):(k-1/k)/ln(k);
    if(idx<423)require((E-base-q(1175,10000000)).l>0,"crossover below 423");
    else require((base-E-q(3916,100000000)).l>0,"crossover at 423");
    I scaled=E*1000000000;
    printf("%d %.0f %.0f %.8g %lld %zu %lld %.6g\n",idx,floor(scaled.l),ceil(scaled.r),
        radius,rects,memo.size(),raycount,margin);
}
int main(int argc,char**argv){
    setbuf(stdout,nullptr);
    arithmetic_check();
    puts("k floor_lower_1e9 ceil_upper_1e9 radius finite_leaves peaks tail_leaves finite_margin");
    if(argc==1){
        for(idx=50;idx<=69;idx++)run();
        puts("PASS all k=50..69");
    } else {
        for(int j=1;j<argc;j++){idx=atoi(argv[j]);require(idx>=50&&idx<=69,"k");run();}
        puts("PASS selected k");
    }
}
