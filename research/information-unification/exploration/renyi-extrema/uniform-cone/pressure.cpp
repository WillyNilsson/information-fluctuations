// Directed quadratic-row comparison. See pressure.md.
#include "../uniform-small/interval.hpp"
#include <fstream>
#include <sstream>
using namespace std;
double hi(double x){require(isfinite(x),"finite");return nearby(x,true);}
double lo(double x){require(isfinite(x),"finite");return nearby(x,false);}
// Outward log by dyadic range reduction and the alternating series.
I reduced(double u){
    static bool ready=false;
    static I tab[257];
    if(!ready){for(int i=0;i<=256;i++)tab[i]=ln(1+i/256.);ready=true;}
    int k;
    double m=2*frexp(u,&k);
    --k;
    int j=int(256*(m-1));require(j>=0&&j<256,"mantissa");
    double r=1+j/256.;
    I t=(I(m)-r)/r;
    t.l=max(0.,t.l);
    I t2=t*t,t3=t*t2,t4=t*t3,t5=t*t4,t6=t*t5;
    I v=t-t2/2+t3/3-t4/4+t5/5;
    return k*tab[256]+tab[j]+I((v-t6/6).l,v.r);
}
I ln1(I x){return x.l==x.r?reduced(x.l):ln(x);}
double gH(double x,double m){
    double t=x+2,h=1+2*x+.7*x*log(x+1)+sqrt(m)+.65*m;
    for(int k=0;k<12;k++) h-=(2*(h-1)-t*log(h)-m)/(2-t/h);
    return h;
}
double gU(double t,double m){
    if(t==0)return 0;
    if(m==0&&t>=2)return 1;
    double u=exp(-(m+2)/t);
    for(int k=0;k<21;++k){
        double v=exp(-(m+2-2*u)/t);
        if(fabs(v-u)<1e-14)break;
        u+=(v-u)/(1-2*v/t);
    }
    return u;
}
double gW(double t,double m){
    double z=1-gU(t,m);
    return m+(2-t)*z-z*z;
}
I low0(double t,double m){
    if(t==0)return 0;
    if(m==0&&t>=2)return 1;
    double v=gU(t,m);
    for(double e=1e-12;e<=.0001;e*=10){
        I a=max(0.,v-e),d=min(1.,v+e);
        if((a.l==0||(2*(a-1)-t*ln1(a)-m).l>0)&&
          ((d.l==1&&m>0)||(2*(d-1)-t*ln1(d)-m).r<0))return I(a.l,d.r);
    }
    throw runtime_error("low");
}
I W(double t,double m){
    I z=1-low0(t,m);
    return I(m)+(2-I(t))*z-z*z;
}
I high0(double x,double m){
    double v=gH(x,m);
    I t=I(x)+2;
    for(double e=1e-12;e<.001;e*=10){
        I a=v-e,d=v+e;
        if(a.l>1&&(2*(a-1)-t*ln1(a)-m).r<0&&(2*(d-1)-t*ln1(d)-m).l>0)return I(a.l,d.r);
    }
    throw runtime_error("high");
}
struct Range {
    int n;
    double RR;bool tiny=false,split=false;double id;double K,U,h0,h1,b,bmid,c,tau,theta,M;
    vector<double>x,P,beta;
    int N,B;
    Range(int nn,double k,double u,double lo,double hi,double T,double rho):
        n(nn),RR(rho),K(k),U(u),h0(lo),h1(hi),tau(T){
        double h=.5*(lo+hi);b=K-2+h;bmid=b;c=bmid/n;
        double floor=(I(lo)+sq(I(lo))/6).l;
        require(floor>0&&floor<b,"floor");
        x.push_back(floor);split=RR>0;id=n<=73?.297:.25;if(split){x.push_back((2*I(h1)/(2-I(h1))).r);x.push_back(.53);}else x.push_back((I(h1)+sq(I(h1))/6).r+1e-10);
        for(double r:{.008,.016,.03,.046,.065,.09,.12,.16,.2,.26,.33,.41,.5,.61,.72,.81,.88,.94,.98,1.,1.02,1.06,1.12,1.2,1.3,1.4,1.5,1.6,1.7,1.8,1.9,2.,2.1,2.2,2.3,2.4,2.55,2.7,2.88,3.1,3.4,3.7,4.,4.5,5.,5.6,6.3,7.2,8.5,10.,12.,15.,20.,26.,35.,50.,75.,125.,220.,340.,600.}){
            if(r*b>x.back())x.push_back(r*b);
            if(r==1.)B=int(x.size())-1;
        }
        N=x.size(); M=x.back();
        theta=c*(log(M)+log(log(M))-1.5)-tau-.05;
        require(theta>.1,"theta");
        for(double y:x) beta.push_back(tau/pow(1+4*y/b,2));
    }

    struct Lot{int i,j;double t,fee;};
    // Native proposals alone. Every strict sign is checked separately.
    double propose(){
        vector<Lot> lots;
        for(int i=0;i<B;i++){
            for(int j=B+1;j<N;++j)lots.push_back({i,j,(x[j]-b)/(x[j]-x[i]),0});
            lots.push_back({i,i,1,(b-x[i])*theta});
        }
        for(int j=B;j<N;++j)lots.push_back({j,j,1,0});
        vector<vector<double>> C(N,vector<double>(lots.size(),1.e100));
        double h=.5*(h0+h1);double saved=x[0];x[0]=h+h*h/6;
        for(double m=0;m<2*M*log(M);m=m*1.048+.001){
            vector<double>J(N),T;
            double W0=gW(2-h,m),u0=gU(2-h,m);
            for(int i=0;i<N;++i)J[i]=(x[i]*gW(x[i]+2,m)+h*W0)/(x[i]+h);
            for(const auto& z:lots)T.push_back(1/(z.t*J[z.i]+(1-z.t)*J[z.j]));
            for(int i=0;i<N;++i){
                double H=gH(x[i],m),u=gU(x[i]+2,m);
                if(H-1-x[i]-m/(H-1)>W0/(1-u0)*1.0001)continue;
                double D=c*(H-u)*(H+u-x[i]-2)/(1+h/x[i]);
                for(size_t j=0;j<T.size();j++)if(C[i][j]>D*T[j])C[i][j]=D*T[j];
            }
        }
        for(int i=0;i<N;++i){
            for(size_t j=0;j<lots.size();j++){
                auto z=lots[j];
                auto R=[&](int a){return (a>=2?1/(x[a]+h):-id);};
                C[i][j]-=RR*(z.t*R(z.i)+(1-z.t)*R(z.j));
            }
        }
        P.assign(N,0); beta[1]=beta[0];
        double margin=0;
        for(int it=0;it<27;++it){
            vector<double>Q(N);
            margin=1.e100;
            for(int i=0;i<N;++i){
                double val=1e100;
                for(size_t j=0;j<lots.size();j++){
                    auto z=lots[j];
                    double v=P[z.i]-beta[z.i]*(x[i]-b);
                    double w=P[z.j]-beta[z.j]*(x[i]-b);
                    double opt=C[i][j]+z.t*v+(1-z.t)*w+z.fee;if(opt<val){val=opt;}
                }
                Q[i]=val-b-.004*max(0.,x[i]-2.4*b)-.18*c*max(0.,x[i]-8*b);
                if(i==N-1)Q[i]=min(Q[i],*min_element(P.begin(),P.end())+theta*M-b);
                margin=min(margin,Q[i]-P[i]);
            }
            Q[1]=Q[0]; for(int i=0;i<N;++i)P[i]+=.8*(Q[i]-P[i]);
            double p=P[B];
            for(double &v:P)v-=p;
        }
        x[0]=saved;return margin;
    }

    struct Press {
        vector<double> J[2];
        double W0;
    };
    map<double,Press> cache;
    int count=0,passed=0;
    Press &at(double m){
        auto it=cache.find(m);if(it!=cache.end())return it->second;
        auto& p=cache[m];
        double Wy[MAX];
        for(int d:{0,1}){
            double h=d?h1:h0;
            I s=2-I(h);
            I W0=W(s.l,m);
            if(d){
                I z=1-low0(s.r,m);
                require(z.l>0&&W0.r>0,"pressure ratio");
                p.W0=(W0/z).r;
            }
            for(int l=0;l<N;++l){double y=x[l];bool node=l<=1;
                if(node)y=(I(h)*(1+I(h0)/6)).l;
                if(!d||node)Wy[l]=W((I(y)+2).l,m).r;
                I wy=Wy[l];
                p.J[d].push_back(((y*wy+h*W0)/(I(y)+h)).r);
            }
        }
        return p;
    }
    struct A {
        double g,z,b;
    };
    const static int MAX=200;
    bool corner(double xx,double p,double m[2],double D[2],double gh=0){
        require(gh>=0,"slope"); A r[2][MAX];int rr[2]={0,0};
        for(int j:{0,1}) {
            if(D[j]<=0)return false;
            auto& w=at(m[j]);
            for(int d:{0,1}){
                double h=d?h1:h0;I bh=I(K)-2+h;
                I X=tiny?I(h)*xx:I(xx);
                I D0=I(D[j])+gh*(I(h)-h0);
                if(D0.l<=0)return false;
                I q=(1+I(h)/X)*n/(bmid*D0);
                I charge=gh*sq(I(h1)-h0)/(4*D0);
                double T=hi(bmid+p),v=(X-bh).r;
                if(q.l<=0)return false;
                for(int l=0;l<N;++l){
                    double den=lo(lo(bh.l-x[l])-charge.r);
                    double base=hi(hi(T-P[l])+hi(beta[l]*v));
                    if(split)base=hi(base+hi(RR*(l>=2?hi(1/lo(x[l]+(tiny?h0:h))):-id)));
                    r[j][rr[j]++]={hi(q.r*max(0.,w.J[d][l])),base,den};
                }
            }
        }
        double l0=0,h2=1e30,f=bmid;
        for(int step=0;step<24;++step){
            bool good=true;
            for(int j:{0,1}){
                double ll=0,hh=theta;
                A left{},right{};
                bool zero=false;
                for(int l=0;l<rr[j];++l){
                    A a=r[j][l];double z=a.z+f*(f*a.g-2);
                    if(a.b>0){
                        if(z>ll*a.b){ll=z/a.b;left=a;}
                    }else if(a.b<0){
                        if(z>hh*a.b){hh=z/a.b;right=a;}
                    }else if(z>=0){left=a;zero=true;break;}
                }
                if(!zero&&ll<hh){
                    double alpha=.5*(ll+hh);
                    if(!(alpha>=0&&alpha<=theta))return false;
                    double A1=lo(2*f),A2=hi(f*f);
                    for(int l=0;l<rr[j];++l){
                        A a=r[j][l];
                        if(lo(lo(lo(A1-hi(A2*a.g))-a.z)+lo(alpha*a.b))<=0)return false;
                    }
                    continue;
                }
                good=false;
                double g,z;
                if(zero){g=left.g;z=left.z;}
                else if(ll==0){g=right.g;z=right.z;}
                else if(hh==theta){g=left.g;z=left.z-theta*left.b;}
                else{
                    double t=left.b/(left.b-right.b);
                    g=(1-t)*left.g+t*right.g;
                    z=(1-t)*left.z+t*right.z;
                }
                double dis=1-z*g;
                if(dis<=0)return false;
                double p1=1+sqrt(dis);
                h2=min(h2,p1/g);
                l0=max(l0,z/p1);
                if(!(l0<h2))return false;
            }
            if(good)return true;
            f=(l0+h2)*.5;
        }
        return false;
    }

    bool leaf(I X,double p0,double p1,I m){
        ++count;
        if(count>200000)return false;
        I C=tiny?X*I(h0,h1):X;
        I hm=high0(C.l,m.l);
        if((m.l+I(1)-high0(C.r,m.r)-U).l>0)return true;
        if((hm-1-C.r-m.r/(hm-1)-at(m.r).W0).l>0)return true;
        double v=C.mid(),w=m.mid();
        I s=I(v)+2,H=high0(v,w);
        I un=low0(s.l,w); un.hull(low0(s.r,w));
        I G=(H-un)*(H+un-s);
        I dx=H*I(reduced(H.l).l,reduced(H.r).r)-H+un+un*(w+I(2)-2*un)/s,dm=H-un;
        I charge=tiny?dx*sq(I(X.r)-X.l)*h1/(4*(I(X.r)+1)*X.l):dx*sq(I(X.r)-X.l)*h1/(4*(I(X.r)+h1)*X.l);
        double d[2][2];double M[2]={m.l,m.r},Y[2]={X.l,X.r};
        for(int i:{0,1})for(int j:{0,1})d[i][j]=(G+dx*((tiny?I(Y[i])*h0:I(Y[i]))-v)+dm*(I(M[j])-w)-charge).l;
        return corner(X.l,p0,M,d[0],tiny?(dx*X.l).l:0)&&corner(X.r,p1,M,d[1],tiny?(dx*X.r).l:0);
    }
    bool check(I X,double p0,double p1,I m,int depth=0){
        if(leaf(X,p0,p1,m)){++passed;return true;}
        if(depth>32||count>200000)return false;
        // Keep upper values at intermediate first-row knots.
        if(X.width()/(.1+X.l)>m.width()/(.03+m.l)*.77){
            double v=X.mid();
            I t=(I(v)-X.l)/(I(X.r)-X.l);
            double p=((1-t)*p0+t*p1).r;
            return check({X.l,v},p0,p,m,depth+1)&&check({v,X.r},p,p1,m,depth+1);
        }
        double t=m.mid();return check(X,p0,p1,{m.l,t},depth+1)&&check(X,p0,p1,{t,m.r},depth+1);
    }
    bool cover(){
        require(N*2<=MAX,"mesh");
        require((I(h1)/h0).r<1.102,"slab width");
        require(M>30 && h0>0&&h0<h1&&h1<2&&bmid>0&&RR>=0,"domain");
        for(int i=1;i<N;i++)require(x[i]>x[i-1],"mesh order");
        for(double g:beta)require(g>=0&&g<=tau,"beta");
        require(beta[0]==beta[1]&&P[0]==P[1],"constant start");
        if(split)require(h0>=.09999&&h1<=.25&&x[2]>.5&&x[2]<.532,"single minimum");
        
        double last=*min_element(P.begin(),P.end());
        I L=ln(M)-1;
        for(int i=0;i<8;i++)L=ln(M)+ln(L)-1;
        I kappa=I(bmid)*L/(n*(1+I(h1)/M));
        if((kappa*M-2*RR-bmid-P.back()+last-tau*I(M)).l<=0||
            (kappa-theta-tau).l<=0){
            fprintf(stderr,"tail n%d h%g gap %g\n",n,h0,(kappa*M-bmid-P.back()+last-tau*I(M)).l);return false;
        }
        for(int i=1;i<N;++i){
            if(split&&i==2)continue;
            tiny=i==1;
            double top=4*(x[i]+2)*log(4*(x[i]+2))+2*U+8;
            I topH=I(top)+1-U;
            require(topH.l>x[i]+2&&(topH-ln(topH)*(I(x[i])+2)-U-1).l>0,"tail H");
            for(double m=0;m<top;){
                double mm=min(top,m*2+.05);
                if(!check(tiny?I((1+I(h0)/6).l,split?(2/(2-I(h1))).r:(I(x[1])/h0).r):I(x[i-1],x[i]),P[i-1],P[i],{m,mm}))return false;
                m=mm;
            }
        }
        return true;
    }
};
map<int,double>K,V;
void init(){
  ifstream f("../uniform-small/all.log");string line;
  while(getline(f,line)){
     istringstream row(line);
     int m;double a,b;if(!(row>>m>>a>>b))continue;
     int n=m+1;
     K[n]=max((I(a)/1000000000).l,((I(n)-I(1)/n)/ln(n)).l);V[m]=(I(b)/1000000000).r;
  }
}
int totalSlabs, boxes, attempts;
bool slab(int n,double h,double H,int dep=0){
    ++attempts;
    bool sep=n>=8&&n<90&&H<=.24;
    double tau=sep?(n<14?.04:n<19?.050:n<25?.06:n<32?.073:n<40?.080:n<49?.089:.086):
                   (n<8?.005:n<12?.025:n<19?.04:n<25?.060:n<33?.085:.10);
    double rr=sep?.16:0;
    Range A(n,K.at(n),V.at(n),h,H,tau,rr);
    double mg=A.propose();
    if(A.cover()){++totalSlabs;boxes+=A.passed;return true;}
    if(dep>=7){
        fprintf(stderr,"FAIL n%d h%.9g %.9g score%.6g R%.4g tau%.4g\n",n,h,H,mg,rr,tau);
        return false;
    }
    double v=(h+H)*.5;
    return slab(n,h,v,dep+1)&&slab(n,v,H,dep+1);
}
int main(int argc,char**argv){
 arithmetic_check();
 init();
 require(argc==3&&atoi(argv[1])<=atoi(argv[2]),"bounds");
 bool successful=true;
 for(int n=atoi(argv[1]);n<=atoi(argv[2]);++n){
    require(n>=2&&n<=423&&K.at(n)>2,"values");
    if(n==423) {
        require(V.at(n)<K.at(n),"relaxation bound");
        puts("PASS n423 by strict relaxation bound");
        continue;
    }
    require(V.at(n)>=K.at(n),"values");
    totalSlabs=boxes=attempts=0;
    double start=(I(1)/10).l,stop=(2-4/(I(V.at(n))+2)).r;
    bool pass=true;
    for(double lo=start;lo<stop;){
       double r=(n<8&&lo<.24?1.026:n<90?1.045:n<120?1.068:1.101);
       double hi=min(lo*r,stop);
       if(lo<.24)hi=min(hi,.24);
       if(!slab(n,lo,hi)){pass=false;successful=false;break;}
       lo=hi;
    }
    printf("%s n%d slabs%d boxes%d attempts%d\n",pass?"PASS":"FAIL",n,totalSlabs,boxes,attempts);fflush(stdout);
 }
 return !successful;
}

