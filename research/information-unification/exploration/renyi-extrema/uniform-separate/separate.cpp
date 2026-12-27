// Two-type comparison. See separate.md. Arithmetic from ../uniform-cone/pressure.cpp.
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
    double fu,fk,kap,K,U,h0,h1,b,bmid,c,tau,theta,M;
    bool upper=false;
    int JN;
    vector<double> vv[2],rv;
    vector<double>x,P,beta,y,rhoL;
    int N,B;
    Range(int nn,double k,double u,double l,double high,double kappa,double lower,double T):
        n(nn),kap(kappa),K(k),U(u),h0(l),h1(high),tau(T){
        double h=(l+high)*.5;
        double lowerk=(I(h1)-h0).r;
        b=K-2;bmid=b;c=bmid/n; B=0;
        double a=max(b+.5,lower);
        vector<double>v{lower};
        for(double r:{.01,.03,.065,.12,.2,.33,.5,.72,.88,1.,1.12,1.3,1.5,1.7,1.9,2.1,2.3,2.55,2.85,3.2,3.65,4.2,5.,6.,7.2,9.,12.,16.,22.,32.,53.,90.,150.,250.,400.,600.}){
            if(r*a>v.back())v.push_back(r*a);
        }
        for(int d:{0,1})for(double t:v){
          double r=d?2/(t+kap):h0/(t+lowerk);
          I R=d?2/(I(t)+kap):I(h0)/(I(t)+lowerk);
          for(int u:{0,1})vv[u].push_back(((I(t)-R*(u?h1:h0))/(1+R)).r);
          rv.push_back(R.r);x.push_back(t);y.push_back((t-r*h)/(1+r));rhoL.push_back(r);
        }
        N=x.size(); JN=N/2;M=x.back();
        theta=c*(log(M)+log(log(M))-1.5)-tau-.05;
        
        for(double t:x){beta.push_back(tau/pow(1+4*t/b,2));}
    }

    struct Lot{int i,j;double t,fee;};
    // Native proposals alone. Every strict sign is checked separately.
    double propose(){
        vector<Lot> lots;
        for(int i=0;i<N;i++)if(y[i]<b){
            for(int j=0;j<N;++j)if(y[j]>b)lots.push_back({i,j,(y[j]-b)/(y[j]-y[i]),0});
            lots.push_back({i,i,1,(b-y[i])*theta});
        }
        for(int j=0;j<N;++j)if(y[j]>=b)lots.push_back({j,j,1,0});
        vector<vector<double>> C(N,vector<double>(lots.size(),1.e100));
        double h=.5*(h0+h1);
        for(double m=0;m<2*M*log(M);m=m*1.06+.001){
            vector<double>J(N),T;
            double W0=gW(2-h,m),u0=gU(2-h,m);
            for(int i=0;i<N;++i)J[i]=(gW(x[i]+2,m)+rhoL[i]*W0)/(1+rhoL[i]);
            for(const auto& z:lots)T.push_back(1/(z.t*J[z.i]+(1-z.t)*J[z.j]));
            for(int i=0;i<N;++i){
                double H=gH(x[i],m),u=gU(x[i]+2,m);
                if(H-1-x[i]-m/(H-1)>W0/(1-u0)*1.0001)continue;
                double D=c*(H-u)*(H+u-x[i]-2)/(1+rhoL[i]);
                for(size_t j=0;j<T.size();j++)if(C[i][j]>D*T[j])C[i][j]=D*T[j];
            }
        }
        P.assign(N,0);
        double margin=0;
        for(int it=0;it<22;++it){
            vector<double>Q(N);
            margin=1.e100;
            for(int i=0;i<N;++i){
                double val=1e100;
                for(size_t j=0;j<lots.size();j++){
                    auto z=lots[j];
                    double v=P[z.i]-beta[z.i]*(y[i]-b);
                    double w=P[z.j]-beta[z.j]*(y[i]-b);
                    double opt=C[i][j]+z.t*v+(1-z.t)*w+z.fee;if(opt<val){val=opt;}
                }
                Q[i]=val-b-.012*max(0.,x[i]-2.1*b)-.18*c*max(0.,x[i]-5*b);
                if(i==N-1||i==JN-1)Q[i]=min(Q[i],*min_element(P.begin(),P.end())+theta*M-b);
                margin=min(margin,Q[i]-P[i]);
            }
             for(int i=0;i<N;++i)P[i]+=.8*(Q[i]-P[i]);
            double p=P[B];
            for(double &v:P)v-=p;
        }
        return margin;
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
            I W0=h==0?W(2,m):W(s.l,m);
            if(d){
                I z=1-low0(s.r,m);
                require(z.l>0&&W0.r>0,"pressure ratio");
                p.W0=(W0/z).r;
            }
            for(int l=0;l<N;++l){
                if(!d&&l<JN)Wy[l]=W((I(x[l])+2).l,m).r;
                p.J[d].push_back(((Wy[l%JN]+rv[l]*W0)/(1+I(rv[l]))).r);
            }
        }
        return p;
    }
    struct A {
        double g,z,b;
    };
    const static int MAX=256;
    bool corner(double xx,double p,double m[2],double D[2]){
        A r[2][MAX];int rr[2]={0,0};
        for(int j:{0,1}) {
            if(D[j]<=0)return false;
            auto& w=at(m[j]);
            for(int d:{0,1}){
                double h=d?h1:h0;I bh=I(K)-2;
                I R=I(fu)/(I(xx)+fk);
                I q=(1+R)*n/(bmid*I(D[j]));
                I X=(I(xx)-R*h)/(1+R);
                double T=hi(bmid+p),v=(X-bh).r;
                if(q.l<=0)return false;
                for(int l=0;l<N;++l){
                    double den=lo(bh.l-vv[d][l]);
                    double base=hi(hi(T-P[l])+hi(beta[l]*v));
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
            if(good)return isfinite(f)&&f>=0;
            f=(l0+h2)*.5;
        }
        return false;
    }


    bool leaf(I X,double p0,double p1,I m){
        ++count;
        if(count>200000)return false;
        I C=X;
        I hm=high0(C.l,m.l);
        if((m.l+I(1)-high0(C.r,m.r)-U).l>0)return true;
        if((hm-1-C.r-m.r/(hm-1)-at(m.r).W0).l>0)return true;
        double v=C.mid(),w=m.mid();
        I s=I(v)+2,H=high0(v,w);
        I un=low0(s.l,w); un.hull(low0(s.r,w));
        I G=(H-un)*(H+un-s);
        I dx=H*I(reduced(H.l).l,reduced(H.r).r)-H+un+un*(w+I(2)-2*un)/s,dm=H-un;
        I charge=dx*sq(I(X.r)-X.l)*fu/(4*(I(X.r)+fk+fu)*(I(X.l)+fk));
        double d[2][2];double M[2]={m.l,m.r},Y[2]={X.l,X.r};
        for(int i:{0,1})for(int j:{0,1})d[i][j]=(G+dx*(I(Y[i])-v)+dm*(I(M[j])-w)-charge).l;
        return corner(X.l,p0,M,d[0])&&corner(X.r,p1,M,d[1]);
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
        require(M>30 && h0>=0&&h0<h1&&h1<=.75&&bmid>0&&theta>0&&kap>=0&&x.front()==1,"domain");
        for(double g:beta)require(g>=0&&g<=tau,"beta");
        // P is affine in the multiplier offset. At fixed h, interpolate
        // beta in Y. Nondecreasing P then makes P concave in Y on each
        // interval. The two types have separate lists of knots.
        for(int i=0;i<N;++i){
            if(!isfinite(P[i]))return false;
            if(i>0&&i!=JN&&P[i]<P[i-1])return false;
        }
        double last=*min_element(P.begin(),P.end());
        I L=ln(M)-1;
        for(int i=0;i<8;i++)L=ln(M)+ln(L)-1;
        I kappa=I(bmid)*L/(n*(1+I(2)/M));
        if((kappa*M-bmid-max(P.back(),P[JN-1])+last-tau*I(M)).l<=0||
            (kappa-theta-tau).l<=0)return false;
        for(int i=1;i<N;++i){
            if(i==JN)continue;
            upper=i>=JN;
            fu=upper?2:h0; fk=upper?kap:(I(h1)-h0).r;
            require(x[i]>x[i-1],"mesh order");
            require(fu>=0&&fu<=2&&fk>=0,"type");
            double top=4*(x[i]+2)*log(4*(x[i]+2))+2*U+8;
            I topH=I(top)+1-U;
            require(topH.l>x[i]+2&&(topH-ln(topH)*(I(x[i])+2)-U-1).l>0,"tail H");
            for(double m=0;m<top;){
                double mm=min(top,m*2+.05);
                if(!check(I(x[i-1],x[i]),P[i-1],P[i],{m,mm}))return false;
                m=mm;
            }
        }
        return true;
    }
};
map<int,double>K;
void init(){
  ifstream f("../uniform-small/all.log");string line;
  while(getline(f,line)){
     istringstream row(line);
     int m;long long a,b;if(!(row>>m>>a>>b))continue;
     require(m>=1&&m<=423&&a>2000000000&&a<75000000000LL&&a<b&&b-a<=2,"input");
     int n=m+1;
     K[n]=max((I(static_cast<double>(a))/1000000000).l,((I(n)-I(1)/n)/ln(n)).l);
  }
}
struct Slab {double l,r,k;};
const Slab slabs[]={
 {0,.0625,1.75},{.0625,.125,1.59375},{.125,.25,1.25},
 {.25,.375,.9375},{.375,.5,.75},{.5,.625,.5},
 {.625,.6875,.3125},{.6875,.71875,.1875},{.71875,.75,.0625}
};
int accepted, leaves;
void verify(int n,Slab h,int depth=0){
    double t=n>=130?.045:n>=91?.085:h.l>=.375?.12:.15;
    for(double tau:{t,.12,.17,.08,.04}){
        Range A(n,K.at(n),75,h.l,h.r,h.k,1,tau);
        A.propose();
        if(A.cover()){
            leaves+=A.passed;++accepted;
            return;
        }
    }
    if(depth>=6){
        fprintf(stderr,"inconclusive n%d h%.10g %.10g\n",n,h.l,h.r);
        throw runtime_error("comparison");
    }
    double v=(h.l+h.r)/2;
    verify(n,{h.l,v,h.k},depth+1);
    verify(n,{v,h.r,h.k},depth+1);
}
int main(int argc,char**argv){
    arithmetic_check();
    init();
    require(argc==3&&atoi(argv[1])>=2&&atoi(argv[2])<=423&&atoi(argv[1])<=atoi(argv[2]),"bounds");
    puts("n slabs boxes");
    for(int n=atoi(argv[1]);n<=atoi(argv[2]);++n){
        accepted=leaves=0;
        double l=0;
        for(auto h:slabs){
           require(l==h.l&&h.r>l,"coverage");
           verify(n,h); l=h.r;
        }
        require(l==.75,"coverage end");
        printf("%d %d %d\n",n,accepted,leaves);fflush(stdout);
    }
    puts("PASS two-type comparison with nondecreasing potentials");
}
