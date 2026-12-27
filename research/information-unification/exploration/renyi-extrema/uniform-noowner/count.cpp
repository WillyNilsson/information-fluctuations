// Price test for nonpositive extras. Based on uniform-owner/owner.cpp.
// See nonpositive.md and the partner-coordinate argument therein.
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
double gamma0;
bool fine=false;
double cap(double h,double y){
    I kap=I(h)*(1+I(h)*gamma0);
    return (I(y)/(I(y)+kap)).l;
}
const double Rmin=.039999999;

bool diag=false;
struct Range {
    int n;
    double floorprice=.049999999;
    double leftx,rightx,pLeft,pRight,fk,K,U,h0,h1,b,bmid,c,tau,theta,M;
    bool upper=false;
    int JN;
    vector<double> vv[2],rv;
    vector<double>x,P,beta,y,rhoL,chi;
    int N,B;
    Range(int nn,double k,double l,double high,double T): n(nn),K(k),U(75),h0(l),h1(high),tau(T){
        double h=l, lower=(I(l)+Rmin).l;
        fk=(I(high)-l).r;
        b=K-2;bmid=b;c=bmid/n; B=0;
        double a=max(b+.5,lower);
        vector<double>v{lower};
        for(double r:{.01,.03,.065,.12,.2,.33,.5,.72,.88,1.,1.12,1.3,1.5,1.7,1.9,2.1,2.3,2.55,2.85,3.2,3.65,4.2,5.,6.,7.2,9.,12.,16.,22.,32.,53.,90.,150.,250.,400.,600.}){
            if(r*a>v.back())v.push_back(r*a);
        }
        if(n<125||fine)for(double t:{.39,.58,.77,.94,1.23,1.7,2.1,3.,4.})if(t>lower)v.push_back(t);
        double turn=(I(h1)+Rmin).l;
        require(turn>=lower&&lower>0,"abscissa");
        v.push_back(turn);
        if(n<125||fine)for(double r:{.16,.26,.41,.61,.8,.94,1.06,1.21,1.4,1.6,1.8,2.,2.2,2.42,2.7})if(r*a>lower)v.push_back(r*a);
        if(fine){
            for(double t:{1.08,1.44,2.45,5.2})if(t>lower)v.push_back(t);
            for(double r:{3.02,3.4,3.89})if(r*a>lower)v.push_back(r*a);
        }
        sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
        
        for(int d:{0,1})for(double t:v){
          double ps=d?cap(h1,t):0;
          I Rho=d?(1-I(ps))/ps:I(h0)/(I(t)+fk);
          double r=Rho.mid();
          for(int u:{0,1})vv[u].push_back(((I(t)-Rho*(u?h1:h0))/(1+Rho)).r);
          chi.push_back(ps);rv.push_back(Rho.r);x.push_back(t);y.push_back((t-r*h)/(1+r));rhoL.push_back(r);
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
        double h=h1;
        for(double m=floorprice;m<2*M*log(M);m=m*(fine?1.035:1.047)+(fine?.0003:.0005)){
            vector<double>J(N),T;
            double W0=gW(2-h,m),u0=gU(2-h,m);
            for(int i=0;i<N;++i)J[i]=(gW(x[i]+2,m)+rhoL[i]*W0)/(1+rhoL[i]);
            for(const auto& z:lots)T.push_back(1/(z.t*J[z.i]+(1-z.t)*J[z.j]));
            for(int i=0;i<N;++i){
                double H=gH(x[i],m),u=gU(x[i]+2,m);
                if(H-1-x[i]-m/(H-1)>W0/(1-u0)*1.0001)continue;
                double Y=H-u0;
                if((x[i]+2)*(Y-u0*log(H/max(1e-250,u0)))>Y*Y*1.002)continue;
                double D=c*(H-u)*(H+u-x[i]-2)/(1+rhoL[i]);
                for(size_t j=0;j<T.size();j++)if(C[i][j]>D*T[j])C[i][j]=D*T[j];
            }
        }
        P.assign(N,0);
        double margin=0;
        for(int it=0;it<(fine?27:20);++it){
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
                Q[i]=val-b-.0015*max(0.,x[i]-2.65*b)-.12*c*max(0.,x[i]-4.75*b);
                if(i==N-1||i==JN-1)Q[i]=min(Q[i],*min_element(P.begin(),P.end())+theta*M-b);
                margin=min(margin,Q[i]-P[i]);
            }
             for(int i=0;i<N;++i)P[i]+=.8*(Q[i]-P[i]);
            double p=P[B];
            for(double &v:P)v-=p;
        }
        for(int i=N-2;i>=0;--i)if(i!=JN-1)P[i]=min(P[i],P[i+1]);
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
    const static int MAX=440;
    I psi(double xx) const{
        if(!upper)return (I(xx)+fk)/(I(xx)+fk+h0);
        if(xx==leftx)return pLeft;
        if(xx==rightx)return pRight;
        return pLeft+(I(pRight)-pLeft)*((I(xx)-leftx)/(I(rightx)-leftx));
    }
    bool corner(double xx,double p,double m[2],double D[2]){
        A r[2][MAX];int rr[2]={0,0};
        for(int j:{0,1}) {
            if(D[j]<=0)return false;
            auto& w=at(m[j]);
            for(int d:{0,1}){
                double h=d?h1:h0;I bh=I(K)-2;
                I ps=psi(xx);
                I q=I(n)/(ps*bmid*I(D[j]));
                I X=(I(xx)+h)*ps-h;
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
            if(good){require(f>=0&&isfinite(f),"slope");return true;}
            f=(l0+h2)*.5;
        }
        return false;
    }


    bool leaf(I X,double p0,double p1,I m){
        ++count;
        if(count>25000)return false;
        I C=X;
        I hm=high0(C.l,m.l);
        if((m.l+I(1)-high0(C.r,m.r)-U).l>0)return true;
        if((hm-1-C.r-m.r/(hm-1)-at(m.r).W0).l>0)return true;
        I H1=high0(C.r,m.r),u0=low0((2-I(h0)).r,m.l).r;
        if(u0.r>0){
            I Y=H1-u0;
            if(((I(C.l)+2)*(Y-u0*ln(H1/u0))-sq(Y)).l>0)return true;
        }
        double v=C.mid(),w=m.mid();
        I s=I(v)+2,H=high0(v,w);
        I un=low0(s.l,w); un.hull(low0(s.r,w));
        I G=(H-un)*(H+un-s);
        I dx=H*I(reduced(H.l).l,reduced(H.r).r)-H+un+un*(w+I(2)-2*un)/s,dm=H-un;
        I charge=dx*(I(X.r)-X.l)*(psi(X.r)-psi(X.l))/(4*psi(X.l));
        double d[2][2];double M[2]={m.l,m.r},Y[2]={X.l,X.r};
        for(int i:{0,1})for(int j:{0,1})d[i][j]=(G+dx*(I(Y[i])-v)+dm*(I(M[j])-w)-charge).l;
        return corner(X.l,p0,M,d[0])&&corner(X.r,p1,M,d[1]);
    }
    bool check(I X,double p0,double p1,I m,int depth=0){
        if(leaf(X,p0,p1,m)){++passed;return true;}
        if(depth>32||count>25000){if(diag)fprintf(stderr,"bad n%d h%.5g %.5g up%d x%.8g m%.8g count%d\n",n,h0,h1,upper,X.l,m.l,count);return false;}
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
        require(M>30 && h0>=0&&h0<h1&&h1<=.75&&bmid>0&&theta>0&&x.front()>0&&floorprice>0,"domain");
        for(double g:beta)require(g>=0&&g<=tau,"beta");
        require((chi.back()*(I(M)+2)-M).l>0&&chi.back()<=1,"tail");
        double last=*min_element(P.begin(),P.end());
        I L=ln(M)-1;
        for(int i=0;i<8;i++)L=ln(M)+ln(L)-1;
        I kappa=I(bmid)*L/(n*(1+I(2)/M));
        if((kappa*M-bmid-max(P.back(),P[JN-1])+last-tau*I(M)).l<=0||
            (kappa-theta-tau).l<=0)return false;
        for(int i=1;i<N;++i){
            if(i==JN)continue;
            upper=i>=JN;
            leftx=x[i-1];rightx=x[i];pLeft=chi[i-1];pRight=chi[i];
            require(x[i]>x[i-1]&&P[i]>=P[i-1],"mesh order");
            if(upper)require(pLeft>0&&pRight>=pLeft,"psi");
            double top=4*(x[i]+2)*log(4*(x[i]+2))+2*U+8;
            I topH=I(top)+1-U;
            require(topH.l>x[i]+2&&(topH-ln(topH)*(I(x[i])+2)-U-1).l>0,"tail H");
            for(double m=floorprice;m<top;){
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
int steps=0,slabs=0,maxdepth=0,attempt=0;
long long calls=0;
bool slab(int n,double left,double right,int depth=0){
  if(depth>10){printf("unresolved %d %.10f %.10f\n",n,left,right);return false;}
  double base=n<=6?0:n<=13?.033:n<=18?.052:n<=25?.062:n<=46?.072:n<=60?.074:n<=90?.069:n<=220?.073:.092;
  double t=base+min(.039,.086*left);
  if(n<=6)t=0;
  fine=depth>=2;
  vector<double>ts={t};
  if(n>130)ts.push_back(0.);
  if(n>=180)swap(ts[0],ts[1]);
  if(depth>=1||right-left<.021)ts.insert(ts.end(),{t+.011,max(0.,t-.012),t+.02});
  if(depth>=4||right-left<.003)
    ts.insert(ts.end(),{.0,.04,.055,.062,.066,.069,.072,.076,.08,.085,.09,.095,.105,.115,.125,.14,.16,.18,.2});
  for(auto tau:ts){
    ++attempt;
    Range A(n,K.at(n),left,right,tau);
    double margin=A.propose();
    if(margin<-.00001&&depth<5)continue;
    if(A.cover()){
        ++slabs;steps+=A.passed;calls+=A.count;
        maxdepth=max(depth,maxdepth);
        if(diag)printf("  %d %.6g %.6g t%.4g gap%.5g boxes%d\n",n,left,right,tau,margin,A.passed);
        return true;
    }
  }
  double mid=.5*(left+right);
  return slab(n,left,mid,depth+1)&&slab(n,mid,right,depth+1);
}
int main(int argc,char**argv){
 arithmetic_check();init();setbuf(stdout,nullptr);
 int n0=argc>1?atoi(argv[1]):2,n1=argc>2?atoi(argv[2]):423;
 require(2<=n0&&n0<=n1&&n1<=423,"requested range");
 diag=argc>3;
 int shift[5]={300,375,500,625,750},mul[4]={38,48,55,64};
 for(int n=n0;n<=n1;++n){
  steps=slabs=maxdepth=attempt=0;calls=0;
  for(int j=0;j<4;++j){
    gamma0=(I(mul[j])/100).r;
    int parts=(n<=6 ? (j==0?4:j==1?4:j==2?2:1) :
               n<40 ? (j==0?4:j==1?8:j==2?6:4) :
               n<78 ? (j==0?4:j==1?7:j==2?5:4) :
               n<95 ? (j==0?3:j==1?4:j==2?4:3) :
               n<125 ? (j==0?2:j==1?3:j==2?2:2) :
               n<168 ? (j==0?1:j==1?2:2) : 1);
    auto point=[&](int i){return I((parts-i)*shift[j]+i*shift[j+1])/(1000*parts);};
    for(int i=0;i<parts;++i)
      if(!slab(n,point(i).l,min(.75,point(i+1).r)))return 1;
  }
  printf("PASS n %d, slabs %d, depth %d, boxes %d, calls %lld, proposals %d\n",n,slabs,maxdepth,steps,calls,attempt);
 }
}
