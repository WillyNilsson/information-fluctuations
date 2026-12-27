// Conditional pressure comparison. Elementary enclosures adapted from ../uniform-separate/separate.cpp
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

// All dimensional and interval parameters returned here are exact binary64 points.
constexpr double shift=3, cut=3, zcap=1.72;
constexpr int MAX=110;
bool diag=false;
struct Range{
 int n,N;
 double K,m0,m1,m,c,tau,theta,h0,h1,floor,M,fac;
 bool neg;
 vector<double> s,P,b;
 Range(int nn,double k,double left,double right,double a,double d,double first,double skew):
 n(nn),K(k),m0(left),m1(right),tau(skew),h0(a),h1(d),floor(first),neg(a>=2){
   m=(m0+m1)*.5;c=m/n;
   s.push_back(floor);
   vector<double> xs{2.78,2.88,3.,3.2,3.25,3.3,3.36,3.45,3.57,3.7,3.84,3.95,4.25,4.55,4.7,4.81,4.92,5.08,5.25,5.85,6.6,7.8,9.,11.,13.5,16.3,20,25,30};
   for(double q:{.33,.5,.65,.76,.83,.9,.95,1.,1.05,1.10,1.18,1.27,1.39,1.55,1.76,2.,2.3,2.6,3.,3.5,4.3,5.2,6.5,8.,10.,13.,17.,23.,32.,45.,67.,95.,150.,225.,350.})
      xs.push_back(q*m);
   if(neg){
     double low=4.92,high=m1+1;
     for(int k=0;k<22;k++){
       double t=(low+high)*.5;
       double a=max(2.,2+t/2*(log(t/2)-1));
       if(a>h1||t>m1||(m1-2)*min(zcap,(m1-K)/(K-2+a))<t-2)high=t;
       else low=t;
     }
     for(double t:{.33,.42,.49,.56,.63,.7,.76,.82,.87,.91,.945,.98,1.005,1.025,1.1})
       if(t*low>6)xs.push_back(t*low);
   }
   sort(xs.begin(),xs.end());
   for(double t:xs)if(t>s.back())s.push_back(t);
   N=s.size();M=s.back();
   for(double t:s)b.push_back(tau/pow(1+3*t/m,2));
   // fac*(l+200) dominates the pressure at large s without a shift.
   fac=(I(1)+(I(m1)-K)/(I(K)+h0-2)).r;
   theta=(c/fac)*(log(M)+log(log(M))-1.6)-tau-.14;
 }
 double hyp(double S,double U){
   if(U==0)return S;
   double r=U/S;
   return S*pow(1-r,2)/(1-r+r*log(r));
 }
 // Proposals only.
 double prop_extra(double z,int j,double m){
   if(neg&&m0>2.7*K+1.7*(h0-2))return m-K+zcap*max(0.,z+1+j-K);
   auto v=[&](double h){return (gW(max(0.,2-h),z)+max(0.,h-2)+
       (neg?0:j*(1-gU(2-h1,z))))/(K+h-2);};
   return (m-K)*(max(v(h0),v(h1))+(neg?j/(K+h0-2):0.));
 }
 vector<double> P0;
 struct Mix{int i,j;double t,fee;};
 double propose(double m){
   double ref=this->m;
   vector<Mix> mixes;
   for(int i=0;i<N;i++){
     if(s[i]>=m)mixes.push_back({i,i,1.,0.});
     else {
       mixes.push_back({i,i,1.,theta*(m-s[i])});
       for(int j=i+1;j<N;j++)if(s[j]>m)
           mixes.push_back({i,j,(s[j]-m)/(s[j]-s[i]),0.});
     }
   }
   vector<vector<double>> C(N,vector<double>(mixes.size(),1.e19));
   if(neg)for(int i=0;i<N;i++)if(s[i]>=4.92){
     double a=max(h0,2+s[i]/2*(log(s[i]/2)-1));
     if(a>1.09*h1+.16)continue;
     double Z=min(zcap,(m-K)/(K-2+a));
     if(1.09*(m1-2)*min(zcap,(m1-K)/(K-2+a))<s[i]-2.75)continue;
     fill(C[i].begin(),C[i].end(),c*(s[i]-1)/Z);
   }
   for(double l=0;l<=2*M*log(M);l=l<cut?min(cut,1.04*l+.012):(l==cut?l+.0001:1.04*l+.001)){
     double H0=max(0.,2-h0),U=gU(H0,l);
     double w=gW(max(0.,2-h1),l)+max(0.,h1-2);
     double Q=w/(1-gU(max(0.,2-h1),l));
     double j=l<=cut?shift:0;
     double extra=prop_extra(l,j,m);
     vector<double>J(N),T;
     for(int i=0;i<N;i++)J[i]=gW(s[i],l)+j*(1-gU(s[i],l))+extra;
     for(auto y:mixes)T.push_back(1/(y.t*J[y.i]+(1-y.t)*J[y.j]));
     for(int i=0;i<N;i++){
       double H=gH(s[i]-2,l),u=gU(s[i],l);
       if(H+1-s[i]-l/(H-1)>Q+.05||s[i]>(hyp(H,U)+.04))continue;
       double d=c*(H-u)*(H+u-s[i]+j);
       for(size_t a=0;a<mixes.size();a++)C[i][a]=min(C[i][a],d*T[a]);
     }
   }
   P.assign(N,0.);
   double margin=0;
   for(int it=0;it<27;it++){
     vector<double>Q(N);
     margin=1e15;
     for(int i=0;i<N;i++){
       double p=1e17;
       for(size_t a=0;a<mixes.size();a++){
         auto y=mixes[a];
         double v=P[y.i]+b[y.i]*(m-s[i]);
         double w=P[y.j]+b[y.j]*(m-s[i]);
         p=min(p,C[i][a]+y.t*v+(1-y.t)*w+y.fee);
       }
       Q[i]=p-ref-.008*max(0.,s[i]-1.7*m)-.21*c/fac*max(0.,s[i]-4.5*m);
       if(i==N-1)Q[i]=min(Q[i],*min_element(P.begin(),P.end())+theta*s[i]-ref);
       margin=min(margin,Q[i]-P[i]);
     }
     for(int i=0;i<N;i++)P[i]+=.74*(Q[i]-P[i]);
     double p=P.front();for(auto&v:P)v-=p;
   }
   return margin;
 }

 struct Column{
   double W[MAX],z[MAX],dz[MAX],uz[MAX],ratio,org,rate,z0,lb,ub;
 };
 map<double,Column> cache;
 const Column& at(double l){
   auto p=cache.find(l);
   if(p!=cache.end())return p->second;
   auto& v=cache[l];
   for(int i=0;i<N;i++){
     I z=1-low0(s[i],l);
     v.z[i]=z.r; I u=1-z,der=u/(s[i]-2*u);v.dz[i]=der.r;v.uz[i]=der.l;
     v.W[i]=(I(l)+(2-I(s[i])-z)*z).r;
   }
   auto F=[&](double h){
     if(h>=2)return (I(l)+h-1)/(I(K)+h-2);
     I t=2-I(h);
     return W(t.l,l)/(I(K)+h-2);
   };
   I lowRate=F(h0), highRate=F(h1);
   v.rate=max(lowRate.r,highRate.r);
   I bot=2-I(h1),top=2-I(h0);
   I z=neg?I(1):1-low0(max(0.,bot.l),l);
   v.z0=z.r;I u=1-z; I der=h1<2?u/(bot.l-2*u):I(0);v.lb=der.l;v.ub=der.r;
   I zmin=neg?I(1):1-low0(max(0.,bot.r),l);
   v.ratio=(highRate*(I(K)+h1-2)/zmin).r;
   v.org=neg?0:low0(top.r,l).r;
   return v;
 }
 long long pass=0,calls=0;
 struct A{double g,z,b;};
 bool prove(A r[2][2*MAX]){
   int rr[2]={N*2,N*2};
        double l0=0,h2=1e30,f=m;
        for(int step=0;step<24;++step){
            bool good=true;
            for(int j:{0,1}){
                double ll=0,hh=theta;
                A left{},right{};
                bool zero=false;
                double bot[2]={0,0},top[2]={theta,theta};
                A ar[2]{},al[2]{};
                for(int l=0;l<rr[j];++l){
                    int t=l>=N;
                    A a=r[j][l];double z=a.z+f*(f*a.g-2);
                    if(a.b>0){
                        if(z>bot[t]*a.b){bot[t]=z/a.b;al[t]=a;}
                    }else if(a.b<0){
                        if(z>top[t]*a.b){top[t]=z/a.b;ar[t]=a;}
                    }else if(z>=0){left=a;zero=true;break;}
                }
                if(!zero&&bot[0]<top[0]&&bot[1]<top[1]&&bot[1]<top[0]){
                    double a0=(max(bot[0],bot[1])+top[0])*.5;
                    double a1=(bot[1]+min(a0,top[1]))*.5;
                    if(!(f>0&&a0>=a1&&a1>=0&&a0<=theta))return false;
                    double A1=lo(2*f),A2=hi(f*f);
                    for(int l=0;l<rr[j];++l){
                        A a=r[j][l];
                        if(lo(lo(lo(A1-hi(A2*a.g))-a.z)+lo((l>=N?a1:a0)*a.b))<=0)return false;
                    }
                    continue;
                }
                if(!zero){
                   int b=bot[0]>=top[0]?0:1,t=bot[1]>=top[1]&&b==1?1:0;
                   ll=bot[b];hh=top[t];left=al[b];right=ar[t];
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

 struct Pair{double a,b;};
 bool corner(double x,Pair p,I L,double j,double d0,double d1,double miss=0){
    if(d0<=0||d1<=0)return false;
    A a[2][MAX*2];
    const auto& r=at(L.r);
    const auto& wl=at(L.l);
    double correction=j?((I(L.r)-L.l)/4).r:0;
    for(int h:{0,1}){
      double l=h?L.r:L.l;
      const auto& w=at(l);
      double q=(I(n)/(m*I(h?d1:d0))).r;
      int k=0;
      for(double m_:{m0,m1}){
         I ex;
         if(miss){
           ex=miss<0?I(zcap):(I(m_)-K)/miss;
         }else if(neg&&m0>2.7*K+1.7*(h0-2)){
           ex=I(m_)-K+I(zcap)*max(0.,(I(l)+1+j-K).r);
         }else{
           ex=(I(m_)-K)*(I(w.rate)+I(j)*(I(w.z0)+I(correction)*(I(wl.ub)-r.lb))/(I(K)+h0-2));
         }
         double offset=hi(x-m_),p0=hi(m+(m_==m0?p.a:p.b));
         const auto& T=m_==m0?P0:P;
         for(int i=0;i<N;i++){
            double W=miss?ex.r:hi(hi(w.W[i]+hi(j*hi(w.z[i]+hi(correction*max(0.,hi(wl.dz[i]-r.uz[i]))))))+ex.r);
            double g=hi(q*W);
            double t=hi(hi(p0-T[i])+hi(b[i]*offset));
            a[h][k++]={g,t,lo(m_-s[i])};
         }
      }
    }
    return prove(a);
 }

 bool box(I X,Pair p0,Pair p1,I L,double j,int depth=0){
   if(++calls>150000)return false;
   if(depth>32){
     if(diag)printf("bad n%d s%.10g l%.10g m[%.6g %.6g] j%.3g h[%.6g %.6g]\n",n,X.l,L.l,m0,m1,j,h0,h1);
     return false;
   }
   I G=I(0),dX,dL;
   double v=X.mid(),w=L.mid(),d[2][2];
   if(j<0){
     if(X.r<4.92)return true;
     I t=I(X.l)/2;
     double need=max(h0,(t*(ln(t)-1)+2).l);
     if(need>h1)return true;
     double z=min(zcap,((I(m1)-K)/(I(K)+need-2)).r);
     if(((I(m1)-2)*z+2).r<X.l)return true;
     z=(I(K)+need-2).l;if((I(m)-K).l>=hi(z*zcap))z=-1;
     double a=lo(X.l-1),b1=lo(X.r-1);
     if(corner(X.l,p0,L,0,a,a,z)&&corner(X.r,p1,L,0,b1,b1,z)){
       ++pass;return true;
     }
   }else{
     auto H0=[](double s,double l){
       I x=I(s)-2;I y=high0(x.l,l);y.hull(high0(x.r,l));return y;};
     I Hlo=H0(X.l,L.l),Hhi=H0(X.r,L.r);
     if((I(L.l)+1-Hhi-70).l>0)return true;
     if((Hlo+1-X.r-L.r/(Hlo-1)-at(L.r).ratio).l>0)return true;
     I u0=at(L.l).org,Y=Hhi-u0;
     if(u0.r==0){
       if(Hhi.r<X.l)return true;
     }else{
       I aux=Y-u0*ln(Hhi/u0);
       if((aux*X.l-sq(Y)).l>0)return true;
     }
     I H=H0(v,w),u=low0(v,w);
     G=(H-u)*(H+u-v);
     dX=H*I(reduced(H.l).l,reduced(H.r).r)-H+u+u*(I(w)+2-2*u)/v;
     dL=H-u;
     
     double xx[2]={X.l,X.r},ll[2]={L.l,L.r};
     for(int a:{0,1}) {
       I Y=0,rate=0;
       if(j){
         I hl=H0(X.l,ll[a]),hr=H0(X.r,ll[a]),ul=low0(X.l,ll[a]),ur=low0(X.r,ll[a]);
         Y=hl-ul;
         I low=I(ul.l,ur.r);
         rate=(ln(hl)/(2-X.l/hr)).l-((low*(I(ll[a])+2-2*low)/X.l)/(X.l-2*low));
       }
       for(int i:{0,1})d[i][a]=(G+dX*(I(xx[i])-v)+dL*(I(ll[a])-w)+j*(Y+rate*(I(xx[i])-X.l))).l;
     }
     if(corner(X.l,p0,L,j,d[0][0],d[0][1])&&corner(X.r,p1,L,j,d[1][0],d[1][1])){
       ++pass;return true;
     }
   }
   if(j<0||(X.width()/(X.l-1.6)>L.width()/(.15+L.l)*.77)){
     double w2=X.mid();
     I t=(I(w2)-X.l)/(I(X.r)-X.l);
     Pair p{((1-t)*p0.a+t*p1.a).r,((1-t)*p0.b+t*p1.b).r};
     return box({X.l,w2},p0,p,L,j,depth+1)&&box({w2,X.r},p,p1,L,j,depth+1);
   }
   return box(X,p0,p1,{L.l,w},j,depth+1)&&box(X,p0,p1,{w,L.r},j,depth+1);
 }

 bool cover(){
   require(N<=MAX&&floor>2.65&&h0>=.75&&h1>=h0&&m0>K&&K>2&&m1>=m0,"parameters");
   require(neg||h1<=2,"h slab");
   require(M>=750 && M>m1,"tail");
   if(theta<=0)return false;
   for(double v:b)require(0<=v&&v<=tau,"beta");
   for(double v:P)require(isfinite(v),"P");
   double bottom=*min_element(P.begin(),P.end());
   I t=ln(M)-1-200/I(M);
   for(int i=0;i<8;i++)t=ln(M)+ln(t)-1-200/I(M);
   I gain=I(m)*t/(n*I(fac));
   for(double v:P0)require(isfinite(v),"P0");
   bottom=min(bottom,*min_element(P0.begin(),P0.end()));
   if((gain-tau-theta).l<=0||(M*(gain-tau)-m-max(P.back(),P0.back())+bottom).l<=0)return false;
   for(int i=1;i<N;i++){
     double x=s[i];require(s[i-1]<x,"sorted");
     double top=4*x*log(4*x)+160;
     I H=I(top)+1-70;
     require(H.l>x&&(H-x*ln(H)-71).l>0,"price ceiling");
     I y={s[i-1],s[i]};
     if(neg&&!box(y,{P0[i-1],P[i-1]},{P0[i],P[i]},0,-1.))return false;
     for(double l=0;l<top;){
       double v=min(top,l<cut?min(cut,1.8*l+.15):l*2.15);
       if(!box(y,{P0[i-1],P[i-1]},{P0[i],P[i]},{l,v},l<cut?shift:0))return false;
       l=v;
     }
   }
   return true;
 }
};

map<int,double>K;
void init(){
  map<int,double> O;
  ifstream f("../uniform-small/all.log");string line;
  while(getline(f,line)){
     istringstream row(line);
     int m;double a,b;if(!(row>>m>>a>>b))continue;
     int n=m+1;
     require(a>2e9 && b-a>0 && b-a<=2 && b<7e10,"slope input");
     O[n]=(I(b)/1000000000).r;
     K[n]=max((I(a)/1000000000).l,((I(n)-I(1)/n)/ln(n)).l);
  }
  require(K.size()==423,"targets");
  for(int n=2;n<=423;n++){
    double u=n==423?((I(n)-I(1)/n)/ln(n)).r:O.at(n+1);
    require(u<70&&u<(I(K.at(n))+1).l,"dimension upper");
  }
}
int accepted;
long long visits,leaves;
double pricefloor(double h){
   I w=h<2?W((2-I(h)).r,0):I(h)-1;
   double d=2.66;
   for(double t=d;t<100;t*=1.005){
      I R=high0((I(t)-2).r,0)-1;
      if(((I(t)-2)*R*(R+2-t)-I(h)*w).r>=0)break;
      d=t;
   }
   I R=high0((I(d)-2).r,0)-1;
   require(((I(d)-2)*R*(R+2-d)-I(h)*w).r<0,"floor");
   return d;
}
int deep=0;
void verify(int n,double m0,double m1,double h0,double h1,double first,int depth=0){
   if(m1<(I(K.at(n))+h0).l)return;
   double hh=min(h1,(I(m1)-K.at(n)).r);
   if(hh<h0)return;
   for(double tau:{n>180?.04:n>90?.07:.105, .17, .04, .25, 0.}){
      Range r(n,K.at(n),m0,m1,h0,hh,first,tau);
      double est=r.propose(m0);r.P0=r.P;est=min(est,r.propose(m1));
      bool pass=r.cover();
      visits+=r.calls;
      if(diag)printf("m%.6g..%.6g h%.3g..%.3g floor%.5g tau%.3g proposal %.8g calls %lld pass %d\n",m0,m1,h0,hh,first,tau,est,r.calls,int(pass));
      if(pass){
        leaves+=r.pass;++accepted;deep=max(depth,deep);return;
      }
      if(depth<5)break;
   }
   if(depth>10){
      printf("FAIL n%d mean [%.12g,%.12g] h[%.10g,%.10g]\n",n,m0,m1,h0,hh);
      throw runtime_error("unresolved");
   }
   double mid=(m0+m1)*.5;
   verify(n,m0,mid,h0,h1,first,depth+1);
   verify(n,mid,m1,h0,h1,first,depth+1);
}
int main(int argc,char**argv){
   arithmetic_check();setbuf(stdout,nullptr);init();
   int l=argc>1?atoi(argv[1]):2,r=argc>2?atoi(argv[2]):423;
   diag=argc>3;
   require(l>=2&&r<=423&&l<=r,"n range");
   vector<double> hh{.75,.875,1.125,1.5,2.,5.,12.,32.,200.};
   for(int n=l;n<=r;n++){
     accepted=0;deep=0;visits=leaves=0;
     double k=K.at(n);
     for(size_t i=1;i<hh.size();i++){
        double h=hh[i-1],first=pricefloor(h);
        double top=((I(k)+1)*(h>=2?6:3)).r;
        for(double mean=(I(k)+h).l;mean<top;){
            double me=min(top,mean*1.085);
            verify(n,mean,me,h,hh[i],first);mean=me;
        }
     }
     printf("PASS n %d, slabs %d, depth %d, leaves %lld, calls %lld\n",n,accepted,deep,leaves,visits);
   }
}

