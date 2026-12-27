#define NO_FINITE_MAIN
#include "finite.cpp"
#undef NO_FINITE_MAIN
double h=1.4000001,Min=.2;
struct Row{
 double t;
 I p,r,e;
};
vector<Row> xbase,xdense,xfirst;
Row xmix(Row a,Row b,double t){
 I r=(I(t)-a.t)/(I(b.t)-a.t);
 return {t,a.p+r*(b.p-a.p),a.r+r*(b.r-a.r),a.e+r*(b.e-a.e)};
}
Row xknot(double t){
 if(t==xbase[0].t)return xbase[0];
 require(t>xbase[0].t,"knot");
 for(int i=1;i<(int)xbase.size();i++)if(t<=xbase[i].t){
   if(t==xbase[i].t)return xbase[i];
   return xmix(xbase[i-1],xbase[i],t);
 }
 throw runtime_error("last knot");
}
struct xPair{Row t; double J[2];};
struct xMesh{vector<xPair> values;};
map<pair<double,double>,xMesh> xcache;
I gap;
void setupLow(istream& tab){
 LL b,th,g;int n;
 tab>>k>>b>>n>>th>>g;
 require(tab&&k>=7&&k<=69&&n>=5&&n<1000&&g>=0&&g<100000000,"input");
 gap=raw(g); Price=6; Shift=4;
 witness=b;K=I(b)/1000000000;c=K/(k+1);thetaTail=raw(th);
 xbase.clear();xfirst.clear();xdense.clear();xcache.clear();info.clear();
 for(int i=0;i<n;i++){
   LL t,p,r,ee;tab>>t>>p>>ee>>r;
   require(tab&&abs(double(t))<1.e14&&abs(double(p))<1.e14&&abs(double(r))<1.e14&&abs(double(ee))<1.e14,"bounds");
   Row v{raw(t),raw(p),raw(r),raw(ee)};
   require(min(v.e.l,v.p.l)>=-Q(351,100).l&&v.r.l>=0&&v.r.r<=bmax.l,"potential bounds");
   require(i?v.t>xbase.back().t:(v.t==raw(2400000000)),"increasing");
   xbase.push_back(v);
 }
 M=xbase.back().t;
 require(M>=120&&M<1310&&K.l>=Q(39,10).r&&K.r<41&&c.l>Q(18,100).r&&thetaTail.l>0&&thetaTail.r<Q(17,10).l,"ranges");
 for(auto v:xbase)require(max(v.e.r,v.p.r)<=(thetaTail*M+Q(1,10000)).l,"maximum");
 vector<double> xknots;
 for(auto v:xbase)xknots.push_back(v.t);
 for(double t=2.4375;t<=5;t+=Width)xknots.push_back(t);
 sort(xknots.begin(),xknots.end());xknots.erase(unique(xknots.begin(),xknots.end()),xknots.end());
 for(double t:xknots)xdense.push_back(xknot(t));
 xfirst=xbase;
}
const xMesh& lowxMesh(I price){
 auto key=make_pair(price.l,price.r);
 auto it=xcache.find(key);
 if(it!=xcache.end())return it->second;
 xMesh& out=xcache[key];
 bool shifted=price.r<=Price;
 const auto& nodes=shifted?xdense:xbase;
 for(auto row:nodes){
   xPair p{row,{0,0}};
   double t=row.t;
   bool extra=(shifted&&t<=((I(price.r)+4)/2+Width).r);
   if(!extra&&none_of(xbase.begin(),xbase.end(),[&](Row m){return m.t==t;}))continue;
   LowInfo m=shifted?eval(t,price.mid()):LowInfo{};
   for(int i=0;i<2;i++){
     double l=i?price.r:price.l;
     I J=eval(t,l).W;
     if(shifted)J=J+Shift*(m.z+m.dz*(I(l)-price.mid()))+(extra?Width*Width:0.);
     p.J[i]=max(0.,J.r);
   }
   out.values.push_back(p);
 }
 return out;
}
struct End{
 I hwt;
 I Kt,off,pp;
 double kk,oo,pr;
};
struct Side{
 End b[2];
 double low[2];
};
struct Uset{
 I un;
 vector<Side> sides;
 Uset(I range,I price,double lo,double hi):un(range){
   I center=range.mid()*K;
   double h=hi;
   int n=price.r<=Price?max(1,int(ceil((h-lo)*8))):1;
   sides.resize(n+1);
   double last=lo;
   for(int q=0;q<=n;q++){
     auto &side=sides[q];
     double g=q==n?h:lo+(h-lo)*q/n;
     if(q&&price.r<=Price)require(g>=last&&sqr(I(g)-last).r<Q(16,1000).l,"low spacing");
     last=g;
     I den=K-g;
     for(int i=0;i<2;i++){
       I u=K*(i?range.r:range.l);
       auto &b=side.b[i];
       b.hwt=I(i?range.r:range.l)/I(1.72);b.Kt=K+u;b.off=u*g/den;
       b.pp=(sqr(center)+u*den)/sqr(den+center);
       require(b.pp.r<1,"proportion");
       b.kk=b.Kt.mid();b.oo=b.off.mid();b.pr=b.pp.mid();
       double l=i?price.r:price.l;

       auto m=eval(g,price.mid());
       I z=m.z+m.dz*(I(l)-price.mid())+Q(2,1000);
       side.low[i]=(eval(g,l).W+(price.r<=Price?Shift*z:0)).r;
     }
   }
 }
};
struct Pol{
 double a,b,g;
 double at(double f) const {return a+f*(2*b+g*f);}
};
Pol operator-(const Pol &a,const Pol &b){return {a.a-b.a,a.b-b.b,a.g-b.g};}
// Native proposal by intersections of quadratic restrictions on f.
bool trial(Row s,const xMesh& mesh,I D0,I D1,const Uset& range){
 if(D0.l<=0||D1.l<=0)return false;
 double l=0,r=1.e12;
 const double margin=.000001;
 auto cut=[&](Pol p){
    double b=p.a-margin,g=-p.g;
    if(g<=0){
      if(p.b==0)return b>0;
      l=max(l,-b/(2*p.b));return l<r;
    }
    if(p.b*p.b+g*b<=0)return false;
    double m=p.b+sqrt(p.b*p.b+g*b);
    l=max(l,-b/m);r=min(r,m/g);return l<r;
 };
 double f=s.t;
 for(int rep=0;rep<18;rep++){
  bool good=true;
  for(int i=0;i<2;i++)for(auto &side:range.sides){
    double D=i?D1.l:D0.l;
    Pol topLeft{};
    for(int q=0;q<2;q++){
      const End& b=side.b[q];
      
      Pol bot{-1-s.r.l,0,0},top{thetaTail.l,0,0};
      double low=bot.at(f),high=thetaTail.l;
      for(auto &p:mesh.values){
        double x=b.kk-p.t.t;
        double B=-s.t+(1-b.hwt.l)*(p.t.p.l-s.p.r)+b.hwt.l*(p.t.e.l-s.e.r)+p.t.r.l*(b.kk-s.t)-b.oo;
        double G=((1-b.pr)*p.J[i]+b.pr*side.low[i])/D;
        double v=2*f+B-f*f*G;
        if(abs(x)<1.e-8){if(v<margin){good=false;if(!cut({B,1,-G}))return false;}continue;}
        double a=-v/x;
        if(x>0 && a>low){low=a;bot={-B/x,-1/x,G/x};}
        if(x<0 && a<high){high=a;top={-B/x,-1/x,G/x};}
      }
      if(!(low+margin<high)){good=false;if(!cut(top-bot))return false;}
      if(!q)topLeft=top;
      else if(!(low+margin<topLeft.at(f))){good=false;if(!cut(topLeft-bot))return false;}
    }
  }
  if(good)break;
  f=(l+r)/2;
  if(rep==17)return false;
 }
 // Independent directed verification of the proposed f.
 require(f>=0,"proposal");
 for(int i=0;i<2;i++){
  double D=i?D1.l:D0.l;
  I d=sqr(I(f))/D;
  for(auto &side:range.sides){
   double oldhigh=1.e30;
   for(int q=0;q<2;q++){
     const End& b=side.b[q];
     I lower=-1-s.r;
     double bot=lower.r,top=thetaTail.l;
     I v0=2*I(f)-s.t-((1-b.hwt)*s.p+b.hwt*s.e)-b.off-d*(b.pp*side.low[i]);
     I d1=d*(1-b.pp),c1=b.Kt-s.t;
     for(auto &p:mesh.values){
       I v=v0+(1-b.hwt)*p.t.p+b.hwt*p.t.e+p.t.r*c1-d1*p.J[i];
       I x=b.Kt-p.t.t;
       if(x.l>0)bot=max(bot,(-v/x).r);
       else if(x.r<0)top=min(top,(-v/x).l);
       else if((v+x*I(bot,top)).l<=0)return false;
       if(bot>=top)return false;
     }
     if(bot>=top||bot>=oldhigh)return false;
     oldhigh=top;
   }
  }
 }
 return true;
}

map<pair<double,double>,I> Hcache;
map<double,double> Zcache;
I Hlookup(double s,double l){
 auto key=make_pair(s,l);
 auto it=Hcache.find(key);
 if(it==Hcache.end())return Hcache[key]=high(s,l);
 return it->second;
}
double Zlookup(double l){
 auto it=Zcache.find(l);
 if(it==Zcache.end())return Zcache[l]=mate(l);
 return it->second;
}
struct Bound {
 Row a,b;I price;
 I Dlo[2][2];
 double lo=1.,hi=h;
 bool init(I range){
 double s=(a.t+b.t)*.5,l=price.mid();
 I H2=Hlookup(b.t,price.r);
 if(ln(H2).r<1){
   I x=H2-1;
   if((sqr(x)/3).r<price.l)return false;
   if((1-x+price.l).l>0&&logcost(1-x+price.l).r<logcost(H2).l)return false;
 }else if((H2-2).r<price.l&&ln(Hlookup(a.t,price.l)).l>=1)return false;
 hi=min(hi,(K*(1-range.l/I(1.719))).r);if(hi<lo)return false;
 if(price.r<.6){
    I Z=Zlookup(price.r);
    if(Z.r<1)lo=max(lo,((price.r+2*Z)/(-ln(1-Z))).l);
    if(lo>hi)return false;
 }
 {
   I H0=Hlookup(a.t,price.l);
   I A0=H0+1-b.t-price.r/(H0-1);
   I A=H2+1-a.t-price.l/(H2-1);
   if(price.r<10&&A0.l>(eval(h,price.r).W/eval(h,price.r).z).r){
     double lb=lo;
     for(int rep=0;rep<6;rep++){
      double m=(lb+hi)/2;
      if(A0.l>(eval(m,price.r).W/eval(m,price.r).z).r)hi=m;
      else lb=m;
     }
   }
   I z=eval(hi,price.r).z;
   I q=eval(hi,price.l).W-A*z;
   I x0=K*range.l/(K-lo),x1=K*range.r/(K-hi);
   I w=x0*eval(hi,price.l).z/(H2-1);
   if(w.l>=1)return false;
   if(q.l>0){
     I v=A-price.l/2;
     if(v.r<=0 || (9*sqr(q*x0)).l>(8*sqr(1-w)*v*sqr(v)).r)return false;
   }
   {
     double t=lo;
     if(A0.l>(eval(t,price.r).W/eval(t,price.r).z).r)return false;
     if(price.r<8){
       I zh=eval(2.4,price.r).z;
       I B=A0-eval(2.4,price.r).W/zh;
       I w1=(x1*eval(lo,price.r).z+zh)/(H0-1+zh);
       if(B.l>0&&w1.r<1){
         I qt=eval(lo,price.r).W-A0*eval(lo,price.l).z;
         if((qt*x1).r<(B*sqr(1-w1)*price.l/(price.r+3*K*(1+x1))).l)return false;
       }
     }
   }
 }
 // Could the first row carry the designated least-price column?
 bool eligible=price.l<=(I(b.t)-2).r;
 if(eligible&&price.l>=1.5){
    I Hl=Hlookup(a.t,price.l),ul=lowerRoot(a.t,price.r),uh=lowerRoot(b.t,price.l);
    I Al=Hl+ul-b.t, L=ln(H2)-1+2*uh/a.t;
    I v0=lowerRoot(1.,price.l),v1=lowerRoot(1.,price.r);
    auto phi=[](I u,I l,I t){return 1-u-u*(l+2-2*u)/t;};
    I P=phi(v0,price.l,1.)-phi(ul,price.r,a.t);
    I Q=eval(a.t,price.r).W-eval(1.,price.l).W+(I(b.t)-1)*phi(v1,price.r,1.);
    if(Al.l>0&&P.l>0&&(Al*P).l>(L*Q).r)eligible=false;
 }
 I H=Hlookup(s,l),u=lowerRoot(s,l),X=H-u;
 I D=X*(H+u-s);
 I Ds=logcost(H)-(1-u-u*(l+2-2*u)/s);
 for(int j=0;j<2;j++){
    double p=j?price.r:price.l;
    I H1=Hlookup(s,p),U1=lowerRoot(s,p);
    I dh=ln(H1)/(2-s/H1),du=U1*(p+2-2*U1)/(s*(s-2*U1));
    for(int i=0;i<2;i++){
      double t=i?b.t:a.t;
      I q=I(t)-s;
      I Dm=D+Ds*q+X*(I(p)-l);
      if(price.r<=Price){
         I Uhi=U1+q*du+sqr(q)/2;
         Dm=Dm+Shift*(H1+q*dh-Uhi);
      }
      Dlo[i][j]=(eligible?c-gap:c+gap/k)*Dm;
    }
 }
 return true;
 }
 bool pass(I range){
   Uset u(range,price,lo,hi);
   auto &mesh=lowxMesh(price);
   return trial(a,mesh,Dlo[0][0],Dlo[0][1],u)&&trial(b,mesh,Dlo[1][0],Dlo[1][1],u);
 }
};
bool lowBox(Row a,Row b,I price,I range,int depth=0){
 ++tested;
 Bound B{a,b,price,{}};
 if(!B.init(range)||B.pass(range)){++leaves;return true;}
 if(depth>60||leaves>200000){
   printf("failure: k %d s %.12g %.12g price %.12g %.12g u %.10g %.10g boxes %lld tests %lld\n",k,a.t,b.t,price.l,price.r,range.l,range.r,leaves,tested);
   fflush(stdout);return false;
 }
 double A=(b.t-a.t)/a.t,L=price.width()/price.l,U=range.width()/(1+range.l);
 if(U>2*max(A,L)){
   return lowBox(a,b,price,{range.l,range.mid()},depth+1)&&lowBox(a,b,price,{range.mid(),range.r},depth+1);
 }
 if(A>L){
   Row m=xmix(a,b,(a.t+b.t)*.5);
   return lowBox(a,m,price,range,depth+1)&&lowBox(m,b,price,range,depth+1);
 }else{
   double m=price.mid();
   return lowBox(a,b,{price.l,m},range,depth+1)&&lowBox(a,b,{m,price.r},range,depth+1);
 }
}
bool checkLow(I range){
 leaves=tested=0;
 vector<double> prices{Min,.25,.35,.45,.5,.6,.7,.75,1.,2.,3.,4.,5.,6.,8.,12.};
 for(double v=16.;v<=262144;v*=2)prices.push_back(v);
 for(int j=1;j<(int)prices.size();j++){
   for(int i=1;i<(int)xfirst.size();i++)if(!lowBox(xfirst[i-1],xfirst[i],{prices[j-1],prices[j]},range))return false;
 }
 printf("k %d: leaves %lld, tests %lld, kernels %zu\n",k,leaves,tested,xcache.size());fflush(stdout);
 return true;
}

void verifyTail(){
 I h0=1,b0=1;
 for(int i=0;i<20;i++){h0=I((ln(M*h0)-1).l);b0=I((ln(M*b0)/2).l);}
 I need=thetaTail+bmax+Q(595,100)/M;
 require(h0.l>1&&b0.l>2&&(c*h0-1).l>need.r,"unclipped tail");
 I d=need+1+11/I(M);
 require((4*rho*c*b0*(b0-1)).l>sqr(d).r&&
         (2*c*h0).l>d.r,"clipped tail");
 require((sqr(I(k+1))/logcost(I(k+2))).r<(3*K).l,"Jensen bound");
}
void lowInputs(){
 for(double a=1./16,b;a<20;a=b){
   b=a*1.01;
   I u=exneg(I(a)),v=exneg(I(b)),p=1-(1+I(a))*u,J=(1+v)*b-2*(1-v);
   require(p.l>0&&(u*I(b)*sqr(I(b))*J).r<(4*sqr(p)*p).l,"low curvature");
 }
 I z=mate(Min);
 require(z.r<1 && ((2*z+Min)/(-ln(1-z))).l>h,"low switch");
 I H=Q(186,100);
 require(logcost(H).l>logcost(2-H+Min).r&&
         logcost(H).l>logcost(Q(35,100)).r&&
         ((H-1+Q(65,100))/ln(H)).l>raw(2400000000),"high floor");
}
int main(int argc,char** argv){
 arithmetic_check();
 lowInputs();
 require(argc==3,"usage: verifier table.txt ../uniform-small/all.log");
 ifstream f(argv[1]),g(argv[2]);
 string line;
 for(int i=0;i<3;i++)getline(g,line);
 for(int i=1;i<=49;i++){
   int idx;LL lo;g>>idx>>lo;
   require(g&&idx==i,"relaxation log order");getline(g,line);
   if(i<7)continue;
   setupLow(f);
   require(k==i&&witness==lo,"wrong dimension or witness");
   verifyTail();
   Hcache.clear();
   require(checkLow({0.,(I(1.72)*(1-1/K)).r}),"unresolved conditional box");
 }
 puts("Verified the all-low exclusion for k=7 through 49 and 1 <= sigma <= 1.4.");
}
