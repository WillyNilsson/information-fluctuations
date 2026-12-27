#define NO_FINITE_MAIN
#include "finite.cpp"
#undef NO_FINITE_MAIN
double h=1.,Min=.45;
void setupLow(istream& tab){
 LL b,th;int n;
 tab>>k>>b>>n>>th;
 require(tab&&k>=7&&k<=219&&n>=5,"input");
 Price=6; Shift=4;
 witness=b;K=I(b)/1000000000;c=K/(k+1);thetaTail=raw(th);
 base.clear();first.clear();dense.clear();cache.clear();info.clear();
 for(int i=0;i<n;i++){
   LL t,p,r;tab>>t>>p>>r;
   require(tab&&abs(double(t))<1.e14&&abs(double(p))<1.e14&&abs(double(r))<1.e14,"bounds");
   Node v{raw(t),raw(p),raw(r)};
   require(v.p.l>=-Q(211,100).l&&v.r.l>=0&&v.r.r<=bmax.l,"potential bounds");
   require(i?v.t>base.back().t:(v.t==2),"increasing");
   base.push_back(v);
 }
 M=base.back().t;
 require(M>=120&&M<1310&&K.l>=Q(39,10).r&&K.r<41&&c.l>Q(18,100).r&&thetaTail.l>0&&thetaTail.r<Q(17,10).l,"ranges");
 for(auto v:base)require(v.p.r<=(thetaTail*M+Q(1,10000)).l,"maximum");
 vector<double> knots;
 for(auto v:base)knots.push_back(v.t);
 for(double t=2;t<=5;t+=Width)knots.push_back(t);
 sort(knots.begin(),knots.end());knots.erase(unique(knots.begin(),knots.end()),knots.end());
 for(double t:knots)dense.push_back(knot(t));
 first=base;
}
const Mesh& lowMesh(I price){
 auto key=make_pair(price.l,price.r);
 auto it=cache.find(key);
 if(it!=cache.end())return it->second;
 Mesh& out=cache[key];
 bool shifted=price.r<=Price;
 const auto& nodes=shifted?dense:base;
 for(auto row:nodes){
   Pair p{row,{0,0}};
   double t=row.t;
   bool extra=(shifted&&t<=((I(price.r)+4)/2+Width).r);
   if(!extra&&none_of(base.begin(),base.end(),[&](Node m){return m.t==t;}))continue;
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
 Uset(I range,I price):un(range){
   I center=range.mid()*K;
   double lo=price.r<=.5?.92:price.r<=.6?.74:price.r<=.7?.46:0.;
   int n=price.r<=Price?int(ceil((h-lo)*4)):1;
   sides.resize(n+1);
   double last=lo;
   for(int q=0;q<=n;q++){
     auto &side=sides[q];
     double g=q==n?h:lo+(h-lo)*q/n;
     if(q&&price.r<=Price)require(g>last&&sqr(I(g)-last).r<Q(64,1000).l,"low spacing");
     last=g;
     I den=K-g;
     for(int i=0;i<2;i++){
       I u=K*(i?range.r:range.l);
       auto &b=side.b[i];
       b.Kt=K+u;b.off=u*g/den;
       b.pp=(sqr(center)+u*den)/sqr(den+center);
       require(b.pp.r<1,"proportion");
       b.kk=b.Kt.mid();b.oo=b.off.mid();b.pr=b.pp.mid();
       double l=i?price.r:price.l;

       auto m=eval(g,price.mid());
       I z=m.z+m.dz*(I(l)-price.mid())+Q(8,1000);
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
bool trial(Node s,const Mesh& mesh,I D0,I D1,bool sign,const Uset& range){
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
      double gbase=sign?1/(D*(1+range.un.l)):0.;
      Pol bot{-1-s.r.l,0,gbase},top{thetaTail.l,0,0};
      double low=bot.at(f),high=thetaTail.l;
      for(auto &p:mesh.values){
        double x=b.kk-p.t.t;
        double B=-s.t-s.p.r+p.t.p.l+p.t.r.l*(b.kk-s.t)-b.oo;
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
     I lower=sign?d/(1+I(range.un.l))-1-s.r:-1-s.r;
     double bot=lower.r,top=thetaTail.l;
     I v0=2*I(f)-s.t-s.p-b.off-d*(b.pp*side.low[i]);
     I d1=d*(1-b.pp),c1=b.Kt-s.t;
     for(auto &p:mesh.values){
       I v=v0+p.t.p+p.t.r*c1-d1*p.J[i];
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

struct Bound {
 Node a,b;I price;
 I Dlo[2][2];
 bool sign;
 bool init(I range){
 double s=(a.t+b.t)*.5,l=price.mid();
 I H2=high(b.t,price.r);
 if(ln(H2).r<1){
   I x=H2-1;
   if((sqr(x)/3).r<price.l)return false;
   if((1-x+price.l).l>0&&logcost(1-x+price.l).r<logcost(H2).l)return false;
 }else if((H2-2).r<price.l&&ln(high(a.t,price.l)).l>=1)return false;
 sign=ln(H2).r>=1&&price.r>=.718;
 if(price.r<=2.&&b.t<=8){
   I A=H2+lowerRoot(b.t,price.l)-a.t;
   I z=eval(h,price.r).z;
   I q=eval(h,price.l).W-A*z;
   if(q.l>0){
     I v=A-price.l/2;
     if(v.r<=0 || (9*sqr(q*range.l)).l>(8*v*sqr(v)).r)return false;
   }
   if(price.r<=.7){
     double t=price.r<=.5?.92:price.r<=.6?.74:.46;
     if((high(a.t,price.l)+lowerRoot(a.t,price.r)-b.t).l>(eval(t,price.r).W/eval(t,price.r).z).r)return false;
   }
 }
 I H=high(s,l),u=lowerRoot(s,l),X=H-u;
 I D=X*(H+u-s);
 I Ds=logcost(H)-(1-u-u*(l+2-2*u)/s);
 for(int j=0;j<2;j++){
    double p=j?price.r:price.l;
    I H1=high(s,p),U1=lowerRoot(s,p);
    I dh=ln(H1)/(2-s/H1),du=U1*(p+2-2*U1)/(s*(s-2*U1));
    for(int i=0;i<2;i++){
      double t=i?b.t:a.t;
      I q=I(t)-s;
      I Dm=D+Ds*q+X*(I(p)-l);
      if(price.r<=Price){
         I Uhi=U1+q*du+sqr(q)/2;
         Dm=Dm+Shift*(H1+q*dh-Uhi);
      }
      Dlo[i][j]=c*Dm;
    }
 }
 return true;
 }
 bool pass(I range){
   Uset u(range,price);
   auto &mesh=lowMesh(price);
   return trial(a,mesh,Dlo[0][0],Dlo[0][1],sign,u)&&trial(b,mesh,Dlo[1][0],Dlo[1][1],sign,u);
 }
};
bool lowBox(Node a,Node b,I price,I range,int depth=0){
 ++tested;
 Bound B{a,b,price,{},false};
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
   Node m=mix(a,b,(a.t+b.t)*.5);
   return lowBox(a,m,price,range,depth+1)&&lowBox(m,b,price,range,depth+1);
 }else{
   double m=price.mid();
   return lowBox(a,b,{price.l,m},range,depth+1)&&lowBox(a,b,{m,price.r},range,depth+1);
 }
}
bool checkLow(I range){
 leaves=tested=0;
 vector<double> prices{Min,.5,.6,.7,.75,1.,2.,3.,4.,5.,6.,8.,12.};
 for(double v=16.;v<=262144;v*=2)prices.push_back(v);
 for(int j=1;j<(int)prices.size();j++){
   for(int i=1;i<(int)first.size();i++)if(!lowBox(first[i-1],first[i],{prices[j-1],prices[j]},range))return false;
 }
 printf("k %d: leaves %lld, tests %lld, kernels %zu\n",k,leaves,tested,cache.size());fflush(stdout);
 return true;
}
void verifyTail(){
 I h0=1,b0=1;
 for(int i=0;i<20;i++){h0=I((ln(M*h0)-1).l);b0=I((ln(M*b0)/2).l);}
 I need=thetaTail+bmax+Q(444,100)/M;
 require(h0.l>1&&b0.l>1&&(c*h0-1).l>need.r,"unclipped tail");
 I d=need+1+11/I(M);
 require((4*rho*c*b0*(b0-1)).l>sqr(d).r&&
         (2*c*h0).l>d.r,"clipped tail");
}
void lowInputs(){
 for(double a=1./16,b;a<20;a=b){
   b=a*1.01;
   I u=exneg(I(a)),v=exneg(I(b)),p=1-(1+I(a))*u,J=(1+v)*b-2*(1-v);
   require(p.l>0&&(u*I(b)*sqr(I(b))*J).r<(4*sqr(p)*p).l,"low curvature");
 }
 for(auto row:vector<pair<double,double>>{{Min,1},{.5,.92},{.6,.74},{.7,.46}}){
   double l=row.first;
   I z=mate(l);
   require(z.r<1 && ((2*z+l)/(-ln(1-z))).l>row.second,"low switch");
 }
}
int main(int argc,char** argv){
 arithmetic_check();
 lowInputs();
 require(argc==3,"usage: verifier table.txt ../uniform-small/all.log");
 ifstream f(argv[1]),g(argv[2]);
 string line;
 for(int i=0;i<3;i++)getline(g,line);
 for(int i=1;i<=69;i++){
   int idx;LL lo;g>>idx>>lo;
   require(g&&idx==i,"relaxation log order");getline(g,line);
   if(i<7)continue;
   setupLow(f);
   require(k==i&&witness==lo,"wrong dimension or witness");
   verifyTail();
   require(checkLow({0.,1.72}),"unresolved conditional box");
 }
 puts("Verified the all-low exclusion for k=7 through 69, sigma <= 1.");
}
