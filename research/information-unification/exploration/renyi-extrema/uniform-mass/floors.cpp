// Signed floors for the all-low case. The high-pair verifier follows uniform-high/finite.cpp.
#define NO_MAIN
#include "../uniform-high/regular.cpp"
#undef NO_MAIN
#include <fstream>
#include <array>
using LL=long long;
constexpr double Width=.0625,Tiny=0x1p-14,Sm=0x1p-5;
double Price,Shift;
I eta,K0;
I rho=Q(90,100),bmax=Q(15001,100000);
struct Node{
 double t;
 I p,r;
};
vector<Node> base,dense,first;
I K,c,thetaTail;
double M;
int k;
LL witness;
long long leaves=0;
double raw(LL a){return double(a)*1.e-9;}
Node mix(Node a,Node b,double t){
 I r=(I(t)-a.t)/(I(b.t)-a.t);
 return {t,a.p+r*(b.p-a.p),a.r+r*(b.r-a.r)};
}
Node knot(double t){
 if(t<=0)return {t,base[0].p-rho*t,0};
 for(int i=1;i<(int)base.size();i++)if(t<=base[i].t){
   if(t==base[i].t)return base[i];
   return mix(base[i-1],base[i],t);
 }
 throw runtime_error("last knot");
}

void setup(istream& tab){
 LL b,th;int n;
 tab>>k>>b>>n>>th;
 require(tab&&k>=7&&k<=219&&n>=5,"input");
 Price=k>100?12:6; Shift=k>100?8:4;
 witness=b;K=I(b)/1000000000;c=K/(k+1);thetaTail=raw(th);
 base.clear();first.clear();dense.clear();
 for(int i=0;i<n;i++){
   LL t,p,r;tab>>t>>p>>r;
   require(tab&&abs(double(t))<1.e14&&abs(double(p))<1.e14&&abs(double(r))<1.e14,"bounds");
   Node v{raw(t),raw(p),raw(r)};
   require(v.p.l>=-Q(111,100).l&&v.r.l>=0&&v.r.r<=bmax.l,"potential bounds");
   require(i?v.t>base.back().t:(v.t==0&&v.r.r==0&&v.p.r<=Q(201,100).l),"increasing");
   base.push_back(v);
 }
 M=base.back().t;
 require(M>=120&&M<1310&&K.l>=Q(39,10).r&&K.r<41&&c.l>Q(18,100).r&&thetaTail.l>0&&thetaTail.r<Q(17,10).l,"ranges");
 for(auto v:base)require(v.p.r<=(thetaTail*M+Q(1,10000)).l,"maximum");
 require(any_of(base.begin(),base.end(),[](Node n){return n.t==2;}),"two must be a knot");
 vector<double> knots;
 for(auto v:base)knots.push_back(v.t);
 for(double t=0;t<=8;t+=Width)knots.push_back(t);
 sort(knots.begin(),knots.end());knots.erase(unique(knots.begin(),knots.end()),knots.end());
 for(double t:knots)dense.push_back(knot(t));
 for(auto v:base)if(v.t>=2)first.push_back(v);
}

I logcost(I x){return x*ln(x)-x+1;}
I high(double s,double l){
 double x=s>2?2+s*log(s+1)+l:1+l;
 for(int k=0;k<16;k++){
   double y=x-(2*(x-1)-s*log(x)-l)/(2-s/x);
   x=y>1?y:(x+1)*.5;
 }
 auto F=[&](I z){return 2*(z-1)-s*ln(z)-l;};
 for(double e=0x1p-42;e<.5;e*=8){
   double a=max(1.,x*(1-e)),b=x*(1+e);
   if(F(a).r<0&&F(b).l>0)return {a,b};
 }
 printf("bad high s %.12g l %.12g h %.12g\n",s,l,x);fflush(stdout);
 throw runtime_error("unverified high");
}

I lowerRoot(double s,double l){
 if(s<=0)return 0;
 double v=(l+2)/s;
 for(int k=0;k<18;k++){
   double u=exp(-v);
   v-=(s*v-2*(1-u)-l)/(s-2*u);
 }
 if(v>35)return {0.,exneg(I(l)/s).r};
 double u=exp(-v);
 auto F=[&](I z){return 2*(z-1)-s*ln(z)-l;};
 for(double e=0x1p-42;e<.5;e*=8){
   double a=u*(1-e),b=min(1.,u*(1+e));
   if(a>0&&F(a).l>0&&F(b).r<0)return {a,b};
 }
 printf("bad low s %.12g l %.12g u %.12g\n",s,l,u);fflush(stdout);
 throw runtime_error("unverified low");
}

double mate(double l){
 if(l>=.71829)return 1;
 double a=0,b=1;
 for(int k=0;k<32;k++){
   double z=a+(b-a)*.5;
   if((1-z)*log1p(-z)+z>(1+z+l)*log1p(z+l)-z-l)b=z;
   else a=z;
 }
 for(double d=0x1p-30;d<1;d*=8){
   I z=b+d;
   if(z.r>=1)return 1;
   if(sqr(z).l>=l&&logcost(1-z).l>logcost(1+z+l).r)return z.r;
 }
 return 1;
}

struct Pair {
 Node t;
 double J[2];
 bool floor=false;
};
struct Mesh {vector<Pair> values;};
map<pair<double,double>,Mesh> cache;
struct LowInfo {I W,z,dz;};
map<pair<double,double>,LowInfo> info;
LowInfo eval(double t,double l){
 auto key=make_pair(t,l);auto it=info.find(key);if(it!=info.end())return it->second;
 I u=lowerRoot(t,l);
 return info[key]={I(l)+1-t+u*(t-u),1-u,t==0?I(0):u/(t-2*u)};
}
const Mesh& kernels(I price){
 auto key=make_pair(price.l,price.r);
 auto it=cache.find(key);if(it!=cache.end())return it->second;
 Mesh& out=cache[key];
 bool shifted=price.r<=Price;
 vector<Node> nodes=shifted?dense:base;
 bool narrow=price.r<=.125;
 if(narrow){
   for(double t=1.5;t<=2.25;t+=1./64)if(fmod(t,Width)!=0)nodes.push_back(knot(t));
   sort(nodes.begin(),nodes.end(),[](Node a,Node b){return a.t<b.t;});
 }
 if(price.r<.719){
    I Z=mate(price.r);
    if(Z.r<1){
      double lo=((price.l+2*Z)/(-ln(1-Z))).l;
      auto pos=find_if(nodes.begin(),nodes.end(),[&](Node row){return row.t>lo;});
      require(pos!=nodes.end(),"mate below last");
      nodes.erase(nodes.begin(),pos);nodes.insert(nodes.begin(),knot(lo));
    }
 }
 for(auto row:nodes){
   Pair p{row,{0,0}};
   double t=row.t;
   LowInfo m=shifted?eval(t,price.mid()):LowInfo{};
   for(int i=0;i<2;i++){
     double l=i?price.r:price.l;
     I J=eval(t,l).W;
     if(shifted){
       double e=narrow?(t<=2.125?(t<=1.5?Width*Width:1./4096):0.):(t<=8?Width*Width:0.);
       J=J+Shift*(m.z+m.dz*(I(l)-price.mid()))+e;
     }
     p.J[i]=max(0.,J.r);
   }
   if(t>=2)out.values.push_back(p);
   if(t<=2){p.floor=true;out.values.push_back(p);}
 }
 return out;
}

// Propose a common f at two prices and verify the resulting interval
// of admissible coefficients by directed residuals.
struct Par { double x,b,g; };
bool corner(Node s,const Mesh& mesh,I D0,I D1,bool sign){
 if(D0.l<=0||D1.l<=0)return false;
 double l=0,r=1.e12;
 const double positive=max(0.,s.t),target=K.mid();
 const double margin=.00001;
 auto cut=[&](double b,double g){
    b-=margin;
    if(g<=0){l=max(l,-b/2);return l<r;}
    if(1+g*b<=0)return false;
    double m=1+sqrt(1+g*b);
    l=max(l,-b/m);r=min(r,m/g);
    return l<r;
 };
 for(int i=0;i<2;i++){
    double D=i?D1.l:D0.l;
    if(sign)r=min(r,sqrt((thetaTail.l+s.r.l+rho.l)*D));
    vector<Par> below,above;
    for(auto &p:mesh.values){
       double t=p.t.t;
       double a=-s.t-s.p.r+p.t.p.l+p.t.r.l*(target-positive);
       if(p.floor)a=-s.t+K0.l+eta.l*(target-positive)+s.r.l*(target-t);
       double g=p.J[i]/D;
       double x=target-t;
       if(fabs(x)<1.e-7){if(!cut(a,g))return false;}
       else if(x>0){
         if(!cut(a+x*thetaTail.l,g))return false;
         below.push_back({x,a,g});
       }else{
         if(!cut(a-x*s.r.l,g)||(sign&&!cut(a-x*(s.r.l+rho.l),g-x/D)))return false;
         above.push_back({x,a,g});
       }
    }
    for(auto a:below)for(auto b:above){
       double t=b.x/(b.x-a.x);
       if(!cut(t*a.b+(1-t)*b.b,t*a.g+(1-t)*b.g))return false;
    }
 }
 if(!(l<r))return false;
 I f=(l+r)*.5;
 for(int i=0;i<2;i++){
   double D=i?D1.l:D0.l;
   I d=sqr(f)/D;
   double bot=sign?max((-s.r).r,(d-rho-s.r).r):(-s.r).r,top=thetaTail.l;
   for(auto &p:mesh.values){
     I v=2*f-s.t-s.p+p.t.p+p.t.r*(K-positive)-d*p.J[i];
     I x=K-p.t.t;
     if(p.floor)v=2*f-s.t+K0+eta*(K-positive)+s.r*x-d*p.J[i];
     if(x.l>0)bot=max(bot,(-v/x).r);
     else if(x.r<0)top=min(top,(-v/x).l);
     else if((v+x*I(bot,top)).l<=0)return false;
     if(bot>=top)return false;
   }
   if(bot>=top)return false;
 }
 return true;
}

bool finiteBox(Node a,Node b,I price,bool tiny){
 if(tiny){
   if(b.t<=2)return true;
   I C=Q(76,100);
   if(a.t>2)C=mn(C,Q(14,1000)/(I(a.t)-2));
   Mesh mesh;
   for(double t:{1.97,2.})mesh.values.push_back({knot(t),{C.r,C.r},true});
   for(double t:{2.,2.005})mesh.values.push_back({knot(t),{C.r,C.r}});
   for(auto row:base)if(row.t>=2){
     I q=row.t<=2.005?C:C*Q(5,1000)/(I(row.t)-2);
     mesh.values.push_back({row,{q.r,q.r}});
   }
   return corner(a,mesh,c,c,false)&&corner(b,mesh,c,c,false);
 }
 double s=(a.t+b.t)*.5,l=price.mid();
 I H2=high(b.t,price.r);
 if(ln(H2).r<1){
   if(b.t<=2)return true;
   I x=H2-1;
   if((sqr(x)/3).r<price.l)return true;
   if((1-x+price.l).l>0&&logcost(1-x+price.l).r<logcost(H2).l)return true;
 }
 bool sign=ln(H2).r>=1&&price.r>=.718;
 I H=high(s,l),u=lowerRoot(s,l),X=H-u;
 I D=X*(H+u-s);
 I Ds=logcost(H)-(s>0?1-u-u*(l+2-2*u)/s:1);
 I Dlo[2][2];
 for(int j=0;j<2;j++){
    double p=j?price.r:price.l;
    I H1=high(s,p),U1=lowerRoot(s,p);
    I dh=ln(H1)/(2-s/H1),du=s<=0?I(0):U1*(p+2-2*U1)/(s*(s-2*U1));
    for(int i=0;i<2;i++){
      double t=i?b.t:a.t;
      I q=I(t)-s;
      I Dm=D+Ds*q+X*(I(p)-l);
      if(price.r<=Price){
         I Uhi=s<=0?I(0):U1+q*du+sqr(q)/2;
         I error=a.t<0?sqr(I(price.r)-price.l)/216:I(0);
         Dm=Dm+Shift*(H1+q*dh-Uhi-error);
      }
      Dlo[i][j]=c*Dm;
    }
 }
 const Mesh &mesh=kernels(price);
 return corner(a,mesh,Dlo[0][0],Dlo[0][1],sign)&&corner(b,mesh,Dlo[1][0],Dlo[1][1],sign);
}

long long tested=0;
void box(Node a,Node b,I price,bool tiny=false,int depth=0){
 ++tested;
 if(finiteBox(a,b,price,tiny)){++leaves;return;}
 if(depth>46||leaves>100000){
   printf("failure: k %d s %.12g %.12g price %.12g %.12g boxes %lld\n",k,a.t,b.t,price.l,price.r,leaves);
   fflush(stdout);throw runtime_error("unresolved");
 }
 if(tiny||(b.t-a.t)/(max(.05,abs(a.t-2)))>price.width()/(max(Tiny,price.l))){
   Node m=mix(a,b,(a.t+b.t)*.5);
   box(a,m,price,tiny,depth+1);box(m,b,price,tiny,depth+1);
 }else{
   double m=price.mid();
   box(a,b,{price.l,m},tiny,depth+1);box(a,b,{m,price.r},tiny,depth+1);
 }
}
void verify(){
 I h=1,b=1;
 for(int i=0;i<20;i++){h=I((ln(M*h)-1).l);b=I((ln(M*b)/2).l);}
 I need=thetaTail+bmax+Q(112,100)/M;
 require(need.l>eta.r && (thetaTail+bmax).l>eta.r,"slope");
 require(h.l>1&&b.l>1&&(c*h-1).l>need.r,"unclipped tail");
 I d=need+1+21/I(M);
 require((4*rho*c*b*(b-1)).l>sqr(d).r&&
         (2*c*h).l>d.r,"clipped tail");
 leaves=tested=0;
 cache.clear();
 for(auto it=info.begin();it!=info.end();){
   auto t=it->first.first;
   if(t>8||fmod(t,1./64)!=0)it=info.erase(it);
   else ++it;
 }
 for(int i=1;i<(int)first.size();i++)box(first[i-1],first[i],{0,Tiny},true);
 vector<double> prices{Tiny,4*Tiny,16*Tiny,64*Tiny,256*Tiny,Sm,.125,.25,.5,.75,1.,2.,3.,4.,5.,6.,8.,12.};
 for(double v=16.;v<=262144;v*=2)prices.push_back(v);
 for(int j=1;j<(int)prices.size();j++){
   for(int i=1;i<(int)first.size();i++)box(first[i-1],first[i],{prices[j-1],prices[j]});
 }
 printf("k %d: leaves %lld, tests %lld, kernels %zu\n",k,leaves,tested,cache.size());fflush(stdout);
}
int main(int argc,char** argv){
 arithmetic_check();
 for(double a=1./16,b;a<20;a=b){
   b=a*1.01;
   I u=exneg(I(a)),v=exneg(I(b)),p=1-(1+I(a))*u,J=(1+v)*b-2*(1-v);
   require(p.l>0&&(u*I(b)*sqr(I(b))*J).r<(4*sqr(p)*p).l,"low curvature");
 }
 require(argc==3,"usage: verifier generated-table.txt ../uniform-small/all.log");
 ifstream f(argv[1]),g(argv[2]);
 string line;
 for(int i=0;i<3;i++)getline(g,line);
 for(int i=1;i<=219;i++){
   int idx;LL lo;g>>idx>>lo;
   require(g&&idx==i,"relaxation log order");getline(g,line);
   if(i<7)continue;
   setup(f);
   if(i<70)continue;
   if(i<=99){eta=Q(201,1000);K0=Q(395,1000);}
   else if(i<=126){eta=Q(190,1000);K0=Q(250,1000);}
   else if(i<=172){eta=Q(170,1000);K0=Q(290,1000);}
   else if(i<=184){eta=Q(158,1000);K0=Q(330,1000);}
   else{eta=Q(151,1000);K0=Q(370,1000);}
   require(k==i&&witness==lo,"wrong dimension or witness");
   verify();
 }
 puts("Verified signed floors k=70 through 219.");
}

