// Support planes for full ordinary contact systems. See ordinary.md.
#include "../uniform-small/interval.hpp"
#include <fstream>
#include <string>
using i64 = long long;
I q(int a,int b){return I(a)/b;}
I hull(I a,I b){return {min(a.l,b.l),max(a.r,b.r)};}
I ph(I r){return r*ln(r)-r+1;}
I square(I x){return {max(0.,(x*x).l),(x*x).r};}

struct Knot{I x,p,g;};
struct Val{Knot t; double w;};
using Mesh=vector<Val>;
vector<Knot> knots,part;
int n;
I K,L,c,cap;
const I coeff=q(65,1000);
constexpr double cedgeL=.95,cedgeR=1.05;
double radius=0x1p-10;
bool sharp;
long long visits,leaves;
Knot between(Knot a,Knot b,I t){
 I m=(t-a.x)/(b.x-a.x);
 if(sharp&&t.l>=cedgeL&&t.r<=cedgeR)return {t,coeff*square(t-1),0};
 return {t,a.p+m*(b.p-a.p),a.g+m*(b.g-a.g)};
}
// Root proposals. Only the residual signs decide their enclosures.
I high(double s,double l){
 double x=s>2?2+s*log(s+1)+l:4+l;
 for(int k=0;k<16;k++){
   double y=x-(2*(x-1)-s*log(x)-l)/(2-s/x);
   x=y>1?y:(x+1)*.5;
 }
 auto F=[&](I z){return 2*(z-1)-s*ln(z)-l;};
 for(double e=0x1p-46;e<.5;e*=8){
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
 for(double e=0x1p-46;e<.5;e*=8){
   double a=u*(1-e),b=min(1.,u*(1+e));
   if(a>0&&F(a).l>0&&F(b).r<0)return {a,b};
 }
 printf("bad low s %.12g l %.12g u %.12g\n",s,l,u);fflush(stdout);
 throw runtime_error("unverified low");
}


I H(I s,I l){return hull(high(s.l,l.l),high(s.r,l.r));}
I U(I s,I l){return hull(lowerRoot(s.l,l.r),lowerRoot(s.r,l.l));}
I widthW(I s,I l,I u){
 I z=1-u;
 return l-(s-2)*z-z*z;
}
I W(I t,I l){
 I s=K*t;
 return widthW(s,l,U(s,l));
}
map<double,Mesh> cache;
const Mesh& kernels(double v){
 auto f=cache.find(v);
 if(f!=cache.end())return f->second;
 Mesh& out=cache[v];
 I l=L*v;
 for(auto t:part)out.push_back({t,max(0.,W(t.x,l).r)});
 return out;
}
void setup(istream& tab,i64 E){
 int count=0;
 double cap_,x,p,g;
 tab>>n>>cap_>>count;
 require(tab&&n>=3&&n<=424&&count>=3&&count<1000&&cap_>0,"header");
 cap=cap_;
 sharp=n>=73;
 K=sharp?(I(n-1)-1/I(n-1))/ln(n-1):I(double(E))/1.e9;
 L=sharp?I(n-3)+1/I(n-1):K;
 c=K/n;
 require(K.l>2&&K.r<70&&L.l>2&&L.r<430,"targets");
 cache.clear();knots.clear();part.clear();
 I pmin=0,gmax=0;
 int edges=0;
 for(int i=0;i<count;i++){
  tab>>x>>p>>g;
  require(tab&&abs(p)<1000&&abs(g)<10&&abs(x)<1000,"knots");
  I s=i?I(x):2/K;
  Knot a{s,p,g};
  if(sharp&&s.l>=cedgeL&&s.r<=cedgeR){
    if(x==cedgeL||x==cedgeR)edges++;
    a={s,coeff*square(s-1),0};
  }
  if(i)require(knots.back().x.r<s.l,"ordered");
  if(sharp&&s.l<cedgeL&&s.r>cedgeL)throw runtime_error("crossing edge");
  pmin.hull(a.p); gmax.hull(a.g);
  knots.push_back(a);
 }
 require(!sharp||edges==2,"central knots");
 for(Knot a:knots){
  if(!sharp||a.x.r<cedgeL||a.x.l>cedgeR)part.push_back(a);
 }
 if(sharp){
  vector<double> extra{cedgeL,cedgeR};
  for(double w=.03125;w>1.e-7;w*=.625){extra.push_back(1-w);extra.push_back(1+w);}
  sort(extra.begin(),extra.end());
  for(size_t j=0;j<extra.size();j++){
    I t=extra[j],w=0;
    if(j)w.hull(t-extra[j-1]);
    if(j+1<extra.size())w.hull(extra[j+1]-t);
    part.push_back({t,coeff*(square(t-1)-square(w)/4),0});
  }
 }
 sort(part.begin(),part.end(),[](Knot a,Knot b){return a.x.l<b.x.l;});
 Knot m=knots.back();I s=m.x*K;
 // Tail bound uses H/s >= log(H)/2.
 require(s.l>100&&s.r<18000&&m.x.l>1&&m.g.l>-.95,"tail setup");
 I z=ln(s);
 for(int j=0;j<12;j++)z=ln(s*z/2);
 I rate=c*(z-q(105,100));
 I req=1+gmax-pmin/m.x;
 if(!(z.l>q(605,100).r&&rate.l>(req+cap).r&&rate.l>(req+m.p/m.x).r)){
  printf("tail margin %.12g cap %.7g\n",rate.l-req.r,cap.r);throw runtime_error("tail");
 }
}
// Find one f for an s-endpoint at two prices. All search arithmetic
// ends at the independent interval test of f and of a below.
struct Line {double x,b,g;};
bool corner(Knot s,I price,I D0,I D1){
 if(min(D0.l,D1.l)<=0)return false;
 const Mesh& m0=kernels(price.l);
 const Mesh& m1=kernels(price.r);
 double l=0,r=1.e9,margin=1.e-12;
 auto cut=[&](double b,double g){
    b-=margin;
    if(g<=0){l=max(l,-b/2);return l<r;}
    if(1+g*b<=0)return false;
    double m=1+sqrt(1+g*b);
    l=max(l,-b/m);r=min(r,m/g);
    return l<r;
 };
 double bmin=-.94-s.g.l,bmax=cap.l;
 if(bmin>=bmax)return false;
 for(int k=0;k<2;k++){
    vector<Line> below,above;
    double inv=1/(k?D1.l:D0.l);
    for(const Val &a:k?m1:m0){
       Knot t=a.t;
       double x=1-t.x.mid();
       double b=-s.x.mid()-s.p.mid()+t.p.mid()+(1-s.x.mid())*t.g.mid();
       double g=a.w*inv;
       if(!cut(b+x*(x>=0?bmax:bmin),g))return false;
       if(x>0)below.push_back({x,b,g});
       if(x<0)above.push_back({x,b,g});
    }
    for(auto a:below)for(auto b:above){
       double t=b.x/(b.x-a.x);
       if(!cut(t*a.b+(1-t)*b.b,t*a.g+(1-t)*b.g))return false;
    }
 }
 if(!(l<r))return false;
 I f=(l+r)*.5;
 for(int k=0;k<2;k++){
   I coef=square(f)/(k?D1.l:D0.l),off=2*f-s.x-s.p,df=1-s.x;
   double bot=(-q(95,100)-s.g).r,top=cap.l;
   if(bot>=top)return false;
   for(const Val &a:k?m1:m0){
     Knot t=a.t;
     I v=off+t.p+df*t.g-coef*a.w;
     I x=1-t.x;
     if(x.l>0)bot=max(bot,(-v/x).r);
     else if(x.r<0)top=min(top,(-v/x).l);
     else if((v+x*I(bot,top)).l<=0)return false;
     if(bot>=top)return false;
   }
 }
 return true;
}
bool ok(Knot a,Knot b,I price){
 I S=(a.x+b.x)/2,V=(I(price.l)+price.r)/2;
 I s=S*K,l=V*L,h=H(s,l),u=U(s,l),Y=h-u;
 I D=Y*(h+u-s);
 I Ds=K*(ph(h)-(1-u-u*(l+2-2*u)/s)),Dl=Y*L;
 if((I(price.l)*L-H(K*b.x,L*price.r)).l>69)return true;
 if(a.x.r*K.r<45){
   I r=H(K*a.x,L*price.l)-1, m=L*price.r, z=1-U(2,m);
   if((r-b.x*K+2-m/r-m/z+z).l>0)return true;
 }
 auto end=[&](Knot A){
   I v=D+Ds*(A.x-S);
   return corner(A,price,(v+Dl*(price.l-V))/n,(v+Dl*(price.r-V))/n);
 };
 return end(a)&&end(b);
}
void box(Knot a,Knot b,I price,int depth=0){
 if(sharp&&a.x.l>=1-radius&&b.x.r<=1+radius&&
     price.l>=1-radius&&price.r<=1+radius)return;
 ++visits;
 if(ok(a,b,price)){++leaves;return;}
 if(depth>56||visits>125000){
   printf("failure: d %d S [%.12g %.12g] V [%.12g %.12g] s=%.11g price=%.11g tests %lld\n",n,a.x.l,b.x.r,price.l,price.r,a.x.l*K.l,price.l*L.l,visits);
   fflush(stdout);throw runtime_error("unresolved");
 }
 if((b.x.r-a.x.l)*K.mid()/max(.18,K.mid()*a.x.l-2)>
           price.width()/max(.1/L.mid(),price.l)){
   Knot m=between(a,b,(a.x.l+b.x.r)*.5);
   require(m.x.l>a.x.r&&m.x.r<b.x.l,"s bisection");
   box(a,m,price,depth+1);box(m,b,price,depth+1);
 }else{
   double m=price.mid();require(m>price.l&&m<price.r,"price bisection");
   box(a,b,{price.l,m},depth+1);box(a,b,{m,price.r},depth+1);
 }
}
void center(){
 I range(1-radius,1+radius),S=range,s=K*S,l=L*range;
 I h=H(s,l),u=U(s,l),A=1/(2-s/h),B=u/(s-2*u);
 I D=(h-u)*(h+u-s)/n;
 I Ds=K*(ph(h)-ph(u))/n,Dv=L*(h-u)/n;
 I Dss=K*K*(A*square(ln(h))+B*square(ln(u)))/n;
 I Dsv=K*L*(A*ln(h)+B*ln(u))/n;
 I Dvv=L*L*(A+B)/n;
 I w=U(K,l),W0=widthW(K,l,w),Wv=L*(1-w),Wvv=L*L*w/(K-2*w);
 I f=S-coeff*square(S-1),df=1-2*coeff*(S-1);
 I ss=f*Dss+2*df*Ds-2*coeff*D-2*W0,sv=f*Dsv+df*Dv-2*S*Wv;
 I vv=f*Dvv-square(S)*Wvv;
 require(ss.l>0&&(ss*vv-square(sv)).l>0,"central Hessian");
 I a=square(S)*K*ph(w)/D;
 require(a.l>0&&a.r<cap.l,"central tilt");
 I m=K*I(cedgeL,cedgeR),v=U(m,l);
 I d2=K*K*v*square(ln(v))/(m-2*v);
 require((D*coeff-square(S)*d2/2).l>0,"central partner");
 I u0=U(K,L);
 for(auto t:knots){
   if(t.x.l>=cedgeL&&t.x.r<=cedgeR)continue;
   I y=K*t.x,Z=U(y,l);
   I c0=W(t.x,L)-W(1,L)-K*ph(u0)*(1-t.x);
   I deriv=w-Z-K*(-ln(w))*w/(K-2*w)*(1-t.x);
   I rem=c0+deriv*L*I(-radius,radius);
   I gap=D*(t.p+(1-S)*t.g)-square(S)*rem;
   if(gap.l<=0){
    printf("central T %.9g gap %.8g radius %.9g\n",t.x.l,gap.l,radius);throw runtime_error("center partner");
   }
 }
}
void verify(){
 leaves=visits=0;
 vector<Knot> grid=knots;
 vector<double> prices{(q(1,20)/L).l};
 for(double v=0x1p-12;v<2.e6/L.l;v*=2)if(v>prices[0])prices.push_back(v);
 prices.push_back(2.e6/L.l);
 require(prices.back()*L.l>1.e6,"upper price");
 if(sharp){
   center();
   for(double s:{1-radius,1+radius}){
     prices.push_back(s);
     grid.push_back({s,coeff*square(I(s)-1),0});
   }
   sort(grid.begin(),grid.end(),[](Knot a,Knot b){return a.x.l<b.x.l;});
   sort(prices.begin(),prices.end());
 }
 for(size_t j=1;j<prices.size();j++){
    for(size_t i=1;i<grid.size();i++){
       box(grid[i-1],grid[i],{prices[j-1],prices[j]});
    }
 }
 printf("PASS d %d, %lld leaves, %lld tests, %zu prices\n",n,leaves,visits,cache.size());fflush(stdout);
}
int main(int argc,char** argv){
 arithmetic_check();setbuf(stdout,nullptr);
 require(argc>=3,"usage: verifier table.txt ../uniform-small/all.log [specific d]");
 ifstream f(argv[1]),g(argv[2]);
 string line;
 for(int i=0;i<3;i++)getline(g,line);
 int dmax=argc>3?atoi(argv[3]):424;
 for(int d=3;d<=dmax;d++){
   int idx=0;i64 E=0;
   g>>idx>>E;require(g&&idx==d-2&&E>0&&E<100000000000LL,"slope table");
   getline(g,line);
   if(argc>3&&d!=dmax)continue;
   setup(f,E);
   require(d==n,"dimension");
   verify();
 }
}

