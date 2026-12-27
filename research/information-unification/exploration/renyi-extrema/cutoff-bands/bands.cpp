// Single-threaded upper certificate for saturated profiles, k=4,5,6.
// Scalar tests follow ../higher/bands.cpp. See README.md for the proof.
// The infinite-band marker only labels and schedules splits. Final
// certification uses the analytic envelope over the full ray v >= 50.
#include <mpfr.h>
#include <cstdlib>
#include <memory>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <stdexcept>
#include <limits>
using namespace std;
using Z=long long;
constexpr Z D=10000000, INF=1000*D;
constexpr int NC=20,NM=45,NE=240,NT=10,NS=112;
constexpr int cg[NC+1]={0,50,100,200,300,400,500,600,700,750,800,850,900,925,950,965,975,985,990,995,1000};
constexpr int mu[NM]={-10000,-3000,-2000,-1700,-1400,-1200,-1000,-800,-700,-600,-500,-400,-300,-250,-200,-150,-100,-50,-25,0,25,50,100,150,200,250,300,400,500,600,700,800,1000,1250,1500,2000,2500,3000,3500,4000,5000,6000,8000,12000,20000};
constexpr int cuts[]={0,25,50,75,100,125,150,175,200,225,250,280,320,360,400,450,500,560,630,700,800,1000,1400,2000,3000,5000};
constexpr int N=sizeof cuts/sizeof cuts[0];
static_assert(numeric_limits<long>::digits>=63);
void ck(bool t){if(!t)throw runtime_error("unverified inequality");}
Z ceildiv(Z a,Z b){return a/b+(a%b>0);}
Z floordiv(Z a,Z b){return a/b-(a%b<0);}
constexpr auto dn=MPFR_RNDD,up=MPFR_RNDU;
struct Scalar{
 mpfr_t x,y,z;
 Scalar(){mpfr_inits2(128,x,y,z,(mpfr_ptr)0);}
 ~Scalar(){mpfr_clears(x,y,z,(mpfr_ptr)0);}
 // Enclose D*phi(1+v*w/D^2)/(v/D)^2 or the tangent at w0/D.
 // w,w0 signed. With v=0 use continuous extension.
 Z line(Z v,Z w,Z w0,mpfr_rnd_t d){
  ck(v>=0&&v<=50*D&&abs(w)<=20*D&&abs(w0)<=20*D);
  if(!v){Z a=2*w*w0-w0*w0;return d==up?ceildiv(a,2*D):floordiv(a,2*D);}
  Z r=D*D+v*w, r0=D*D+v*w0;
  ck(r0>0);
  auto s=r>=0?d:(d==up?dn:up);
  mpfr_set_si(x,r0,s);
  mpfr_div_si(x,x,D*D,s);
  mpfr_log(x,x,s);
  mpfr_mul_si(y,x,r,d);
  mpfr_sub_si(y,y,v*w0,d);
  mpfr_mul_si(y,y,D,d);
  mpfr_div_si(z,y,v*v,d);
  ck(mpfr_fits_slong_p(z,d));
  return mpfr_get_si(z,d);
 }
 // Upper enclosure for the magnitude of the low deviation at cost <= 1.
 Z low(Z v){
  if(v>=D)return ceildiv(D*D,v);
  Z l=0,r=min(2*D,ceildiv(D*D,v?v:1));
  while(r-l>1){
   Z t=(l+r)/2;
   if(line(v,-t,-t,dn)>=D)r=t;else l=t;
  }
  ck(v*r>=D*D||line(v,-r,-r,dn)>=D);
  return r;
 }
 // Endpoints at cost cg[i]/1000 on high branch
 Z high(Z v,int i,bool top){
  if(!i)return 0;
  Z C=cg[i]*(D/1000);
  Z l=0,r=20*D;
  ck(line(v,r,r,dn)>=C);
  while(r-l>1){
   Z t=(l+r)/2;
   if(top?line(v,t,t,dn)>=C:line(v,t,t,up)>C)r=t;else l=t;
  }
  if(top)ck(line(v,r,r,dn)>=C);
  else ck(line(v,l,l,up)<=C);
  return top?r:l;
 }
} scalar;
struct Info{Z d[NM]={},g[NC+1]={};};
struct Band{
 Z l,r;
 Band *left=nullptr, *right=nullptr;
 Info tab[NE+1];
 void init(){
  if(l>=50*D){
   ck(l==50*D && r==INF);
   // v>=50. P=Z_+(1). Then P/v<=1/5, and |z_-|<=1/50.
   ck(scalar.line(50*D,10*D,10*D,dn)>=D);
   for(auto &t:tab){
    for(int q=0;q<=NC;q++)t.g[q]=-2*cg[q]*(D/1000);
    for(int i=0;i<NM;i++)t.d[i]=D/5+D/2500+ceildiv(max(0,-2000-mu[i])*D,2500000);
   }
   return;
  }
  ck(r<=50*D);
  for(auto &t:tab)fill_n(t.g,NC+1,-1000*D);
  for(int m=0;m<NT;m++){
   Z a=l+(r-l)*m/NT,b=l+(r-l)*(m+1)/NT;
   ck(a<b);
   Z x[NC+1],y[NC+1];
   for(int c=0;c<=NC;c++){
    x[c]=scalar.high(a,c,false);y[c]=scalar.high(b,c,true);
    ck(x[c]<=y[c]);
   }
   Z z[NS+1],L[NS+1],ztop=scalar.low(a);
   ck(ztop<=2*D);
   for(int i=0;i<=NS;i++){
    z[i]=ztop*(NS*NS-(NS-i)*(NS-i))/(NS*NS);
    L[i]=100*D;
   }
   for(int i=0;i<NS;i++){
    Z mid=(z[i]+z[i+1])/2;
    for(int j:{i,i+1})L[j]=min(L[j],scalar.line(a,-z[j],-mid,dn));
   }
   for(int i=0;i<=NS;i++)ck(abs(L[i])<=5*D);
   for(int f=0;f<=NE;f++){
    auto &t=tab[f];Z ymax=y[NC];
    ck(ymax>0 && ymax<=20*D);
    Z P=max(0LL,ymax-((120+f)*(D/100))*D/ymax);
    ck(P<=20*D);
    for(int c=0;c<=NC;c++)
     t.g[c]=max(t.g[c],ceildiv(max(x[c]*(x[c]-P),y[c]*(y[c]-P)),D)-2*cg[c]*(D/1000));
    Z base[NS+1];
    for(int i=0;i<=NS;i++)base[i]=z[i]*(z[i]+P);
    for(int j=0;j<NM;j++){
     Z w=(2000+mu[j])*(D/1000),best=0;
     if(w<0){
      Z cap=a>D?ceildiv( (D*D/a+1)*D,a):D;
      best=base[NS]-w*cap;
     }else{
      for(int i=0;i<=NS;i++)best=max(best,base[i]-w*L[i]);
     }
     t.d[j]=max(t.d[j],ceildiv(best,D));
    }
   }
  }
 }
};
int n;Z T;
Band *B[8];int levels[8];
// Only a positive row certificate can accept a tuple.
bool high(Info& t,Z*d){
 for(int c=NC-1;c>=0;c--){
  bool ok=false;
  for(int i=0;i<NM;i++){
   Z y=mu[i]*(D/1000000);
   if(d[i]+y*(1000-cg[c])+t.g[c]<=T&&d[i]+y*(1000-cg[c+1])+t.g[c+1]<=T){ok=true;break;}
  }
  if(!ok)return false;
 }
 return true;
}
bool check(){
 for(int i=0;i<n;i++)levels[i]=NE;
 for(int rep=0;rep<30;rep++){
  bool done=true;
  for(int h=n-1;h>=0;h--){
   Z d[NM]={};
   for(int j=0;j<n;j++)if(h!=j)for(int ii=0;ii<NM;ii++)d[ii]+=B[j]->tab[levels[j]].d[ii];
   auto *tab=B[h]->tab;
   int a=0,b=levels[h];
   if(high(tab[b],d))continue;
   if(!high(tab[0],d))return false;
   while(b-a>1){int m=(a+b)/2;if(high(tab[m],d))a=m;else b=m;}
   levels[h]=a;done=false;
  }
  if(done){
   for(int i=0;i<NM;i++){
    Z w=mu[i]*(D/1000);
    for(int j=0;j<n;j++)w+=B[j]->tab[levels[j]].d[i];
    if(w<=T)return true;
   }
   return false;
  }
 }
 return false;
}
vector<unique_ptr<Band>> nodes;
Band *make(Z l,Z r){
 ck(l<r&&nodes.size()<512);
 nodes.emplace_back(new Band());
 auto t=nodes.back().get();
 t->l=l;t->r=r;
 return t;
}
Band *tree(int a,int b){
 auto t=make(cuts[a]*(D/100), b==N?INF:cuts[b]*(D/100));
 if(b==a+1){t->init();return t;}
 int m=(a+b)/2;
 auto L=t->left=tree(a,m),R=t->right=tree(m,b);
 for(int j=0;j<=NE;j++){
  for(int q=0;q<=NC;q++)t->tab[j].g[q]=max(L->tab[j].g[q],R->tab[j].g[q]);
  for(int i=0;i<NM;i++)t->tab[j].d[i]=max(L->tab[j].d[i],R->tab[j].d[i]);
 }
 return t;
}
int ok,excluded,tail,tested;
Z U;
void visit(int depth){
 ck(depth<70&&++tested<20000000);
 for(int i=1;i<n;i++)ck(B[i-1]==B[i] || B[i-1]->r<=B[i]->l);
 if(B[0]->l>=4*D){++excluded;return;}
 if(B[0]->r<=D){
  Z u=0;
  for(int i=1;i<n;i++){
   Z l=B[i]->l;
   // If l<=D the transfer test fails since U<D.
   u+=l<=D?D:ceildiv(ceildiv(D*D,l)*D,l);
  }
  if(u<=U){++tail;return;}
 }
 if(check()){++ok;return;}
 int pos=-1;
 // Scheduling only. An unresolved interval always splits or aborts.
 double sc=0;
 for(int i=0;i<n;i++){
  auto t=B[i];
  if(t->l>=50*D)continue;
  double y=double(t->r-t->l)/(D+t->l);
  if(t->r<=D)y*=.25;
  if(y>sc){sc=y;pos=i;}
 }
 ck(pos>=0);
 auto t=B[pos];
 if(!t->left){
  ck(t->r<=50*D && t->r-t->l>=2*NT);
  Z mid=(t->l+t->r)/2;
  t->left=make(t->l,mid);t->right=make(mid,t->r);
  t->left->init();t->right->init();
 }
 auto a=t->left,b=t->right;
 ck(a->l==t->l&&a->r==b->l&&b->r==t->r);
 // Every sorted assignment to repeated copies of one interval
 // puts a prefix in the left child and a suffix in the right.
 ck(!pos||B[pos-1]!=t);
 int end=pos;
 while(end<n&&B[end]==t)++end;
 for(int h=pos;h<=end;h++){
  for(int i=pos;i<end;i++)B[i]=i<h?a:b;
  visit(depth+1);
 }
 for(int i=pos;i<end;i++)B[i]=t;
}
int main(){
 printf("MPFR %s, GMP %s\n",mpfr_get_version(),gmp_version);
 ck(cuts[0]==0&&cuts[N-1]==5000);
 for(int i=1;i<N;i++)ck(cuts[i-1]<cuts[i]);
 ck(cg[0]==0&&cg[NC]==1000);
 for(int i=1;i<=NC;i++)ck(cg[i-1]<cg[i]);
 auto root=tree(0,N);
 for(n=5;n<=7;n++){
  T=(n==5?120069:n==6?147268:173724)*(D/100000);
  U=(n==5?235:n==6?220:200)*(D/1000);
  ok=excluded=tail=tested=0;
  fill_n(B,n,root);
  visit(0);
  printf("PASS d=%d k=%d direct=%d transfer=%d excluded=%d visits=%d bands=%zu\n",
         n+1,n-1,ok,tail,excluded,tested,nodes.size());
  fflush(stdout);
 }
}
