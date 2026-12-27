// Integer upper certificate for saturated profiles, k=2,3. Single threaded.
#include <mpfr.h>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <stdexcept>
#include <limits>
using namespace std;
using Z=long long;
constexpr Z D=10000000;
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
  return top?r:l;
 }
} scalar;
struct Info{Z d[NM]={},g[NC+1]={};};
struct Band{
 Z l;
 Info tab[NE+1];
 void init(int id){
  l=cuts[id]*(D/100);
  if(id==N-1){
   // v>=50. P=Z_+(1). Then P/v<=1/5, and |z_-|<=1/50.
   ck(scalar.line(50*D,10*D,10*D,dn)>=D);
   for(auto &t:tab){
    for(int q=0;q<=NC;q++)t.g[q]=-2*cg[q]*(D/1000);
    for(int i=0;i<NM;i++)t.d[i]=D/5+D/2500+ceildiv(max(0,-2000-mu[i])*D,2500000);
   }
   return;
  }
  for(auto &t:tab)fill_n(t.g,NC+1,-1000*D);
  for(int m=0;m<NT;m++){
   const Z width=(cuts[id+1]-cuts[id])*(D/100)/NT;
   Z a=l+width*m,b=a+width;
   ck(m+1<NT||b==cuts[id+1]*(D/100));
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
Band B[N];int ids[4],levels[4];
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
   for(int j=0;j<n;j++)if(h!=j)for(int ii=0;ii<NM;ii++)d[ii]+=B[ids[j]].tab[levels[j]].d[ii];
   auto *tab=B[ids[h]].tab;
   int a=0,b=levels[h];
   if(high(tab[b],d))continue;
   if(!high(tab[0],d))return false;
   while(b-a>1){int m=(a+b)/2;if(high(tab[m],d))a=m;else b=m;}
   levels[h]=a;done=false;
  }
  if(done){
   for(int i=0;i<NM;i++){
    Z w=mu[i]*(D/1000);
    for(int j=0;j<n;j++)w+=B[ids[j]].tab[levels[j]].d[i];
    if(w<=T)return true;
   }
   return false;
  }
 }
 return false;
}
int ok,bad,tail;
void rec(int i,int j){
 if(i==n){
  Z u=0;
  for(int q=1;q<n;q++){
   Z t=cuts[ids[q]];
   u+=t?ceildiv(10000*D,t*t):D;
  }
  if(u<=D/4&&cuts[ids[0]+1]<=100){++tail;return;}
  if(check()){++ok;return;}
  if(++bad<=10){
   printf("unresolved ");for(int q=0;q<n;q++)printf("%d ",cuts[ids[q]]);
   printf("levels ");for(int q=0;q<n;q++)printf("%d ",levels[q]);printf("\n");
  }return;
 }
 for(int z=j;z<N;z++){if(!i&&cuts[z]>=250)break;ids[i]=z;rec(i+1,z);}
}
int main(){
 ck(cg[0]==0&&cg[NC]==1000);
 for(int i=1;i<=NC;i++)ck(cg[i-1]<cg[i]);
 for(int z=0;z<N;z++)B[z].init(z);
 for(n=3;n<=4;n++){
  T=(n==3?62816:91991)*(D/100000);ok=bad=tail=0;rec(0,0);
  printf("n %d certified %d unresolved %d transferred %d\n",n,ok,bad,tail);fflush(stdout);
  if(bad)return 1;
 }
}
