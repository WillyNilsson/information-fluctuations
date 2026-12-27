// Scalar controls for the minimum-price compression.
#include "../uniform-small/interval.hpp"
I Q(int n,int d){return I(n)/d;}
I sqrroot(I v){
 require(v.l>=0,"sqrt");
 double a=sqrt(v.l),b=sqrt(v.r);
 while(sq(I(a)).r>v.l&&a>0)a=nextafter(a,0);
 while(sq(I(b)).l<v.r)b=nextafter(b,INFINITY);
 return I(a,b);
}
I cost(I u){return u*ln(u)-u+1;}
I Lminus(I r){return ((1/r+I(1)/2)-1/ln(1+r))/r;}
I Lplus(I z){if(z.l==0)return I(1)/12;if(z.r>=1)return I(1)/2;return (1/z-1/(-ln(1-z))-I(1)/2)/z;}
I maxlam(I r){I z=ln(1+r);return 2*(r-z)/(1+z);}
I ratio_d(I r,I tau){ I H=1+r,Z=ln(H);return 1-H*(1-(2/Z-2/r))-(H-Z)*r/Z*tau; }
I s_of(I z,I l){return (l+2*z)/(-ln(1-z));}
I B_of(I z,I l){return l/2+z*(2*z+l)*Lplus(z);}
I h_of(I z,I l){return z+B_of(z,l)-l/z;}
I W_of(I z,I l){return z*B_of(z,l);}
I F_of(I z,I l,I d){return h_of(z,l)-d*z-W_of(z,l);}
double Uguess(double l,double t){
 double u=exp(-(l+2)/t);
 for(int j=0;j<20;j++){
  double v=exp(-(l+2-2*u)/t);
  u+=(v-u)/(1-2*v/t);
 }
 return u;
}
I lowzero(double l,double t){
 double u=Uguess(l,t);
 for(double h=1e-14;h<.1;h*=2){
  I a(max(0.,u-h)),b(min(1.,u+h));
  if((a.l==0 || (exneg((I(l)+2-2*a)/t)-a).l>0)&& (exneg((I(l)+2-2*b)/t)-b).r<0)return I(a.l,b.r);
 }
 throw runtime_error("low bracket");
}
I Gp(I r,I z,I l){
 return sq(r)-l*r-s_of(z,l)*cost(1+r)-W_of(z,l);
}
double costn(double u){return (u?u*log(u):0)-u+1;}


long long curves=0;
I priced(I m,I t,I u,int j){I z=1-u;return m+(2-t+j)*z-sq(z);}
bool curve_piece(I m,I t,int j,double cap,int dep){
 I u(lowzero(m.r,t.l).l,lowzero(m.l,t.r).r);
 I v=-ln(u),d=t-2*u;
 if(d.l>0){
   I V=u*v*(v*sq(d)+j*(2*d-t*v))/(d*sq(d));
   if(V.l>=0&&(V.r<=cap||t.l>=3.5)){++curves;return true;}
 }
 if(dep>12)return false;
 return curve_piece(m,I(t.l,t.mid()),j,cap,dep+1)&&curve_piece(m,I(t.mid(),t.r),j,cap,dep+1);
}
void curve(I m,int j,I target){
 // J is increasing in price at each fixed multiplier.
 I t=Q(14,10);
 // Numerical t.l differs from 1.4. Replace it by t.l throughout for an upper bound.
 I J0=priced(m.r,t.l,lowzero(m.r,t.l),j);
 I J2=priced(m.l,2,lowzero(m.l,2),j);
 I cap=(target-(J0-J2)/Q(6,10))/Q(28,10);
 if(cap.l>0&&curve_piece(m,I(t.l,3.5),j,cap.l,0)&&
     (!j||curve_piece(m,I(3.5,8),j,cap.l,0)))return;
 if(m.width()<1.e-6){printf("curve fail %.10g\n",m.l);exit(2);}
 curve(I(m.l,m.mid()),j,target);
 curve(I(m.mid(),m.r),j,target);
}

struct PriceRow {
 double right,safe;
 vector<double> dz,rel;
};
vector<PriceRow> panel;
void fill_panel(){
 double a=Q(25,1000).l;
 while(a<1){
  double b=min(1.,a*1.02);
  PriceRow p;
  p.right=b;
  p.safe=min(((a<Q(8,100).l&&b<=Q(8,100).l?Q(38,100):Q(27,100))*sqrroot(a)).l,(Q(62,1000)/sqrroot(b)).l);
  I L1=lowzero(a,2.),L2=lowzero(b,2.);
  for(int j=0;j<=308;j++)p.dz.push_back((L1-lowzero(a,2-j/512.)).r);
  for(int i=1;i<=384;i++){
   double x=i/256.;
   p.rel.push_back(min(((lowzero(a,2+x)-L1)/x).l,((lowzero(b,2+x)-L2)/x).l));
  }
  panel.push_back(p);
  a=b;
 }
}
bool deficit(I h,I x,I l,I T,I rho,I R0){
 int j=max(0,(int)ceil(h.r*512));
 int i=max(1,(int)ceil(x.r*256));
 require(h.r<=j/512.&&x.r<=i/256.&&i<=384&&j<=308,"panel address");
 for(int n=(int)panel.size()-1;n>=0;n--){
   const auto &p=panel[n];
   if(p.right<l.l)break;
   I V=(p.dz[j]-T*p.rel[i-1])/(1+rho);
   if(V.r>p.safe)return false;
   if(p.right>=Q(8,100).l){
      I lin=p.right<Q(25,100).l?Q(5,100)+Q(65,100)*R0:p.right<Q(35,100).l?Q(4,100)+Q(58,100)*R0:p.right<Q(6,10).l?Q(3,100)+Q(52,100)*R0:Q(3,100)+Q(35,100)*R0;
      if((V-lin).r>0)return false;
   }
 }
 return true;
}
bool secant_check(I m){
 I a=lowzero(m.l,2),b=lowzero(m.r,2);
 // At h=.6 use largest price. For the upper derivative at 2 take smallest.
 I buf=(b-lowzero(m.r,Q(14,10).r))/Q(6,10)+a*ln(a)/(2-2*a);
 return buf.l>0;
}
void secant_walk(I m){
 if(secant_check(m))return;
 require(m.width()>1.e-8,"secant");
 secant_walk({m.l,m.mid()});secant_walk({m.mid(),m.r});
}

long long leaves=0,slabs=0;
double maxR=0,maxRat=0,maxMx=0,maxXd=0,md=0;
constexpr int N=1024;
I pTab[N+1];
bool partner(I r,I l,I d,I R0,int i,int j){
 I a=I(i)/N,b=I(j)/N;
 I D=d+R0/r;
 I B=l*pTab[j]+b*(2*pTab[j]-1)+D;
 if(B.r<=0)return true;
 I G=l-a*pTab[i]*(l+2*a);
 if(G.r<=0)return true;

 if(((G+Q(6,10)*b)*B-Q(23,100)).r<0 &&
    ((G+Q(6,10)*b)*B-Q(8,100)-l/2).r<0 &&
    (G*B-Q(32,10)*R0).r<0){++slabs;return true;}
 if(i+1==j)return false;
 return partner(r,l,d,R0,i,(i+j)/2)&&partner(r,l,d,R0,(i+j)/2,j);
}
struct State{
 I r,tau,l,x,d,C;
 I z,h,R0,T0,F;
 int test();
 int slice(int dep){
   int k=tail();
   if(dep==5||k<2||z.width()<.25*r.width())return k;
   State s=*this;
   for(I u:{I(z.l,z.mid()),I(z.mid(),z.r)}){
     s.z=u;double hl=max(h.l,h_of(u.l,l.r).l),hu=min(h.r,h_of(u.r,l.l).r);if(hl>hu)continue;s.h=I(hl,hu);
     int b=s.slice(dep+1);if(b)return b;
   }
   return 0;
 }
 int tail();

};
int State::test(){
 I Z=ln(1+r);
 l=sq(r)*tau;
 double c=min(l.r,maxlam(r.r).r);
 if(r.l>1.72)c=min(c,(I(r.r)-1).r);
 if(l.l>c)return 0;
 l.r=c;
 if(Z.r<1 && (1-I(r.r)+l.l).l>0 && cost(1-I(r.r)+l.l).r<cost(1+I(r.r)).l)return 0;
 I a=r*tau; a.r=min(a.r,(l.r/I(r.l)).r);
 if(a.l>a.r)return 0;
 C=sq(r)*(tau/2+(2-a)*I(Lminus(r.r).l,Lminus(r.l).r));
 d=I(ratio_d(r.r,tau.r).l,ratio_d(r.l,tau.l).r);
 x=(d+C)*r;
 x.l=max(x.l,l.l);
 if(x.l>x.r)return 0;
 double v=min(1.,r.r);
 double p=0;
 for(int k=0;k<32;k++){
  double m=(p+v)/2;
  if(costn(1-m)<=costn(1+r.r) && costn(1+m+l.r)>=costn(1-m) && (l.r+2*m)/(-log1p(-m))>=1.4)p=m;else v=m;
 }
 double zh=min(1.,v+1.e-10);
 if(zh>=1)return 1;
 I htest=cost(1-I(zh));
 if(!(htest.l>cost(1+I(r.r)).r||cost(1+I(zh)+l.r).r<htest.l||s_of(zh,l.r).r<Q(14,10).l))return 1;
 double w=0,t=zh;
 for(int k=0;k<32;k++){
   double m=(w+t)/2;
   double s=(l.l+2*m)/(-log1p(-m));
   auto J=[&](double u){return u*u-l.l*u-s*costn(1+u);};
   if((l.r/m+2-m-(l.r+2*m)/(-log1p(-m))<C.l)||
      (costn(1-m)<costn(1+r.l)&&max(J(r.l),J(r.r))<l.l+(2-s)*m-m*m))w=m;
   else t=m;
 }
 double zl=max(0.,w-1.e-10);
 if(!zl)return 1;
 if(!(B_of(zl,l.r).r<C.l||(cost(1-I(zl)).r<cost(1+I(r.l)).l&&
        max(Gp(r.l,zl,l.l).r,Gp(r.r,zl,l.l).r)<0)))return 1;
 if(B_of(zh,l.r).r<C.l)return 0;
 if(cost(1-I(zh)).r<cost(1+I(r.l)).l&&max(Gp(r.l,zh,l.l).r,Gp(r.r,zh,l.l).r)<0)return 0;
 z=I(zl,zh);
 h=I(h_of(zl,l.r).l,h_of(zh,l.l).r);
 h.l=max(0.,h.l);h.r=min(Q(6,10).r,h.r);
 if(h.l>h.r)return 0;
 return slice(0);
}
int State::tail(){
 I v=-ln(1-I(z.r));
 if(v.r>1&&((1+v)*(I(l.l)+2*cost(1-I(z.r)))-sq(v)*d.r).l<0)return 2;
 I f1=F_of(z.l,l.r,d.r),f2=F_of(z.r,l.l,d.l);
 if(f1.l<=0)return 2;
 F=I(f1.l,f2.r);
 T0=z*(d+I(B_of(z.l,l.l).l,B_of(z.r,l.r).r));
 T0.l=max(T0.l,(h-F).l);T0.r=min(T0.r,(h-F).r);
 if(T0.l>T0.r)return 0;
 R0=F/(1+z/r);
 if(T0.l<=0||(d+l/2+R0*(1+1/r)).l<0)return 3;
 if((R0-Q(15,100)).r>0||(R0-Q(72,100)*l).r>0||
    (R0-Q(125,1000)-Q(28,1000)*l).r>0)return 4;
 I MX=T0*(h+x)/F;
 if(MX.r>Q(56,10).l||x.r>1.5)return 5;
 if(!deficit(h,x,l,T0,z/r,R0))return 7;
 if(!partner(r,l,d,R0,0,N))return 6;
 maxR=max(maxR,R0.r);
 maxRat=max(maxRat,(R0/l).r);
 maxMx=max(maxMx,MX.r);
 maxXd=max(maxXd,x.r);
 md=max(md,d.r);
 return 0;
}
void branch(I r,I tau,int dep=0){
 State t{};t.r=r;t.tau=tau; int k=t.test();
 if(!k){++leaves;return;}
 if(dep>40||leaves>200000){
   printf("fail %d r %.10g %.10g tau %.10g %.10g l %.10g z %.10g %.10g F %.10g %.10g x %.10g R %.10g %.10g d %.10g h %.10g %.10g\n",
      k,r.l,r.r,tau.l,tau.r,t.l.l,t.z.l,t.z.r,t.F.l,t.F.r,t.x.r,t.R0.l,t.R0.r,t.d.r,t.h.l,t.h.r);
   exit(2);
 }
 if(r.width()/r.l>2*tau.width()){
  branch({r.l,r.mid()},tau,dep+1);branch({r.mid(),r.r},tau,dep+1);
 }else{
  branch(r,{tau.l,tau.mid()},dep+1);branch(r,{tau.mid(),tau.r},dep+1);
 }
}
int main(){
 setbuf(stdout,nullptr);arithmetic_check();
 auto high=[](I H,double s,double m,I margin=Q(6,10)){
    require((2*(H-1)-s*ln(H)-m).r<0 && (H+lowzero(m,s)-s-m-margin).l>0,"price floor");
 };
 high(Q(9136,1000),6,3);high(Q(19326,1000),9,10);
 high(Q(12277,1000),7,5);high(Q(13647,1000),7,7,-Q(25,100));
 high(Q(15450,1000),8,7);high(Q(17433,1000),8,10,-Q(35,100));
 require(lowzero(5,Q(14,10).r).r<Q(8,1000).l && lowzero(7,Q(14,10).r).r<Q(2,1000).l,"quotient");
 curve(I(1,2.5),1,Q(184,100));curve(I(2.5,10),0,Q(17,10));curve(I(3,10),0,Q(162,100));curve(I(7,10),0,Q(143,100));curve(I(10,36),0,Q(132,100));
 printf("price curves %lld\n",curves);
 fill_panel(); secant_walk(I(Q(25,1000).l,1));
 for(int i=1;i<N;i++){I z=I(i)/N;pTab[i]=1/z-1/(-ln(1-z));}
 pTab[0]=.5;pTab[N]=1;
 double mesh[]={.0625,.125,.25,.5,.75,1,1.5,2,2.5,3,4,8,17};
 for(int i=1;i<13;++i){
   branch({mesh[i-1],mesh[i]},I(0,(I(1)/3).r));
   printf("r≤%.4g leaves %lld slabs %lld R %.4g R/λ %.4g MX %.4g x %.4g d %.4g\n",mesh[i],leaves,slabs,maxR,maxRat,maxMx,maxXd,md);
 }
}

