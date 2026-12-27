// Nonregular small and shifted rows, see skew.md.
#define NO_MAIN
#include "regular.cpp"
#undef NO_MAIN

I ph0(I x){return x*ln(x)-x+1;}
double mate(double lam){
 if(lam>=.71829)return 1;
 double a=0,b=1;
 for(int k=0;k<32;k++){
   double z=a+(b-a)*.5;
   if((1-z)*log1p(-z)+z>(1+z+lam)*log1p(z+lam)-z-lam)b=z;
   else a=z;
 }
 for(double d=0x1p-30;d<1;d*=8){
   I z=b+d;
   if(z.r>=1)return 1;
   if(sqr(z).l>=lam&&ph0(1-z).l>ph0(1+z+lam).r)return z.r;
 }
 return 1;
}

struct Band {
 I L,B,c;
 Band(I ell):L(ell){
   I nu=exneg(I(L.l)),n2=exneg(I(L.r));
   B={( (1/nu-nu)/L.l).l,((1/n2-n2)/L.r).r};
   c={((1-nu)/L.r).l,((1-n2)/L.l).r};
 }
 // Minimum via a supporting line on each of three pieces.
 bool check(I H0,I H1,I M) const {
   auto tangent=[&](I a,I b,I C,I slope){
     if((C+slope*b).l>0&&(C+slope*a).l>0)return true;
     double lo=a.l,hi=min(.999999999999,b.r);
     for(int i=0;i<14;i++){
       double h=lo+(hi-lo)*.5;
       double d=1+(-log1p(-h)-h)/L.l;
       if(.82*h/((1-h)*d*d)+slope.l>0)hi=h;
       else lo=h;
     }
     I h=lo,D=-ln(1-h)-h,v=1+D/L.l;
     I g=C+slope*h+theta*D/v,d=slope+theta*h/((1-h)*sqr(v));
     return (g+d*(a-h)).l>0&&(g+d*(b-h)).l>0;
   };
   I p=-H0-H1;
   return tangent(0,anchor,H0,p)
      && tangent(anchor,anchor+cap,H0-M*anchor,p+M)
      && tangent(anchor+cap,1,H0+M*cap,p);
 }
 bool bound(I w,I y,I C,I N,I tau) const{
   I F=sqr(y)*w/c;
   I V=2*y-1;
   I D=F*C;
   if(D.r<V.l)return true;
   I B0=B.l;
   if(tau.r>=B.l)return false;
   I t=(D-V)/(1-tau/B0);
   I i=V-F*N/(B0-2);
   if(i.l<=0)return false;
   return check(I((i*I(L.l)/B0*w).l),I((t*I(L.l)/B0*w).r),
                I(((1-(w-floor0)/B0)*rate).l));
 }
};

// Monotone low-root upper and lower bounds for the auxiliary shift.
double upLow(double price,double s){
 if(price<1.e-9)return 1;
 s=max(s,2.);
 double v=(price+2)/s;
 for(int k=0;k<15;k++)v-=(s*v-2*(1-exp(-v))-price)/(s-2*exp(-v));
 double a=exp(-v);
 for(double t=0x1p-41;t<1;t*=8){
   I z=a*(1+t);
   if(z.r>=1)return 1;
   if(z.l>0&&(2*(z-1)-s*ln(z)-price).r<0)return z.r;
 }
 return 1;
}

bool smallBox(Band const& band,I x,I t,bool under){
 I H1=1+I(x.l),H2=1+I(x.r),Z1=ln(H1),Z2=ln(H2);
 if((under&&Z1.l>1)||(!under&&Z2.r<1))return true;
 I l=under?sqr(x)*t:2*x*t;
 if(under&&(1-I(x.r)+l.l).l>0&&ph0(1-I(x.r)+l.l).r<ph0(H2).l)return true;
 I s=under?I(max(0.,((2*I(x.l)-l.r)/Z1).l),((2*I(x.r)-l.l)/Z2).r)
            :I(max(0.,(2*I(x.l)*(1-I(t.r))/Z1).l),(2*I(x.r)*(1-I(t.l))/Z2).r);
 if(s.l>90)return true;
 s.r=min(s.r,90.);
 I w=I(s.r)+floor0;
 if(l.l>3&&s.l>=8&&H1.l>=10){
    I g=mx(fmin0,1+gammaD*ln(s/band.B)/band.L);
    if((Q(99,100)*band.c*H1*(H1-s)).l>=sqr(s*g).r)return true;
 }
 I Z=mate(l.r);
 I W=Z*(Z+l.r);
 if(Z.r<1)W=W-2*Z*ph0(1-Z)/(-ln(1-Z));
 I X=H1-upLow(l.l,s.r);
 I A=max((H1-s.r+(s.l>0?exneg((l+2)/s).l:0.)).l,(sqr(X)/(3*(H2+1))).l);
 auto pass=[&](I y,I j){
    I top=under?j:mx(j,sqr(w*y)/(Q(99,100)*band.c*X)-A);
    auto C=[&](I k){return (W+k*Z)/(X*(A+k));};
    auto N=[&](I k){return l*(l/2+k)/(X*(A+k));};
    I tau=top.r>0?2+I(max(1.,l.r)):I(0);
    return band.bound(I(w.r),y,mx(C(j),C(top.r)),mx(N(j),N(top.r)),tau);
 };
 for(int n:{60,58,65,75,90,100,55,70,80,85,62,95}){
   I y=Q(n,100);
   if((l.l>3||pass(y,14))&&(l.r<=3||pass(y,0)))return true;
 }
 return false;
}

long long nSmall=0;
void boxes(const Band& B,I x,I t,bool under,int dep=0){
 if(smallBox(B,x,t,under)){++nSmall;return;}
 if(dep>52||nSmall>400000){
   printf("failure: L %g %.12g x %.12g %.12g t %.12g %.12g boxes %lld\n",
          B.L.l,B.L.r,x.l,x.r,t.l,t.r,nSmall);
   fflush(stdout);
   throw runtime_error("unresolved");
 }
 if(x.width()>x.l*t.width()*(under?2:1)){
   double a=x.mid();
   boxes(B,{x.l,a},t,under,dep+1);boxes(B,{a,x.r},t,under,dep+1);
 }else{
   double a=t.mid();
   boxes(B,x,{t.l,a},under,dep+1);boxes(B,x,{a,t.r},under,dep+1);
 }
}

long long nShift=0;
void highShift(I s,I L,int dep=0){
 Band H(L);
 I S=s/H.B;
 if(S.l>16)return;
 I Sp=mx(1,S),Sm=mn(1,S);
 auto F=[](I t){return ln(t)-1+1/t;};
 I r(F(Sp.l).l,F(Sp.r).r);
 I g=mx(fmin0,1+gammaD*ln(Sm)/L)+gammaU*r/L;
 I lower=2*g-1-mx(floor0/s,theta*r/(L+r))-rate*cap/L;
 I b=1,x=s.l;
 for(int i=0;i<10;i++)b=I((ln(x*b)/2+1/x).l);
 I Y=sqr(g)/Q(99,100);
 I price=b+1-ln(x*b)+Y/(H.c*(b-1/s))-1/s;
 if((18*sqr(g)/(s*H.c*b*(b-1))).r<lower.l&&
       ((H.c*b*(b-1)).l>=Y.r||(Q(99,100)*price).r<lower.l)){
    ++nShift;return;
 }
 require(dep<36,"large shift check");
 if(L.width()>s.width()/s.l){
    double m=L.mid();
    highShift(s,{L.l,m},dep+1);highShift(s,{m,L.r},dep+1);
 }else{
    double m=s.mid();
    highShift({s.l,m},L,dep+1);highShift({m,s.r},L,dep+1);
 }
}

int main(){
 arithmetic_check();
 highShift({90,36000},{6.8,10});
 printf("large shifts: %lld boxes\n",nShift);
 for(double a=6.8,b;a<10;a=b){
   b=min(10.,a+(a<7?.1:a<8?.25:.5));
   Band B({a,b});
   require(B.bound(Q(225,100),Q(60,100),Q(76,100),Q(1,100),3),"tiny");
   boxes(B,{1./128,1.72},{0,Q(1,3).r},true);
   boxes(B,{1.71,500},{0,1},false);
   printf("through L=%.12g: %lld boxes\n",b,nSmall);fflush(stdout);
 }
}
