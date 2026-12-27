// Directed, single-thread interval check of small rows in ten.md.
// Existing MPFR interval primitives, including low-root certification.
#define main omit_support_main
#include "../../support-check.cpp"
#undef main

I Exp(I a){
 auto e=[](double x,mpfr_rnd_t d){
   require(mpfr_set_d(R.a,x,MPFR_RNDN)==0,"import");
   mpfr_exp(R.v,R.a,d);
   double y=mpfr_get_d(R.v,d);
   require(isfinite(y),"nonfinite exp");
   return y;
 };
 return {e(a.l,down),e(a.r,up)};
}

I thirds=I(1)/3, shift=I(14)/100;
struct Band {
 I B, c, maxw, scale, qscale;
 Band(I L){
   I nu=Exp(-I(L.l)),n2=Exp(-I(L.r));
   B=(1/nu-nu)/L.l;
   c=(1-nu)/L.r; // lower bound valid across band
   maxw=(1/n2-n2)/(L.r*square(L.r))+shift;
   scale=I(16)*L.l*square(L.l)/(81*square(1-nu)*B);
   qscale=I(4)*L.l/(9*(1-nu)*(B-2));
 }
 bool pass(I w,I C,I R0,I tau) const{
   I b=1-tau/B;
   I r=I(328)/1000-qscale*w*R0;
   return b.l>0 && (scale*w*square(w*C)).r<(I(9)/5*r*square(b)).l;
 }
};

// Native proposals must pass both the equal-cost test and Z² >= lambda.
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
   if(square(z).l>=lam&&ph(1-z).l>ph(1+z+lam).r)return z.r;
 }
 return 1;
}

// H<e uses lambda=t*x². For H>=e use lambda=2*x*t.
// Across the switching point, boxes in either family may overlap.
bool shortTest(const Band& B,I x,I t,bool underE){
 I H1=1+I(x.l),H2=1+I(x.r);
 if(underE&&ln(H1).l>1)return true;
 if(!underE&&ln(H2).r<1)return true;
 I l=underE?square(x)*t:2*x*t;
 if(underE && (1-I(x.r)+l.l).l>0 && ph(1-I(x.r)+l.l).r<ph(H2).l)return true;
 I s(max(0.,multiplier(H1,l.r).l),multiplier(H2,l.l).r);
 I w=I(s.r)+shift;
 I Z=mate(l.r),W=Z*(Z+l.r);
 if(Z.r<1)W=W-2*Z*ph(1-Z)/(-ln(1-Z));
 I X=H1-(l.l>1.e-10?low(l.l,max(2.,s.r)).r:1.);
 I A=max((H1-s.r+(s.l>=2?low(l.r,s.l).l:0.)).l,(square(X)/(3*(H2+1))).l);
 I tau=2+I(max(1.,l.r));
 if(!B.pass(w,Z/X,l.r/X,tau))return false;
 if(l.l<=3&&!B.pass(w,(W+30*Z)/(X*(A+30)),l.r*(l/2+30)/(X*(A+30)),tau))return false;
 if(l.r>=3&&!B.pass(w,W/(X*A),square(l)/(2*X*A),tau))return false;
 return true;
}

bool longTest(const Band& B,I x,I t){
 I H1=1+I(x.l),H2=1+I(x.r);
 I s=2*x*(1-t)/ln(1+x);
 if((s+shift).l>B.maxw.r)return true;
 I w=min((2*I(x.r)*(1-I(t.l))/ln(H2)+shift).r,B.maxw.r);
 if((I(8)*w/(9*B.c*x)).r<.32799)return true;
 I tau=2+2*x*t;
 if(!B.pass(w,1/x,2*t,tau))return false;
 I A=H1-(w-shift);
 if(A.l<=0)return false;
 return B.pass(w,(2*t+1/x)/A,2,tau);
}

long long checked=0;
void visit(const Band& B,I x,I t,int mode,int n=0){
 if(mode==2?longTest(B,x,t):shortTest(B,x,t,mode==0)){
   ++checked;
   return;
 }
 if(n>50){
   printf("failure: mode %d x %.15g %.15g t %.15g %.15g B %.15g\n",mode,x.l,x.r,t.l,t.r,B.B.l);
   fflush(stdout);
   throw runtime_error("unresolved");
 }
 if((x.r-x.l)>x.l*(t.r-t.l)*(mode==0?2:1)){
   double a=x.mid();
   visit(B,{x.l,a},t,mode,n+1);
   visit(B,{a,x.r},t,mode,n+1);
 }else{
   double a=t.mid();
   visit(B,x,{t.l,a},mode,n+1);
   visit(B,x,{a,t.r},mode,n+1);
 }
}

#ifndef TEN_GUARD
int main(){
 Band all({10,15});
 require(all.maxw.r<970,"support");
 require(all.pass(I(215)/100,I(76)/100,1,3),"tiny");
 visit(all,{1./128,1.72},{0,thirds.r},0);
 visit(all,{1.71,10},{0,1},1);
 printf("H<=11: %lld boxes\n",checked);
 for(double a=10,b;a<15;a=b){
   b=a+(a<10.5?.0625:a<11.5?.125:.5);
   Band B({a,b});
   visit(B,{10,40000},{0,1},2);
 }
 printf("verified %lld total boxes\n",checked);
 return 0;
}
#endif
