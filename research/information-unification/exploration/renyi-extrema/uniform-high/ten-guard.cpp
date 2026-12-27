// Remaining directed estimates in ten.md. MPFR with binary64 precision.
#define TEN_GUARD
#include "ten-small.cpp"

I Yclip=I(100)/99, eta=I(9)/10;
bool polynomial(I S,I s,I L,I w,I Y){
 if(w.r<=0)return true;
 I intercept=(1-shift/s)*Y-1/s;
 w=I(w.r);
 I p=S*square(w)/2,r=eta*Y/(2*S*L);
 if((intercept-w-p).l>0)return true;
 if((r-p).l<0)return false;
 // Convex minorant. Propose a tangency point and verify both ends
 // of its tangent with outward rounding.
 p=I(p.r);
 r=I(r.l);
 double a=0,b=1;
 for(int i=0;i<18;i++){
   double h=(a+b)*.5;
   if(-w.r+2*p.r*(1-h)+r.l*h*(2+2*h+4*h*h/3)<0)a=h;
   else b=h;
 }
 I h=a;
 I Q=intercept-w*h-p*square(1-h)+r*square(h)*(1+h*(2+h)/3);
 I g=-w+2*p*(1-h)+r*h*(2+2*h+4*square(h)/3);
 return (Q-h*g).l>0&&(Q+(1-h)*g).l>0;
}

long long modified=0;
void adjustments(I L,I M,int n=0){
 I S=M/square(L);
 if(S.l>1)return;
 S=I(S.l,min(1.,S.r));
 auto val=[](I t){return (Exp(t)-Exp(-t))/(t*square(t));};
 I s=M*I(val(L.l).l,val(L.r).r);
 I c=(1-Exp(-I(L.l)))/L.r;
 I x=s.l,b=1;
 for(int i=0;i<10;i++)b=I((ln(x*b)/2+1/x).l);
 I Y0=c*b*(b-1);
 I Ybase=Y0+30*c*(b-1/s)/s;
 I w=b+1-ln(x*b)+Yclip/(c*(b-1/s))-2/s;
 if(polynomial(S,s,L,33/s,Ybase)
    &&(Y0.l>=Yclip.r||polynomial(S,s,L,w,Yclip))){
    ++modified;
    return;
 }
 if(n>40){
   printf("failure L %g M %g s %g b %g w %g\n",L.l,M.l,s.l,b.l,w.r);
   fflush(stdout);
   throw runtime_error("unresolved");
 }
 if(L.r-L.l>(M.r-M.l)/M.l){
   double m=L.mid();
   adjustments({L.l,m},M,n+1);
   adjustments({m,L.r},M,n+1);
 }else{
   double m=M.mid();
   adjustments(L,{M.l,m},n+1);
   adjustments(L,{m,M.r},n+1);
 }
}

long long lower=0,upper=0;
I correction(I h){
 I D=-ln(1-h)-h;
 return D/(1+D/10);
}
void lowGuard(I S,I h,I factor,int n=0){
 I m=1-ln(S),w=I(13)/10;
 I lhs=1-Exp(-10*I(S.l)*(1-I(h.r))/w)+eta*(1/w-I(min((I(561)/1000).r,(m/10).r)))*correction(h.l);
 I rhs=factor*I(S.r)*(1-ln(S.r));
 if(lhs.l>rhs.r){++lower;return;}
 if(n>50){
   printf("failure S %g h %g lhs %g rhs %g\n",S.l,h.l,lhs.l,rhs.r);
   fflush(stdout);
   throw runtime_error("unresolved");
 }
 if(S.r-S.l>S.l*(h.r-h.l)){
   double a=S.mid();
   lowGuard({S.l,a},h,factor,n+1);
   lowGuard({a,S.r},h,factor,n+1);
 }else{
   double a=h.mid();
   lowGuard(S,{h.l,a},factor,n+1);
   lowGuard(S,{a,h.r},factor,n+1);
 }
}
void highGuard(I h,int n=0){
 I v=I(9994)/10000;
 I lhs=(1-Exp(-10*(1-I(h.r))*v/(I(128)/100)))/v+eta/(I(21)/10)*correction(h.l);
 if(lhs.l>1){++upper;return;}
 require(n<32,"high guard");
 double a=h.mid();
 highGuard({h.l,a},n+1);
 highGuard({a,h.r},n+1);
}

int main(){
 adjustments({10,15},{1,225});
 printf("modified coefficients: %lld boxes\n",modified);
 lowGuard({(I(1)/225).l,.5},{0,1},I(103)/100);
 lowGuard({.5,eta.r},{0,1},I(1002)/1000);
 highGuard({0,1});
 printf("loss guards: %lld + %lld boxes\n",lower,upper);
 return 0;
}
