#include "../uniform-small/interval.hpp"
using namespace std;
I phi(I r){return r*ln(r)-r+1;}
double bin_upper(double y,double h){
   // Find a binary test. Its proof uses directed arithmetic below.
   auto g=[](double t){return t*log(t)-t+1;};
   double r=0,Q=4;
   for(int j=12;j<96;++j){
      double z=j*.01;
      double a=.5,b=Q;
      for(int k=0;k<12;++k){
          double q=.5*(a+b),v=q*z;
          double e=v*v-(2+y)*g(1+v);
          if(e>0&&e+q*(z*z-(2-h)*g(1-z))>0)b=q;
          else a=q;
      }
      if(b<Q)r=z*b,Q=b;
   }
   require(Q>r&&r>0,"binary proposal");
   I v=r,z=v/Q;
   I e=sq(v)-(2+I(y))*phi(1+v);
   require(e.l>0&&(e+Q*(sq(z)-(2-I(h))*phi(1-z))).l>0,"binary certificate");
   return Q;
}
int main(){
   arithmetic_check();
   int count=0;
   for(int l=100;l<350;++l){
      I h=I(l,l+1)/1000;
      if(l==100)h.l=.09999;
      I c=2-h;
      double al=(1+h/6).l,ah=(2/c).r;
      vector<pair<I,I>> A;
      for(int j=0;j<20;++j){
         I w=al+(I(ah)-al)*I(j,j+1)/20;
         double Q=bin_upper((h*w).r,h.l);
         A.push_back({w,1/(w*Q)});
      }
      for(double p=(h*al).l;p<.532;){
         I y(p,p+.002);p=y.r;
         double Q=bin_upper(y.r,h.l);
         I ej=h/(y*Q);
         for(auto [w,e]:A){
            ++count;
            if(y.r<(h*w).l||(ej+e).l>1)continue;
            I T=(2+w*h)/(c*sq(w)),U=(2+y)*sq(h)/(c*sq(y));
            if((T-ej*(T-U)).r<1)continue;
            printf("bad h%g y%g w%g Tf%g\n",h.l,y.l,w.l,(T-ej*(T-U)).r);
            return 1;
         }
      }
   }
   printf("PASS uniqueness of tiny index, %d boxes\n",count);
}
