// Regular-row pressure on compact ranges. See skew.md.
// Include the binary64 and directed MPFR operations from uniform-small.
#include "../uniform-small/interval.hpp"

I Q(int n,int d){return I(n)/d;}
I mn(I a,I b){return {min(a.l,b.l),min(a.r,b.r)};}
I mx(I a,I b){return {max(a.l,b.l),max(a.r,b.r)};}
I sqr(I a){
 I u=a*a;
 return {max(0.,u.l),u.r};
}
I hull(I a,I b){return {min(a.l,b.l),max(a.r,b.r)};}
I sel(I a,I b,I x,I y){
 if(a.r<b.l)return x;
 if(a.l>b.r)return y;
 return hull(x,y);
}

I theta=Q(82,100),rate=Q(525,1000),cap=Q(43,100),anchor=Q(35,1000);
I gammaU=Q(65,100),gammaD=Q(72,100),fmin0=Q(6,10),floor0=Q(24,100);
struct Test {
 I val,grad[4];
 bool done=false;
 Test(I S,I z,I L,I h,bool high,bool point=false){
   I nu=exneg(L),v=L/(1-nu),d=(1-(1+L)*nu)/sqr(1-nu);
   I omega=L*nu/(1-sqr(nu)),dom=omega*(1/L-1-2*sqr(nu)/(1-sqr(nu)));
   I C=ln(1+nu)-nu*omega;
   I dC=nu*(omega-dom-1/(1+nu));
   if(!point&&(S.r<(8*omega).l||(S*z*(1+1/nu)).r<10)){done=true;return;}
   I x=ln(S),l=ln(z),V=2*z*v-L-ln(1+nu)-x-l,a=S*V-2*omega;
   if(!point&&(a.r<(3*omega).l||(z*v).r<1)){done=true;return;}
   I psi=sqr(z-1)*v+l-(z-1),F=x-1+1/S;
   if(!point){
     auto p0=[](I y,I v){return sqr(y-1)*v+ln(y)-(y-1);};
     auto f0=[](I y){return ln(y)-1+1/y;};
     if((z.l>=1||z.r<=1)&&(z*v).l>.5)
        psi={p0(z.l>=1?z.l:z.r,v.l).l,p0(z.l>=1?z.r:z.l,v.r).r};
     F={f0(high?S.l:S.r).l,f0(high?S.r:S.l).r};
   }
   I Y=sqr(z)*v-z;
   I g,gs,gl,P,ps,pl;
   if(high){
     g=1+gammaU*F/L;gs=gammaU*(S-1)/(sqr(S)*L);gl=-(g-1)/L;
     P=theta*S*F/(L+F);
     ps=theta*(F/(L+F)+(1-1/S)*L/sqr(L+F));
     pl=-P/(L+F);
   }else{
     I lin=1+gammaD*x/L;
     g=mx(lin,fmin0);
     gs=sel(lin,fmin0,0,gammaD/(S*L));gl=sel(lin,fmin0,0,-gammaD*x/sqr(L));
     I p=floor0*(1-S),q=2*sqr(1-S);
     P=omega*mn(p,q);ps=omega*sel(p,q,-floor0,4*(S-1));pl=dom*mn(p,q);
   }
   auto phi=[](I t){return -ln(1-t)-t;};
   I D=h.r>=1?phi(.999):I(phi(h.l).l,phi(h.r).r);
   I Z=theta*D/(L+D),r=rate*mn(cap,mx(0,h-anchor))/L;
   I N=Z+(1-S)*r-S*sqr(g-1)-P, M=N/sqr(g);
   I E=exneg(mx(0,a)*(1-h)), J=(1-h)*sqr(E),U=1-sel(a,0,0,(1-h)*(E-2*J*omega));
   val=S*(F+psi+C)+(1-S+J)*omega+Y*M-E;
   if(val.l>0||point)return;
   I ns=-r-sqr(g-1)-2*S*(g-1)*gs-ps;
   I nl=-Z/(L+D)-(1-S)*r/L-2*S*(g-1)*gl-pl;
   I ms=ns/sqr(g)-2*M*gs/g,ml=nl/sqr(g)-2*M*gl/g;
   grad[0]=x+psi+C-omega+Y*ms+(1-U)*(V-1);
   grad[1]=(2*v-1/z)*(z*(S+M)-S*U);
   grad[2]=S*(sqr(z-1)*d+dC)+(1-S+J)*dom+sqr(z)*d*M+Y*ml
           +(1-U)*(S*(2*z*d-1/(1+nu))-2*dom);
   if(h.l<1){
     I zh=theta*L*h/((1-h)*sqr(L+D));
     I rh=sel(h,anchor,0,sel(h,anchor+cap,rate/L,0));
     grad[3]=Y*(zh+(1-S)*rh)/sqr(g)-mx(0,a)*(E-2*J*omega)-omega*sqr(E);
   }
 }
};

long long regular;
void visit(I S,I z,I L,I h,bool high,int depth=0){
 auto accept=[](){++regular;};
 if(S.l>=.901&&S.r<=1.059&&z.l>=.981&&z.r<=1.019){accept();return;}
 Test A(S,z,L,h,high);
 if(A.done||A.val.l>0){accept();return;}
 I x[4]={S,z,L,h};double priority=0;
 I er=0;
 int j=-1;
 for(int k=0;k<4;k++){
   I radius=A.grad[k]*(x[k]-x[k].mid());
   if(-radius.l>priority){priority=-radius.l;j=k;}
   er=er+radius.l;
 }
 auto mid=Test(S.mid(),z.mid(),L.mid(),h.mid(),high,true);
 if((mid.val+er).l>0){accept();return;}
 if(depth>70||j<0||regular>500000){
   printf("failure: S %.12g z %.12g L %.12g h %.12g val %.9g er %.9g depth %d boxes %lld\n",
     S.mid(),z.mid(),L.mid(),h.mid(),mid.val.l,er.l,depth,regular);fflush(stdout);
   throw runtime_error("unresolved");
 }
 I X=x[j];double m=X.mid();
 x[j]={X.l,m};
 visit(x[0],x[1],x[2],x[3],high,depth+1);
 x[j]={m,X.r};
 visit(x[0],x[1],x[2],x[3],high,depth+1);
}

#ifndef NO_MAIN
int main(){
 arithmetic_check();
 for(int i=-9;i<4;i++){
   double a=ldexp(1.,i);
   for(double z:{.0625,.125,.25,.5,1.,2.,4.}){
    for(double lo:{0.,.25,.5,.75,.9375,.984375,1.}){
      double hi=lo==0?.25:lo==.25?.5:lo==.5?.75:lo==.75?.9375:lo==.9375?.984375:lo==.984375?.999:1.;
      visit({a,2*a},{z,2*z},{6.8,10},{lo,hi},i>=0);
    }
   }
   printf("through S=%g: %lld boxes\n",2*a,regular);fflush(stdout);
 }
}
#endif
