#include "../uniform-small/interval.hpp"
static unsigned long long tests,leaves;double maxdepth;
I pos(I x){return {max(x.l,0.),max(x.r,0.)};}
I cached(double t,bool neg){
 static map<double,I> save[2];
 auto &st=save[neg];
 auto it=st.find(t);if(it!=st.end())return it->second;
 I val=neg?exneg(t):ln(1+I(t));if(st.size()<25000)st.emplace(t,val);
 return val;
}
I Lr(I r){return {cached(r.l,false).l,cached(r.r,false).r};}
I E(I v){return {cached(v.r,true).l,cached(v.l,true).r};}
I pr(double r){return (I(1)/r+I(.5))*Lr(r)-1;}
I Pz(double v){return (1/(1-E(v))-.5)*v-1;}

I q(double t){return t*(ln(t)-1)+1;}
I sigmin=I(1.25),k=.5;
bool test(I r,I v,I &l){
 ++tests;
 I u=E(v),z=1-u,H=1+r,L=Lr(r);
 I psi(pr(r.l).l,pr(r.r).r),psiz(Pz(v.l).l,Pz(v.r).r);
 I xmax=2*I(r.r)/Lr(r.r)-2;
 if((2*z-r*(xmax+k)).l>0)return true;
 I m=(Lr(r.r)+v.l).l; I b=H*sq(1-exneg(m))/(m-1+exneg(m));
 I s0(sigmin.l,2);
 if(b.r<sigmin.l)return true;
 s0.meet({sigmin.l,b.r});
 I p=psi/L, qz=psiz/v;
 l.meet({0.,(2*r-2*L).r});
 l.meet({(sigmin*v-2*z).l,(s0*v-2*z).r});
 l.meet({((2*r*p-2*z*qz)/(p+qz)).l,200});
 I s(((2*I(r.l)-l.r)/Lr(r.l)).l,((2*I(r.r)-l.l)/Lr(r.r)).r);
 s.meet({2.,(xmax+2).r});
 s0.meet((2*z+l)/v);
 I x=s-2;
 I D=r*s*psi;
 I D0=z*s0*psiz;
 I bh=D/D0;
 bh.r=min(bh.r,(r/z).r);
 I Vi=2/(x+k);
 if(bh.r<Vi.l)return true;
 I M=l+sq(pos(k-l/2))/4;
 I bl=(2*r+Vi*M)/(2*z+M);
 if(bh.r<bl.l)return true;
 I beta(max(bl.l,Vi.l),bh.r);
 if(s.l<4 && (q(s.l/2)-q(s0.l/2)).l<=0)return false;
 // We only use the upper bound on F.
 I F=r-L-s*sq(L)/4;
 if((2*I(r.l)-2*Lr(r.l)).l>=l.r)F=I(r.l)-Lr(r.l)-(2*I(r.l)-l.r)*Lr(r.l)/4;
 I A=s*F;
 I B=s0*(z-u*v)-sq(z);
 I C=A-beta*B;
 if(C.r>=0)return false;
 I d=2*H-s,d0=s0-2*u;
 d.l=max(d.l,r.l);
 d0.l=max(d0.l,(2*(1-(1+I(v.l))*exneg(v.l))/v).l);
 I U=H/d-beta*u/d0-I(.5);
 if(U.l>0|| (U*sq(l)-2*C).l>0)return true;
 return false;
}
void solve(I r,I v,I l,int d=0){
 
 maxdepth=max(maxdepth,1.*d);
 try{if(test(r,v,l)){++leaves;return;}}catch(Empty&){++leaves;return;}
 if(d>90){
 printf("FAIL %.13g %.13g %.13g, tests %llu\n",r.mid(),v.mid(),l.mid(),tests);
 fflush(stdout);throw runtime_error("unresolved");
 }
 double w1=r.width()/(r.l+1),w2=v.width()/(v.l+1),w3=l.width()/(l.l+1);
 if(w1>=max(w2,w3)){solve({r.l,r.mid()},v,l,d+1);solve({r.mid(),r.r},v,l,d+1);}
 else if(w2>=w3){solve(r,{v.l,v.mid()},l,d+1);solve(r,{v.mid(),v.r},l,d+1);}
 else{solve(r,v,{l.l,l.mid()},d+1);solve(r,v,{l.mid(),l.r},d+1);}
}
I g(I w){I y=1-exneg(w);return sq(y)/(w-y);}
I Phi(I w){I y=1-exneg(w);return 2-w*y/(w-y);}
void crossing(double a,double b,int d){
 I h=exneg(-Phi(b));
 if((2/h-h+1-k).l>0)return;
 if(a>0&&(h*g(a)-sigmin).r<0)return;
 require(d<40,"upward crossing");
 crossing(a,(a+b)/2,d+1);crossing((a+b)/2,b,d+1);
}
void verify(double sigma_min,double coefficient){
 sigmin=nearby(sigma_min,false); k=nearby(coefficient,true);
 tests=leaves=0;maxdepth=0;
 require((2/I(1.015625)-I(.015625)-k).l>0,"small r");
 require((ln(I(1.015625))-I(15)/1000).l>0,"small v");
 require((g(I(3.125))*exneg(I(-1))-sigmin).r<0,"crossing ray");
 crossing(0,3.125,0);
 solve({.015625,54},{.0146484375,48},{0,60});
 printf("PASS sigma>=%.7g k=%.7g %llu leaves, %llu tests, depth %.0f\n",
       sigma_min,coefficient,leaves,tests,maxdepth);fflush(stdout);
}
int main(){
 arithmetic_check();
 verify(1.25,.0625);
 verify(1.28125,.1875);
 verify(1.3125,.3125);
 verify(1.375,.5);
 verify(1.5,.75);
 verify(1.625,.9375);
 verify(1.75,1.25);
 verify(1.8,1.375);
 verify(1.85,1.5);
 verify(1.875,1.6);
 verify(1.9,1.6875);
 verify(1.9375,1.75);
 verify(1.95,1.8);
 verify(1.96875,1.875);
 verify(1.98,1.9);
 verify(1.984375,1.9375);
}
