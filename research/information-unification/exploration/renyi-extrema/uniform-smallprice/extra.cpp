// Necessary parameter bounds for a nonpositive additional column.
// See extra.md.  Only the weak-column case above the matched point
// needs any interval subdivision.
#include "scalar.hpp"

void prove(int low,int top,int gamma){
    printf("h=[%d,%d]/1000, gamma=%d/1000\n",low,top,gamma);
    I g=q(gamma);
    cover<2>("nonpositive extra",
      {I(q(low).l,q(top).r),I(q(low+40).l,1)},{1,1},
      [&](const array<I,2>& b){
        I h=b[0],x=b[1];
        x.l=max(x.l,(h+q(40)).l);
        x.r=min(x.r,(2*h/(2-h)).r);
        if(x.l>x.r)return true;
        I K=1+g*h;
        auto T=[&](I y){return sq(h/y)*(2+y)/(2-h);};
        I X=x.l, diff=T(X)-K;
        if(diff.r<=0)return true;
        I Q=high(x.r,0).value/lowdef(-h.l,0).value;
        double cap=(Q/(h*K)-1/x).r;
        if(cap<.5)return true;
        for(double L:{.5,cap}){
            // A proposed lower bound for (x^3/L)^(1/4).
            I y=(1-1.e-12)*sqrt(sqrt(x.l*x.l*x.l/L));
            require(y.l>0 && (sq(sq(y))*L).r<(X*X*X).l,"fourth root");
            if((diff/X+L*(T(y)-K)).r>=0)return false;
        }
        return true;
    });
}

int main(){
    setbuf(stdout,nullptr);
    arithmetic_check();
    prove(260,300,0);
    prove(300,375,380);
    prove(375,500,480);
    prove(500,625,550);
    prove(625,750,640);
    puts("PASS nonpositive extra");
}
