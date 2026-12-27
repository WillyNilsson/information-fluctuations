// Subroutine adapted from ../unequal/small.cpp. The tiny-H case is analytic.
#include "interval.hpp"
I ph(I x){return x*ln(x)-x+1;}
I h(I x){return (x-1)*(x-1)-2*ph(x);}

// Enclose the root in (0,1) of 2(u-1)-s log u = lambda.
// Native computations propose endpoints. Each residual sign is verified.
I lowtest(double lambda,double s){
    require(lambda>0&&s>=2,"low parameters");
    double z=-(lambda+2)/s;
    for(int n=0;n<18;n++){
        double e=exp(z);
        z-=(2*(e-1)-s*z-lambda)/(2*e-s);
    }
    double v=exp(z);
    for(double d=0x1p-44;d<.5;d*=8){
        double l=v*(1-d),r=v*(1+d);
        if(!(l>0&&l<r&&r<1))continue;
        auto residual=[&](I x){return 2*(x-1)-s*ln(x)-lambda;};
        if(residual(l).l>0&&residual(r).r<0)return {l,r};
    }
    throw runtime_error("unverified low root");
}
I price(I H,bool upper){return upper?H-2*ln(H):h(H)/(H-1);}
I multiplier(I H,I lambda){return (2*(H-1)-lambda)/ln(H);}
int leaves;
double margin=1;
void prove(I H,bool upper,int depth=0){
    // Both chosen prices increase on the interval used for that price.
    I lam(price(H.l,upper).l,price(H.r,upper).r);
    // The high multiplier increases in H and decreases in lambda.
    double smin=max(2.,multiplier(H.l,lam.r).l);
    double smax=multiplier(H.r,lam.l).r;
    require(lam.l>0&&smin<=smax,"box");
    I u=lowtest(lam.r,smin),L=lowtest(lam.r,2);
    I lower=I(H.l)+u-smax;
    I higher=lam.r/(1-L)-(1-L);
    I gap=lower-higher;
    if(gap.l>0){
        margin=min(margin,gap.l);
        ++leaves;
        return;
    }
    double c=H.mid();
    require(depth<30&&H.l<c&&c<H.r,"subdivision limit");
    prove({H.l,c},upper,depth+1);
    prove({c,H.r},upper,depth+1);
}
int main(){
    arithmetic_check();
    require(ln(6).l>1.5&&(6-2*ln(6)).r<3,"other highs");
    I z=ln(12);
    require(z.l>2&&(10/z).l>4&&(12*(1-1/(z-1))).l>3,"large highs");
    require((z+I(8)/14-3).l>0,"minimum price obstruction");
    prove({(I(11)/10).l,8},false);
    prove({8,12},true);
    require(margin>(I(2)/1000000).r,"margin");
    printf("PASS high range, %d closed intervals, lower gap > .000002\n",leaves);
    for(auto bounds:vector<pair<double,double>>{{5.99,1.1},{10,1.4},{20,1.8},{50,2.3}}) {
        I s=I(round(100*bounds.first))/100,z0=I(round(10*bounds.second))/10;
        require((2*(z0*s-1)-s*ln(z0*s)).r<3,"interpolation threshold");
    }
    require((2*exneg(-2)-2-2*I(599)/100).r<3,"high larger than exp(2)");
    puts("PASS interpolation thresholds");
}
