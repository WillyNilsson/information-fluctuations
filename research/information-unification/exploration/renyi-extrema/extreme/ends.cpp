#define SUBCHECK
#include "extend.cpp"
void clipCap(I s){
    I e=loss(s);
    if(e.r<.1){
        double u=0,m=1e9;
        for(double x:{s.l,s.r}){
            double y=(sq(I(x))*upperRatio(x,0,0)).r;
            u=max(u,y);
            m=min(m,(I(x)+ceilingK(x)+B*27/100-y).l);
        }
        if((I(m)-u*e/(1-e)).l>0){++leaves;return;}
    }
    require(s.width()>.0001,"clip ceiling");
    clipCap({s.l,s.mid()});clipCap({s.mid(),s.r});
}
int main(){
    clipCap({24,220});
    I S=B+I(-1,1)/100;
    require((price(420,S)-L+6).l>0&&(price(426,S)-L-6).r<0,"inner");
    for(int j=0;j<320;j++){
        I H=I(419)+I(j,j+1)/40;
        I l=price(H,S),u=low(l,S);
        I rem=S+B*coef(S,S)+ceilingK(S)-sq(S)*(l+1)/(c*(H-u)*(H+u-S));
        require(rem.l>0,"center inactive");margin=min(margin,rem.l);
    }
    printf("clip ceiling .27 on %lld slabs, inactive in central band margin %.8g\n",leaves,margin);
    margin=10;
    for(double h:{420,426})for(int i=-20;i<20;i++)for(int j=-20;j<20;j++){
        I s=B+I(i,i+1)/2000,t=B+I(j,j+1)/2000;
        I l=price(h,s),u=low(l,s),v=low(l,t);
        I p=s-B,q=t-B;
        I D=s-d*q-(I(115)*p*p-I(80)*q*q)/100000-I(135)*p*q/1000000;
        I m=D-sq(s)*W(l,t,v)/(c*(h-u)*(h+u-s))-(I(27)/100-coef(s,s))/100;
        require(m.l>0,"center gain");margin=min(margin,m.l);
    }
    printf("central endpoint spare after clipping %.8g\n",margin);
}
