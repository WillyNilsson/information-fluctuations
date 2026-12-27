// Excluding x<=h+.04. See windows.md and scalar.hpp for the enclosure rules.
#include "scalar.hpp"

struct Slab {
    I h0,h1,R,C,F,m,e0,e1,A;
    double ratio_price;
};

I thirdSum(I h,double y,double l){
    auto weight=[&](double x){
        I W=lowdef(x,l).value, G=high(x,l).value;
        return W/(G+W);
    };
    return weight(-h.l)+weight((h+q(40)).r)+weight(y);
}
void floorChecks(const Slab& s){
    I h(s.h0.l,s.h1.r);
    cover<1>("third row",{h},{1},[&](const array<I,1>& b){
        return thirdSum(b[0],s.F.r,s.ratio_price).l>1;
    });
    if(s.h0.l<=0){
        floor_test("retained price",s.F,s.h1,s.m);
        return;
    }
    cover<3>("third row and price",{h,I(s.F.l,1),I(0,s.m.r)},{1,1,1},
        [&](const array<I,3>& b){
            I h=b[0],y=b[1],l=b[2];
            if(high(y.l,l.l).ratio.l>lowdef(-h.r,l.r).ratio.r)return true;
            return thirdSum(h,y.r,s.ratio_price).l>1;
    });
}

void massChecks(const Slab& s){
    if(s.h0.l<=0){
        binary(q(290),q(40),q(1400),q(600));
        require((q(1400)*s.h1/(1+q(1400)+s.F/2)).r<s.A.l,"A bound");
        require((s.h1*(q(1400)-q(1112))/(1+q(1400))).r<s.R.l,"large x");
        require((q(160)*(q(1400)-1)/(1+q(1400))).r<s.R.l,"small h");
        cover<1>("A correction",{I(q(160).l,s.h1.r)},{1},
            [&](const array<I,1>& b){
                I h=b[0],x=q(1112)*h;
                I G=high(x.r,0).value,W=lowdef(-h.l,0).value;
                return ((x+s.R)*W-(h-s.R)*G).l>0;
        });
        return;
    }
    cover<1>("mass and correction",{I(s.h0.l,s.h1.r)},{1},
        [&](const array<I,1>& b){
            I h=b[0],x=h+q(40);
            I G=high(x.r,0).value,W=lowdef(-h.l,0).value;
            if(W.l<=0)return false;
            I Q=G/W;
            return ((x+s.R)*W-(h-s.R)*G).l>0 &&
                   (h*Q.r-s.A*(1+I(Q.r)+s.F/2)).r<0 &&
                   (s.R+x-(h-s.R)*h*(1/x+I(1)/2)-s.C/2).r<0;
    });
}

I shifted(I x,I m,int j){
    I t=2+x;
    I u((1-lowdef(x.l,m.r).u).l,(1-lowdef(x.r,m.l).u).r);
    if(j==0)return t/2-u;
    return u*(t-u-(j==1?1:0));
}

void pressureChecks(const Slab& s){
    bool first=s.h0.l<=0;
    I h(first?s.h1.r:s.h0.l,s.h1.r),y((s.h1+q(40)).r);
    auto panel=[&](I a,I b,int j,I eps){
        cover<2>("secant correction",{h,I(a.l,b.r)},{10,1},
            [&](const array<I,2>& box){
                I h=box[0],m=box[1],L=shifted(0,m,j);
                I minus=(L-shifted(-h,m,j))/h;
                if(first&&j==0)minus=minus-q(2);
                I plus=(shifted(y,m,j)-L)/y;
                return ((s.A-s.R)*plus-s.A*minus).r<eps.l;
        });
    };
    panel(s.m,1,0,s.e1);
    panel(1,q(2500),1,s.e1);
    panel(q(2500),6,2,s.e1);
    panel(6,16,2,s.e0);
    require(((s.A-s.R)*(2+y)*exneg(16/(2+y))/y).r<s.e0.l,"large price");
}

int main(){
    setbuf(stdout,nullptr);arithmetic_check();
    floor_test("retained offset at least one",1,q(580),q(400));
    floor_test("regular rows",4,q(580),6);
    cover<1>("h above .58 excluded",{I(q(580).l,q(750).r)},{1},
        [](const array<I,1>& b){
            I h=b[0],x=h+q(40);
            I G=high(x.r,0).value,W=lowdef(-h.l,0).value;
            return (W*h*(1/x+I(1)/2)-G).l>0;
    });
    Slab table[]={
      {0,q(290),q(35),q(248),q(525),q(400),q(5),q(5),q(154),13./32},
      {q(290),q(450),q(40),q(230),q(600),q(400),q(12),q(21),q(226),5./16},
      {q(450),q(580),q(42),q(140),q(700),q(350),q(20),q(40),q(277),3./16}
    };
    for(int i=0;i<3;i++){
        printf("BEGIN slab %c\n",'A'+i);
        const Slab& s=table[i];
        massChecks(s);
        floorChecks(s);
        pressureChecks(s);
    }
    puts("PASS close multiplier domain");
}
