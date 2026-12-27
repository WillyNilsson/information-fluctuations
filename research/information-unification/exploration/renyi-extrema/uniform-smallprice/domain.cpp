#include "scalar.hpp"

// The high multiplier is at most h+cap. For the refined bound we use
// y>.53 and at least .32 times the price in the remaining deficits.
void offset(const char *name,I hlo,I hhi,I cap,bool refined){
    cover<2>(name,{I(hlo.l,hhi.r),I(0,q(50).r)},{1,5},
        [&](const array<I,2>& b){
            I h=b[0],m=b[1];
            I A=high((h+cap).l,m.l).ratio;
            I B=lowdef(-h.r,m.r).ratio;
            if(A.l>B.r)return true;
            if(!refined)return false;
            I R=high((h+q(40)).r,m.r).u;
            I C=lowdef(q(530).l,m.r).ratio;
            I theta=q(320)*m.l/R.r;
            if(theta.l>=1)return true; // r-qz<r
            return (A-B+max(0.,theta.l)*(B-C)).l>0;
    });
}

void third(I left,I right,I dx){
    // W_t/(G_t+W_t) decreases in t. Evaluate at price 13/32.
    auto weight=[](double x){
        I W=lowdef(x,13./32).value, G=high(x,13./32).value;
        return W/(G+W);
    };
    I last=weight(q(530).r);
    cover<1>("third multiplier",{I(left.l,right.r)},{1},
        [&](const array<I,1>& b){
            I h=b[0];
            return (weight(-h.l)+weight((h+dx).r)+last).l>1;
    });
}

void contacts(){
    floor_test("offset below 1",1,q(750),q(50));
    // x>h from the zero-price test and L>.4.
    cover<3>("h below .29",{I(q(290).l,q(750).r),I(q(290).l,1),I(0,q(50).r)},
        {1,1,7},[](const array<I,3>& b){
            I h=b[0],x=b[1],m=b[2];
            if(x.r<=h.l)return true;
            if(high(x.l,m.l).ratio.l>lowdef(-h.r,m.r).ratio.r)return true;
            I H=1+high(x.r,m.r).u,U=1-lowdef(-h.l,m.l).u;
            I y=H-U-U*ln(H/U);
            return (sq(H-U)-(2+x)*y).r<0;
    });
    offset("coarse offset near zero",0,q(50),q(36),false);
    offset("coarse offset",q(50),q(290),q(40),false);
    binary(q(290),q(40),q(1400),q(600));
    third(0,q(50),q(36));
    third(q(50),q(290),q(40));
    // z_t >= .8 lambda / y, for y>=.53 and lambda <=.05.
    I y=q(530);
    require(((2+y)*q(50)/(2*y*(y-q(50)))).r<.25,"retained deficit");
    offset("refined offset near zero",0,q(28),q(22),true);
    offset("refined offset",q(28),q(290),q(30),true);
    binary(q(28),q(22),q(1300),q(350));
    cover<3>("nonnegative correction",{I(q(160).l,q(290).r),I(0,q(30).r),I(0,q(50).r)},
        {1,1,4},[](const array<I,3>& b){
            I h=b[0],x=h+b[1],m=b[2];
            I r=high(x.r,m.r).u,z=lowdef(-h.l,m.l).u;
            return ((x+q(28))*z-(h-q(28))*(r-q(320)*m)).l>0;
    });
    floor_test("retained price",q(530),q(290),q(380));
    floor_test("regular price",4,q(290),3);
    puts("PASS binary and retained-deficit inequalities");
}

void secants(){
    I t=q(17099,10000),a=q(600),b=q(1450),c=q(1500);
    require((2*a-2+2*exneg(a)).r<q(380).l && (t*c-2+2*exneg(c)).l>1,"w region");
    auto A=[&](I w){return t*(2-w)-4*exneg(w);};
    require(A(a).l>0 && A(b).l>0 && A(c).l>-q(38).l,"curvature endpoints");
    require(exneg(1).r<q(370).l && (t-2*exneg(b)).l>q(1240).r,"curvature scale");
    require((q(370)*q(38)/sq(q(1240))/q(1240)).r<q(10).l,"curvature loss");
    require(((q(2500)+2)/t).r<q(2640).l && (sq(q(1240))-t).l>-q(180).l,"mixed curvature");
    require((2*exneg(1)).r<1,"starting w");
    I l=q(290),r=q(330);
    require((2-I(l.r)).l>t.r && l.r<.30, "extended secant range");
    auto test=[&](I start,I end,int j){
        cover<1>("signed secants",{I(start.l,end.r)},{1},
            [&](const array<I,1>& m){
                auto L=[&](double x){
                    I u((1-lowdef(x,m[0].r).u).l,(1-lowdef(x,m[0].l).u).r);
                    I s=2+I(x);
                    if(j==0)return s/2-u;
                    return u*(s-u-(j==1?1:0));
                };
                // L = J + d t up to a constant in t. Secants equal d-D_y.
                I L0=L(0);
                I minus=(L0-L(-l.r))/l.r;
                I plus=(L(r.r)-L0)/r.r;
                if(j==0)minus=minus-q(2);
                return ((q(170)-q(28))*plus-q(170)*minus).r<q(10).l;
        });
    };
    test(q(380),1,0);test(1,q(2500),1);test(q(2500),16,2);
    require((q(142)*q(2330)*exneg(16/q(2330))/q(330)).r<q(10).l,"large price");
    puts("PASS curvature and large price");
}

int main(){
    setbuf(stdout,nullptr);
    arithmetic_check();
    contacts();
    secants();
    puts("PASS signed small price domain");
}

