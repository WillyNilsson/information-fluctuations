// Signed cone with every column price positive. See anchor.md.
#include "../uniform-smallprice/scalar.hpp"
#include "slabs.hpp"
I T(double x,double m){
    I W=lowdef(x,m).value,G=high(x,m).value;
    return W/(G+W);
}
bool third(I h,I x,I floor){
    if(x.l>floor.r)return true;
    for(double m:{.375,.5,.25,.625,.125,.75}){
        if((T(-h.l,m)+T(x.r,m)+T(floor.r,m)).l>1)return true;
    }
    return false;
}
void scalar(Slab a){
    printf("h [%d,%d] / 1000\n",a.a,a.b);
    I yl=q(a.y),cap=q(a.x),R=q(a.rr),delta=q(a.d);
    I hdom(max(0.,q(a.a).l),q(a.b).r);
    const I dx=q(40);
    cover<3>("repeat",{hdom,I((hdom+dx).l,1),I(0,6)},
    {1,1,.48},[&](const array<I,3>& b){
        const I h=b[0],x=b[1],m=b[2];
        if((x-h).r<dx.l)return true;
        auto B=lowdef(-h.r,m.r),A=high(x.l,m.l);
        if(A.ratio.l>B.ratio.r)return true;
        auto D=lowdef(-h.l,m.l),E=high(x.r,m.r);
        I H=1+E.u,U=1-D.u;
        if((sq(H-U)-(2-h)*(H*ln(H/U)-H+U)).r<0)return true;
        // h=0,m=0: Q cap prunes before division is required.
        if(D.u.l<=0)return false;
        I y=x.l;
        if(a.y&&third(h,x,yl))y=max(x.l,yl.l);
        else if(third(h,x,q(550)))y=max(x.l,q(550).l);
        // z_j*x_j increases in x_j. Every non-anchor contributes.
        I r(E.u),z(D.u);
        double qhigh=((r-y*lowdef(y.l,m.l).u/2)/z).r;
        I gap=D.value-m.r*B.u/2;
        if(gap.l>0)qhigh=min(qhigh,((E.value-m.l*A.u/2)/gap).r);
        if(h.l>0)qhigh=min(qhigh,(high(x.r,0).value/lowdef(-h.l,0).value).r);
        double qlow=(h*(1/x+I(.5))).l;
        I del= A.value + lowdef(x.r,m.l).value;
        I de0= B.value + high(-h.l,m.r).value;
        if(de0.r>0) qlow=max(qlow, (del.l/I(de0.r)).l);
        // Every retained ratio is at most Q.
        // For each q in a feasible interval, G-rQ<=q(W-zQ).
        I Q=lowdef(y.l,m.r).ratio;
        I f=A.value-A.u.r*Q;
        I g=B.value-D.u.l*Q;
        if(f.l>0) {
            if(g.r<=0)return true;
            qlow=max(qlow,(f.l/I(g.r)).l);
        }
        if(qhigh<qlow)return true;
        if(!a.y || y.l<yl.l || x.r>cap.r || qhigh>q(a.p).l)return false;
        if((qhigh*(h-q(a.rcap))-x-q(a.rcap)).r>=0)return false;
        I diff=x+R-qlow*(h-R);
        return (2*diff).r<delta.l;
    });
}

void prices(Slab a){
    I h(q(a.a).l,q(a.b).r),floor=q(a.y);
    // Retained ordinary owners use a price with the strict J comparison.
    cover<3>("weak price",{h,I(floor.l,4),I(0,q(a.m).r)},
    {1,1,1},[](const array<I,3>& b){
        I h=b[0],x=b[1],m=b[2];
        if(high(x.l,m.l).ratio.l>lowdef(-h.r,m.r).ratio.r)return true;
        I H=1+high(x.r,m.r).u,U=1-lowdef(-h.l,m.l).u;
        return (sq(H-U)-(2+x)*(H-U-U*ln(H/U))).r<0;
    });
    floor_test("regular price",4,q(a.b),q(5700));
}

void secants(Slab a){
    I R=q(a.rr),x=q(a.x).r,A=q(a.b)*q(a.p)/(1+q(a.p));
    I Rcap=q(a.rcap);
    I h0(q(a.a).l,q(a.b).r);
    auto test=[&](I start,I end,int j,int omega){
        cover<2>("secant",{h0,I(start.l,end.r)},{1,.35},
        [&](const array<I,2>& b){
            I h=b[0],m=b[1];
            auto L=[&](I y){
                I u((1-lowdef(y.l,m.r).u).l,(1-lowdef(y.r,m.l).u).r);
                I s=2+y;
                if(j==0)return s/2-u;
                return u*(s-u-(j==1?1:0));
            };
            I base=L(0);
            I plus=(L(x)-base)/x,minus=(base-L(-h))/h;
            return ((A-Rcap)*plus-A*minus+(Rcap-R)*(j==0?.5:1)).r<q(omega).l;
        });
    };
    require(A.l>Rcap.r&&Rcap.l>=R.r,"pressure coefficient");
    test(q(a.m),q(250),0,a.z0);
    test(q(250),q(350),0,a.z25);
    test(q(350),q(500),0,a.z35);
    test(q(500),q(750),0,a.z50);
    test(q(750),1,0,a.z75);
    test(1,q(2500),1,a.wz);
    test(q(2500),16,2,a.ww);
    test(q(5700),16,2,a.reg);
    I cutoff=Rcap-R+(A-Rcap)*(2+x)*exneg(16/(2+x))/x;
    require(cutoff.r<q(a.ww).l&&cutoff.r<q(a.reg).l,"large price");
}
int main(){
    setbuf(stdout,nullptr);arithmetic_check();
    // C>=0 implies H-sigma <= (s-sigma)log H, so H<4.
    require((4-q(1250)-q(1750)*ln(4)).l>0,"high ceiling");
    int last=0;
    for(Slab a:slabs){
        require(last==a.a&&a.b>a.a,"coverage");last=a.b;
        scalar(a);
        if(a.y){prices(a);secants(a);}
    }
    require(last==750,"coverage endpoint");
    puts("PASS repeated-owner domain and pressure bounds");
}
