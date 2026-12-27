#pragma once
// Scalar exclusions for small positive owner prices in a signed basis.
// See smallprice.md for the argument and the directed-enclosure contract.
#include "../uniform-small/interval.hpp"
#include <array>
I q(int a,int b=1000) { return I(a)/b; }
I phi(I v) { return v*ln(v)-v+1; }

struct Branch { I u,value,ratio; };
using Key = tuple<bool,double,double>;
map<Key,Branch> memo;
size_t queries=0;
// high means displacement H-1, low means 1-U. The offset y is s-2.
// All numerical proposals are checked at the displayed endpoints.
Branch branch(bool high, double y, double v){
    Key key{high,y,v};
    auto it=memo.find(key);
    if(it!=memo.end())return it->second;
    ++queries;
    auto answer=[&](Branch b){return memo[key]=b;};
    if(v==0 && ((high && y<=0) || (!high && y>=0)))
        return answer({0,0,0});
    const double sign=high?1:-1;
    I t=2+I(y);
    auto residual=[&](double u){
        return sign*2*I(u)-t*ln(1+sign*I(u))-v;
    };
    double floor=max(0.,sign*y/2);
    double a=floor,b=high?32:1;
    for(int k=0;k<57;++k){
        double c=(a+b)/2;
        if(sign*2*c-(2+y)*log1p(sign*c)>v)b=c;else a=c;
    }
    for(double eps=1.e-12;eps<.1;eps*=4){
        double lo=max(floor,a-eps),hi=high?b+eps:min(b+eps,1.);
        if(lo==0)continue;
        if(lo>floor && residual(lo).r<0 && ((!high&&hi==1) || residual(hi).l>0)){
            I u(lo,hi), val=sign*(sq(u)-v)-y*u;
            return answer({u,val,val/u});
        }
    }
    fprintf(stderr,"branch high=%d y=%.17g v=%.17g\n",int(high),y,v);
    throw runtime_error("root bracket");
}
Branch high(double x,double m){return branch(true,x,m);}
Branch lowdef(double x,double m){return branch(false,x,m);}

// Check an adaptive cover of closed boxes, stopping on failed proof.
template<size_t N,typename Test>
void cover(const char *name, const array<I,N> &domain,
           const array<double,N> &weight, Test test){
    long long n=0, leaves=0;
    int depth=0;
    auto visit=[&](auto &self, array<I,N> b,int dep)->void{
        require(++n<20000000,"node count");
        if(test(b)){
            ++leaves;depth=max(dep,depth);return;
        }
        size_t j=0;
        for(size_t i=1;i<N;++i)
            if(weight[i]*b[i].width()>weight[j]*b[j].width())j=i;
        double mid=b[j].mid(), top=b[j].r;
        if(dep>58 || !(b[j].l<mid&&mid<top)){
            fprintf(stderr,"unresolved %s at",name);
            for(I a:b)fprintf(stderr," [%.16g,%.16g]",a.l,a.r);
            fputc('\n',stderr);
            throw runtime_error("subdivision limit");
        }
        b[j].r=mid;self(self,b,dep+1);
        b[j]=I(mid,top);self(self,b,dep+1);
    };
    memo.clear();queries=0;
    visit(visit,domain,0);
    printf("PASS %s, %lld leaves, depth %d, %zu root brackets\n",
           name,leaves,depth,queries);
}

void floor_test(const char *name,I x,I h,I end){
    cover<1>(name,{I(0,end.r)},{1},[&](const array<I,1>& b){
        return high(x.l,b[0].l).ratio.l>lowdef(-h.r,b[0].r).ratio.r;
    });
}

void binary(I kap,I xmax,I Q,I r){
    for(double h:{0.,kap.r}){
        I a=sq(r)-(2+I(h)+xmax)*phi(1+r);
        I b=a+sq(r)/Q-Q*(2-I(h))*phi(1-r/Q);
        require(a.l>0&&b.l>0,"binary test");
    }
}

