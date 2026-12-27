#include "../uniform-small/interval.hpp"

// Repetition away from the least ordinary multiplier.
// Search coordinates are r=H-1 and l=price. Every test is necessary.
struct Low { I z, W, B; };
Low endpoint(double s,double l) {
    static map<pair<double,double>, Low> cache;
    auto key=make_pair(s,l);
    auto hit=cache.find(key);
    if(hit!=cache.end())return hit->second;
    if(l==0 && s>=2)return Low{0,0,0};
    // Solve s v + 2 exp(-v) = 2+l on the increasing branch.
    double a=0,b=64;
    for(int k=0;k<40;k++) {
        double v=(a+b)/2;
        I d=I(s)*v+2*exneg(v)-2-l;
        if(d.r<0)a=v;
        else if(d.l>0)b=v;
        else break;  // leave the previous enclosure in force
    }
    I z=1-exneg({a,b}); z.meet({0,1});
    I w=I(l)+(2-I(s))*z-sq(z);
    Low out{z,w,I(l)*z-w};
    cache.emplace(key,out);
    return out;
}
Low span(double s,I l) {
    Low a=endpoint(s,l.l),b=endpoint(s,l.r);
    return Low{{a.z.l,b.z.r},{a.W.l,b.W.r},{a.B.l,b.B.r}};
}
unsigned long long nodes=0;
int depth=0;
bool passes(I r,I l,double sm,double sp) {
    I H=1+r,L=ln(H);
    l.meet({0,(2*r-2*L).r});
    I x=(2*r-l)/L-2;
    x.meet({(2.5/H).l,55});
    I s=2+x;
    I mu=2.5/x; mu.l=max(1.,mu.l); mu.r=max(1.,mu.r);
    Low m=span(sm,l),p=span(sp,l),a=span(3,l),b=span(2,l);
    if((mu*(a.z+(2-I(sp)/2)*p.z)-r).l>0)return true;
    if((sq(r)-l*r-sm*(H*L-r)-p.W).r<0)return true;
    if(((r*(r-x)-l)*m.z-r*m.W).l>0)return true;
    I f=r-L-(2*r-l)*L/4;
    if((2*I(r.l)-2*ln(1+I(r.l))-l.r).l>=0){
        I L0=ln(1+I(r.l));
        f=I(r.l)-L0-(2*I(r.l)-l.r)*L0/4;
    }
    I A=s*f;
    if(m.z.l<=0)return false;
    double ca=max(0.,min(a.B.l,b.B.l));
    double cb=min((mu*m.B).l,((r-mu*a.z)*m.B/m.z).l);
    return (A-cb-mu*ca).r<0;
}
void solve(I r,I l,double sm,double sp,int d=0) {
    nodes++; depth=max(depth,d);
    try { if(passes(r,l,sm,sp))return; } catch(Empty &) { return; }
    if(d>68 || nodes>300000) {
        printf("FAIL sm=%.7g sp=%.7g r=%.15g l=%.15g depth=%d nodes=%llu\n",
               sm,sp,r.mid(),l.mid(),d,nodes);fflush(stdout);
        throw runtime_error("unresolved");
    }
    if(r.width()>=l.width()/2){
        solve({r.l,r.mid()},l,sm,sp,d+1);
        solve({r.mid(),r.r},l,sm,sp,d+1);
    }else{
        solve(r,{l.l,l.mid()},sm,sp,d+1);
        solve(r,{l.mid(),l.r},sm,sp,d+1);
    }
}
int main() {
    arithmetic_check();
    for(auto bounds: {pair<double,double>{1.125,1.5},{1.5,2.}}) {
        nodes=0;depth=0;
        solve({1.0625,54},{0,55},bounds.first,bounds.second);
        printf("PASS sigma in [%.7g,%.7g], %llu nodes, max depth %d\n",
               bounds.first,bounds.second,nodes,depth);
    }
}
