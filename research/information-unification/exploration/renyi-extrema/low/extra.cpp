// Scalar certificate for every high with 2<s<9 except the least price.
// All proof arithmetic is directed. Native iterations propose low roots.
#define main previous_main
#include "../support-check.cpp"
#undef main
#include <map>
#include <utility>
I b=(423-I(1)/423)/ln(423)-2, cap=b/423-I(56)/10000;
struct Line{int a,j;}; // intercept and absolute slope in thousandths
Line lines[]={{765,48000},{750,40400},{670,13650},{640,7600},{620,6360},
              {600,5470},{580,4730},{560,4110},{540,3610},{520,3250}};
void audit(){
    int T[]={90,110,150,200,300,500,700};
    int G[]={0,3,26,57,107,146,160};
    for(auto line:lines){
        I a=I(line.a)/1000,j=I(line.j)/1000;
        require((b-88*a).l>0&&line.a*1000<=line.j*160,"line tail");
        for(int i=1;i<7;i++){
            I slope=j*(G[i]-G[i-1])/1000/(T[i]-T[i-1]);
            I v=a-j*G[i-1]/1000+slope*(T[i-1]-2);
            I vertex=v/(2*slope);
            if(vertex.r<T[i-1]-2) vertex=T[i-1]-2;
            if(vertex.l>T[i]-2) vertex=T[i]-2;
            if((b-vertex*(v-slope*vertex)).l<=0)
                printf("failure line %d slab %d %.10f\n",line.a,i,(b-vertex*(v-slope*vertex)).l);
            require((b-vertex*(v-slope*vertex)).l>0,"line failed");
        }
    }
}
I deficit(double l,double t){
    if(t==0)return 1;
    if(t>=2)return 1-low(l,t);
    double q=-(l+2)/t;
    for(int i=0;i<22;i++)q-=(2*(exp(q)-1)-t*q-l)/(2*exp(q)-t);
    double v=exp(q);
    for(double d=0x1p-43;d<.1;d*=8){
        double r=v*(1+d),u=v*(1-d);
        auto val=[&](I x){return 2*(x-1)-t*ln(x)-l;};
        if(!(r>0&&r<1))break;
        if(val(r).r<0 && (u<=0 || val(u).l>0))
            return 1-I(max(0.,u),r);
    }
    if((2*(I(0x1p-40)-1)-t*ln(0x1p-40)-l).r<0)return I(1-0x1p-40,1);
    throw runtime_error("deficit");
}
struct Env{double w,z,ew,ez;};
map<pair<double,double>,Env> cache;
Env envelope(I l){
    auto key=make_pair(l.l,l.r);auto it=cache.find(key);
    if(it!=cache.end())return it->second;
    I Z=deficit(l.r,2),W=l.r-square(Z);
    double ew=0,ez=0;
    if(l.l>5)return cache[key]={W.r,Z.r,(I(21)/100).r,1};
    I zlo=deficit(l.l,2);
    double minS=0;
    if((3*I(l.r)).r<1){
        double z=sqrt(3*l.r)+1.e-12;
        if(z<1 && (square(z)-3*I(l.r)).l>0)
            minS=((l.l+2*I(z))/(-ln(1-I(z)))).l;
    }
    for(int n=l.r>=.718?-416:0;n<128;n++){
        double t=n/64.,u=(n+1)/64.;
        if(u<minS)continue;
        I p=t>=0?(65+127*I(u))/(974+14*I(u)):(65+10*I(u))/(974-103*I(u));
        I z=deficit(l.r,max(0.,t)),w=l.r+(2-I(t))*z-square(z);
        ew=max(ew,(p*(w-W)).r);ez=max(ez,(p*(z-zlo)).r);
    }
    return cache[key]={W.r,Z.r,ew,ez};
}
double margin=100;
long long visits=0,leaves=0;
bool bound(I h,I l){
    if((h.l>1.72 ? (I(h.r)-1).r : (square(h.r)/3).r)<l.l)return true;
    double m1=min(7.,(multiplier(1+I(h.r),l.l)-2).r);
    double m0=max(0.,(multiplier(1+I(h.l),l.r)-2).l);
    if(m1<=0||m0>m1)return true;
    I u=low(l.l,(2+I(m1)).r);
    I X=1+I(h.l)-u;
    double D=max((X*(1+I(h.l)+low(l.r,(2+I(m0)).l)-2-m1)).l,
                 (X*X*X/(3*(1+I(h.r)+u))).l);
    Env E=envelope(l);
    // m+min(.235,.16/m) increases. Use the adverse endpoint.
    I a=I(m1)+min((I(235)/1000).r,(I(16)/100/m1).r),j=b-m1;
    auto check=[&](auto&& self,double left,double right,int depth)->bool{
        for(auto line:lines){
            I i=I(line.a)/1000,k=I(line.j)/1000;
            auto fits=[&](I v,I f,I e,double den){
                I p=(1-i)*v+i*f+e,q=k*(v-f);
                if(q.l<=0)return false;
                // Upper bound (a-jG)(p+qG) on this interval.
                I t=(a*q-p*j)/(2*j*q);
                double y=max(left,min(right,t.mid()));
                I top=(a-I(y)*j)*(p+I(y)*q);
                if(t.r>left&&t.l<right)top=top+square(t-y)*j*q;
                double slack=(cap-top/den).l;
                if(slack>0){margin=min(margin,slack);return true;}
                return false;
            };
            if(fits(E.w,square(l.r)/176,E.ew,D))return true;
            if(l.r<=1.5&&fits(E.z,I(l.r)/88,E.ez,X.l))return true;
        }
        if(depth>=9)return false;
        double mid=(left+right)*.5;
        return self(self,left,mid,depth+1)&&self(self,mid,right,depth+1);
    };
    return check(check,0,.16001,0);
}
void step(I h,I l,int n=0){
    ++visits;
    if(bound(h,l)){++leaves;return;}
    if(n>=50){printf("failure h %.12g %.12g price %.12g %.12g\n",h.l,h.r,l.l,l.r);throw runtime_error("depth");}
    if((h.r-h.l)/h.l> .6*(l.r-l.l)/l.l){
        step({h.l,h.mid()},l,n+1);step({h.mid(),h.r},l,n+1);
    }else{
        step(h,{l.l,l.mid()},n+1);step(h,{l.mid(),l.r},n+1);
    }
}
int main(){
 setbuf(stdout,nullptr);audit();
 double knots[]={0x1p-18,.01,.0625,.125,.25,.375,.5,.75,1,1.5,2,4,8,16,32};
 for(int i=1;i<15;i++){
    step({.03125,31},{knots[i-1],knots[i]});
    printf("through %.7g: %lld leaves, %zu price intervals, margin %.9g\n",knots[i],leaves,cache.size(),margin);
 }
 return 0;
}

