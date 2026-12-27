// Scalar certificate for omitted highs at k >= 600.
// All proof arithmetic is directed. Native iterations propose low roots.
#define main previous_main
#include "../support-check.cpp"
#undef main
#include <map>
#include <vector>
#include <utility>

I b,cap,bL,Rbar,jump,emax,pmax;
int T1,g2,Xcut,Xmax;
struct Line{int a;I j;};
vector<Line> lines;
void audit(){
    // Nodes T for a lower bound g(T) times log k.
    int T[]={T1,1680,2310,3040,4600,7615,10800};
    int G[]={0,g2,175,361,695,925,1000};
    for(int k: {900,870,840,830,820,805,780,760,750,740,720,680,660,640,620,600,580,560,540,520,500,480,460,440,410,380,350,320,290,250,220,180,140,100,50}){
        I a=I(k)/1000;
        if((1-I(T[0])/1000*a).l<=0)continue;
        auto valid=[&](I j){
            if((j-a).l<0)return false;
            for(int i=1;i<7;i++){
                I slope=j*(G[i]-G[i-1])/(T[i]-T[i-1]);
                I v=a-j*G[i-1]/1000+slope*T[i-1]/1000;
                I vertex=v/(2*slope),left=I(T[i-1])/1000,right=I(T[i])/1000;
                if(vertex.r<left.l)vertex=left;
                if(vertex.l>right.r)vertex=right;
                if((1-vertex*(v-slope*vertex)).l<=0)return false;
            }
            return true;
        };
        double lo=0,hi=20;
        for(int iter=0;iter<24;iter++){
            double mid=(lo+hi)*.5;
            if(valid(mid))hi=mid;else lo=mid;
        }
        require(valid(hi),"bad line");
        lines.push_back({k,I(hi)/bL});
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
    double ew=l.r>=.718?(Xcut==7?(I(17)/100).r:emax.r):0,ez=l.r>=.718?(I(8)/100*(1-deficit(l.l,2))).r:0;
    if(l.l>8)return cache[key]={W.r,Z.r,emax.r,1};
    I zlo=deficit(l.l,2);
    double minS=0;
    if((3*I(l.r)).r<1){
        double z=sqrt(3*l.r)+1.e-12;
        if(z<1 && (square(z)-3*I(l.r)).l>0)
            minS=((l.l+2*I(z))/(-ln(1-I(z)))).l;
    }
    for(int n=0;n<128;n++){
        double t=n/64.,u=(n+1)/64.;
        if(u<minS)continue;
        I p=(Xcut==7?(64+128*I(u))/(1000+18*I(u)):I(7)/100+(pmax-I(7)/100)*I(u)/2);
        I z=deficit(l.r,max(0.,t)),w=l.r+(2-I(t))*z-square(z);
        ew=max(ew,(p*(w-W)).r);ez=max(ez,(p*(z-zlo)).r);
    }
    return cache[key]={W.r,Z.r,min(ew,emax.r),ez};
}
double margin=100;
long long visits=0,leaves=0;
bool bound(I h,I l){
    if((h.l>1.72 ? (I(h.r)-1).r : (square(h.r)/3).r)<l.l)return true;
    double m1=min(double(l.r<=3?Xmax:Xcut),(multiplier(1+I(h.r),l.l)-2).r);
    double m0=max(0.,(multiplier(1+I(h.l),l.r)-2).l);
    if(m1<=0||m0>m1)return true;
    I u=low(l.l,(2+I(m1)).r);
    I X=1+I(h.l)-u;
    double D=max((X*(1+I(h.l)+low(l.r,(2+I(m0)).l)-2-m1)).l,
                 (X*X*X/(3*(1+I(h.r)+u))).l);
    Env E=envelope(l);
    // m+min(.235,.16/m) increases. Use the adverse endpoint.
    I a=I(m1)+min({(I(235)/1000).r,(I(16)/100/m1).r,(I(l.r)+I(sqrt(l.r)+1.e-12)).r}),j=1-I(m1)/b;
    require((square(sqrt(l.r)+1.e-12)-l.r).l>0,"sqrt");
    a=a+jump*max(0.,(I(m1)-Xcut).r);
    auto check=[&](auto&& self,double left,double right,int depth)->bool{
        for(auto line:lines){
            I i=I(line.a)/1000,k=line.j;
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
            if(fits(E.w,square(l.r)/(2*Rbar),E.ew,D))return true;
            if(l.r<=8&&fits(E.z,I(l.r)/Rbar,E.ez,X.l))return true;
        }
        if(depth>=11)return false;
        double mid=(left+right)*.5;
        return self(self,left,mid,depth+1)&&self(self,mid,right,depth+1);
    };
    return check(check,0,112,0);
}
void step(I h,I l,int n=0){
    ++visits;
    if(bound(h,l)){++leaves;return;}
    if(n>=33||leaves>16000){printf("failure h %.12g %.12g price %.12g %.12g\n",h.l,h.r,l.l,l.r);throw runtime_error("depth");}
    if((h.r-h.l)/h.l> .6*(l.r-l.l)/l.l){
        step({h.l,h.mid()},l,n+1);step({h.mid(),h.r},l,n+1);
    }else{
        step(h,{l.l,l.mid()},n+1);step(h,{l.mid(),l.r},n+1);
    }
}


void run(int lower,int factor,int ceiling,int t1,int g,int x,int xmax,int p){
 T1=t1;g2=g;Xcut=x;Xmax=xmax;
 b=lower;bL=I(factor)/10;Rbar=I(T1)/1000*b;cap=I(ceiling)/1000;
 jump=1/(cap*(x==7?I(26)/10:I(3)));
 emax=x==7?I(24)/100:I(25)/100;
 pmax=I(p)/100;
 lines.clear();cache.clear();margin=1;leaves=0;
 audit();
 double knots[]={0x1p-18,.01,.0625,.125,.25,.375,.5,.75,1,1.5,2,3,4,8,16,32,64};
 for(int i=1;i<17;i++){
    step({.03125,63},{knots[i-1],knots[i]});
 }
 printf("b >= %d cap %d/1000: %lld leaves, margin %.9g\n",lower,ceiling,leaves,margin);
}
int main(){
 setbuf(stdout,nullptr);
 run(91,142,149,1315,50,7,10,32);
 run(104,158,143,1210,104,7,10,32);
 run(130,190,134,1210,104,10,22,32);
 run(214,287,120,1140,122,10,22,23);
 run(480,570,99,1090,123,10,22,14);
}
