#define main original
#include "../unequal/pair.cpp"
#undef main
// Same MPFR interval engine and the old central Hessian.
I price(I H,I s){return 2*(H-1)-s*ln(H);}
I trialLow(I l,double s){
    require(l.l>=3,"price");
    if(s==0)return 0;
    double v=un(l.mid(),s);
    require(0<=v&&v<=1,"low proposal");
    I res=exneg((l+2-2*v)/s)-v;
    I t=I(v)+I(-2,2)*max(abs(res.l),abs(res.r));
    t.meet({0,1});return t;
}
I kernel(I l,double t,int alt){
    if(t==0)return alt?I(0):l+1;
    return W(l,t,trialLow(l,t))+(alt?(I(t)-B)/B*(l+1):I(0));
}
long long extras=0;
void residual(double s,double t,int alt,I xi,double a,double b1,int dep=0){
    I l=price(a,s),m=price(b1,s);
    if(m.r<3)return;
    ++extras;
    if(l.l>=3){
        I u=trialLow(l,s),D=(a-u)*(a+u-s);
        if((xi*D-kernel(l,t,alt)).l>0&&(xi*(D+(a-u)*(m-l))-kernel(m,t,alt)).l>0)return;
    }else{
        I h(a,b1),g(3,m.r),u=trialLow(g,s);
        if((xi*(h-u)*(h+u-s)-kernel(g,t,alt)).l>0)return;
    }
    if(dep>=55){printf("bad residual %g %g %d H %g xi %g\n",s,t,alt,a,xi.l);throw runtime_error("subdivision");}
    double x=(a+b1)/2;
    residual(s,t,alt,xi,a,x,dep+1);residual(s,t,alt,xi,x,b1,dep+1);
}
map<tuple<double,double,int>,double> mem;
double upperRatio(double s,double t,int alt){
    if(alt&&t==0)return 0;
    if(!alt&&s>=6&&t>=6)return (I(peak(s,t))/sq(f(s))).r;
    auto key=make_tuple(s,t,alt);
    if(mem.count(key))return mem[key];
    double a=max(2.5,s),x=a,y=(s+t+70)*40;
    double w=alt?t/B.mid()-1:0;
    // Untrusted proposal. The curvature test and residual chords check it.
    for(int n=0;n<65;n++){
        double h=.5*(x+y),l=2*(h-1)-s*log(h);
        if(l<3){x=h;continue;}
        double u=s>0?un(l,s):0,v=t>0?un(l,t):0;
        double g=(1+w)*(l+1)-t+v*(t-v);
        if(g<=0||(1+w-v)*(h+u-s)>g)x=h;else y=h;
    }
    I H=y*(1+1e-12),l=price(H,s);
    require(l.l>3,"proposal");
    I u=trialLow(l,s),v=trialLow(l,t),D=(H-u)*(H+u-s);
    I g=kernel(l,t,alt),gp=1-v+(alt?(I(t)-B)/B:I(0));
    I xi=g/D*(1+I(1)/10000000000.);
    require(xi.l>0 && H.l>s && l.l>3,"positive proposal");
    I p=xi*D-g,q1=xi*(H-u)-gp;
    for(int j=0;j<=10;j++){
        double m=j==0?3:y-(y-a)/pow(2.,j);
        I z=j==0?I(3):price(m,s);
        if(z.l<3)continue;
        I shift=l-z, chord=xi*(D-(H-u)*shift+sq(shift)/4)-kernel(z,t,alt);
        if(!shift.away()||chord.l<=0)continue;
        I gamma=(chord-p+q1*shift)/sq(shift);
        if(p.l>0&&gamma.l>0&&(4*p*gamma-q1*q1).l>0){
            if(j>0)residual(s,t,alt,xi,a,m);
            return mem[key]=(xi/c).r;
        }
    }
    xi=xi*(1+I(1)/10000);
    // W <= l+1 ; hence K <= max(1,t/B) (l+1) <= 2H max(1,t/B).
    residual(s,t,alt,xi,a,(I(s)+2*max(1.,(I(t)/B).r)/xi).r);
    return mem[key]=(xi/c).r;
}
I F(I s,I slab){if(slab.l>=12)return s;
    if(slab.l>=7)return (75*s+30)/100;
    return (63*s+47)/100;
}
I coef(I s,I slab){return slab.l>=8?d-b(slab.mid())*(s-B):I(13)/100;}
I ceilingK(I s){return (65-13*(s-B))/100;}
I loss(I s){
    if(s.l>=6)return errorI(s);
    // H>=2.5, H>1.4s, log H/H <= 1/e. Delta_ss/Delta <= 1.
    return sq(I(s.r)-s.l)/8;
}
struct Bound{I val;double err;};
Bound single(double x,double y,I s,int alt){
    I z=F(x,s),h=2*z-x;
    I base=alt?(y*h+(y-B)*ceilingK(x))/B:h+coef(x,s)*(B-y);
    I v=sq(z)*upperRatio(x,y,alt);
    return {base-v,v.r};
}
bool clip(I s){return s.l>=24&&s.r<=220;}
double ordinary(I s,I t,int a,int z){
    double m=1e20,u=0,v=0;
    for(double x:{s.l,s.r})for(double y:{t.l,t.r}){
        auto A=single(x,y,s,a),Z=single(y,x,t,z);
        u=max(u,A.err);v=max(v,Z.err);m=min(m,(A.val+Z.val).l);
    }
    I es=loss(s),et=loss(t);
    return (I(m)-u*es/(1-es)-v*et/(1-et)).l;
}
bool ok(I s,I t){
    if(max(loss(s).r,loss(t).r)>.24)return false;
    bool a=clip(s)&&t.r>B.l,z=clip(t)&&s.r>B.l;
    double m=1e20;
    for(int i=0;i<=a;i++)for(int j=0;j<=z;j++){
        double v=ordinary(s,t,i,j);
        if(v<=0&&clip(t)&&s.r<=B.l)v=max(v,ordinary(s,t,i,1));
        if(v<=0&&clip(s)&&t.r<=B.l)v=max(v,ordinary(s,t,1,j));
        if(v<=0)return false;
        m=min(m,v);
    }
    margin=min(margin,m);return true;
}
void subdiv(I s,I t,int dep=0){
    if(s.l>(B-central_radius).r&&s.r<(B+central_radius).l&&
       t.l>(B-central_radius).r&&t.r<(B+central_radius).l)return;
    if(ok(s,t)){++leaves;return;}
    if(dep>55){
        printf("failure %.11g %.11g : %.10g %.10g %.10g %.10g\n",s.l,t.l,ordinary(s,t,0,0),ordinary(s,t,1,0),ordinary(s,t,0,1),ordinary(s,t,1,1));
        throw runtime_error("depth");
    }
    if(s.width()/sqrt(s.l+1)>=t.width()/sqrt(t.l+1)){
        subdiv({s.l,s.mid()},t,dep+1);subdiv({s.mid(),s.r},t,dep+1);
    }else{
        subdiv(s,{t.l,t.mid()},dep+1);subdiv(s,{t.mid(),t.r},dep+1);
    }
}
vector<double> knots={0,1,2,3,4,5,6,7,8,10,12,14,20,24,50,69.94,69.955,96,220,300,16384};
#ifndef SUBCHECK
int main(){
    setbuf(stdout,nullptr);
    for(size_t i=1;i<knots.size();i++){
        for(size_t j=i;j<knots.size();j++)subdiv({knots[i-1],knots[i]},{knots[j-1],knots[j]});
        printf("from %.8g: %lld leaves, %zu regular, %zu quadratic, %lld extra, margin %.7g\n",knots[i-1],leaves,memo.size(),mem.size(),extras,margin);
    }
}
#endif
