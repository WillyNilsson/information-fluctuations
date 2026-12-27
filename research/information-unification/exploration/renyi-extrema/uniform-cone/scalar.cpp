// Auxiliary constants and pressure floors for smallh.md.
#include "../uniform-small/interval.hpp"
using DD=pair<double,double>;
map<DD,I> hmap;
I q(int n,int d){return I(n)/d;}
I highroot(double x,double m){
    DD key{x,m};auto it=hmap.find(key);if(it!=hmap.end())return it->second;
    I t=I(x)+2;
    double s=x+2,H=1+2*x+m+sqrt(m);
    for(int i=0;i<20;i++)H-=(2*(H-1)-s*log(H)-m)/(2-s/H);
    for(double e=1.e-12;e<.001;e*=2){
        I a=H-e,z=H+e;
        if(a.l<=1)break;
        if((2*(a-1)-t*ln(a)-m).r<0&&(2*(z-1)-t*ln(z)-m).l>0)return hmap[key]=I(a.l,z.r);
    }
    throw runtime_error("weak high");
}
I deflow(double m,I t){
    if(m==0&&t.l>=2)return I(1);
    double s=t.mid();
    double u=exp(-(m+2)/s);
    for(int j=0;j<20;j++){
        double v=exp(-(m+2-2*u)/s);
        u+=(v-u)/(1-2*v/s);
    }
    for(double e=1.e-13;e<.01;e*=2){
        I a=max(0.,u-e),z=min(1.,u+e);
        if((a.l==0||(exneg((I(m)+2-2*a)/t)-a).l>0)&&(exneg((I(m)+2-2*z)/t)-z).r<0)
           return I(a.l,z.r);
    }
    throw runtime_error("weak low");
}


I phi(I x){return x*ln(x)-x+1;}
I g(I x){return sq(x-1)-2*phi(x);}
void binary(I r,I Q,I x,I h){
    I val=g(1+r)-x*phi(1+r);
    require(val.l>0,"binary infinity");
    require((val+Q*(g(1-r/Q)+h*phi(1-r/Q))).l>0,"binary endpoint");
}
long leaves;
void floorcheck(I x,I m,int depth=0){
    I z=1-deflow(m.r,q(19,10));
    I bound=I(m.r)/z+q(1,10)-z;
    I r=highroot(x.l,m.l)-1;
    if((r-x.r-I(m.r)/r-bound).l>0){++leaves;return;}
    require(depth<45,"floor");
    if(m.width()>x.width()){
        floorcheck(x,I(m.l,m.mid()),depth+1);
        floorcheck(x,I(m.mid(),m.r),depth+1);
    }else{
        floorcheck(I(x.l,x.mid()),m,depth+1);
        floorcheck(I(x.mid(),x.r),m,depth+1);
    }
}
I price(I t,I v){return t*v-2+2*exneg(v);}
void curvature(){
    I tm=q(19,10),tp=q(2106,1000);
    require(price(tp,q(47,100)).r<q(1,4).l,"v0");
    require(price(tm,q(158,100)).l>1,"v1");
    require(price(tp,q(11,10)).r<1,"v2");
    require(price(tm,q(24,10)).l>q(5,2).r,"v3");
    require(price(tp,2).r<q(5,2).l,"v4");
    require(price(tp,4).r<q(66,10).l,"v5");
    for(int i=47;i<240;i++){
        I v=I(i,i+1)/100,U=exneg(v);
        for(int j=190;j<=210;j++){
        I t=I(j,j+1)/100,D=t-2*U;
        require(D.l>0,"curvature domain");
        I W=U*sq(v)/D;
        I Z=U*v*(2*D-t*v)/(D*D*D);
        if(i<158&&price(t,v).r>q(1,4).l)require(Z.r<q(7,10).l,"Z''");
        if(i>=110){
            require((W+Z).r<q(42,100).l,"(W+Z)''");
            require((1-U-v*U+U*v/(2-2*U)).r<1,"gradient");
        }
    }
    }
    for(int v:{2,4})
        require((v*v*exneg(v)/(tm-2*exneg(v))).r<(v==2?q(34,100):q(16,100)).l,"W''");
}
int main(){
    arithmetic_check();
    binary(q(21,100),q(115,100),0,0);
    binary(q(21,100),q(115,100),q(2,19),q(1,10));
    binary(q(13,10),q(225,100),q(4,10),0);
    I a=q(84,100),b=q(8,100);
    auto f=[&](I r){I w=a*r+b;return phi(1+r)-b*sq(r)-w+1-exneg(w);};
    require(f(2).l>0&&f(q(25,2)).l>0,"Young endpoints");
    require((ln(3)-4*b-a+a*exneg(2*a+b)).l>0,"Young slope");
    require((9*a*a*a*exneg(2*a+b)).r<1,"Young D3");
    require((2*I(7)-6*ln(8)).l>0,"H at s=6");
    require((2*I(5)-6*ln(6)).r<0,"H above 6");
    require((I(42)-6*ln(42)).l>q(183,10).r,"H ceiling");
    curvature();
    floorcheck(I(q(4,10).l,4),I(0,q(25,100).r));
    floorcheck(I(4),I(0,q(66,10).r));
    printf("PASS binary, Young, curvature, %ld pressure floor boxes\n",leaves);
}

