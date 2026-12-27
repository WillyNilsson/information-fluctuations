#define main saturated_certificate
#include "pair.cpp"
#undef main
long long checks=0;
double spare=100;
void check(I s,I z,bool inf,int dep){
    // For z>=40, 2/(z-1) is enough. s>=16384 only needs a lower endpoint.
    I num=2*z-ln(s*z);
    if(!inf)num=num-2/s;
    I D=num/(z*(z-1));
    if(z.l>=40)D=2/(I(z.l)-1);
    double y=max(0.,D.r);
    I N=I(y)*423/(B-2),M=I(y)/c;
    I slack,sat;
    if(inf){
        slack=I(585)/1000-N;
        sat=I(585)/1000-M;
    }else{
        N=N*(1-2/s);
        M=M*sq(1+max(0.,(I(14)-s).r)/(10*s));
        // Upper bound on g(s) over each slab.
        I g=I(s.r<=110?0:s.r<=150?20:s.r<=200?55:s.r<=300?98:140)/1000;
        slack=2+I(14)/100*((B-2)/(s-2)-1)-g-I(585)/1000-N;
        sat=I(17)/10*1000-s*(M-I(69)/100);
    }
    if(slack.l>0&&sat.l>0){++checks;spare=min(spare,min(slack.l,sat.l));return;}
    require(dep<45,"tail failed");
    if(!inf&&s.width()/s.l>z.width()/z.l){
        check({s.l,s.mid()},z,inf,dep+1);check({s.mid(),s.r},z,inf,dep+1);
    }else{
        check(s,{z.l,z.mid()},inf,dep+1);check(s,{z.mid(),z.r},inf,dep+1);
    }
}
int main(){
    I z(1.09,40);
    double p[]={6,110,150,200,300,16384};
    for(int i=0;i<5;i++)check({p[i],p[i+1]},z,false,0);
    check(16384,z,true,0);
    check({6,16384},40,false,0);
    check(16384,40,true,0);
    printf("%lld tail boxes, minimum lower margin %.8g\n",checks,spare);
}
