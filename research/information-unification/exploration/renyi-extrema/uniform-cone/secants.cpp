// Endpoint secants and dimensions for the small signed shift extension.
#include "../uniform-small/interval.hpp"
#include <fstream>
#include <sstream>
I Q(int n,int d){return I(n)/d;}
I phi(I r){return r*ln(r)-r+1;}
I U(I t,double m){
    double p=0;
    for(int i=0;i<80;i++)p=exp(-(m+2-2*p)/t.mid());
    I a=p*(1-1.e-10),b=p*(1+1.e-10);
    require(a.l>0&&b.r<.9,"candidate low root");
    require((2*(a-1)-t*ln(a)-m).l>0&&(2*(b-1)-t*ln(b)-m).r<0,"root sign");
    return {a.l,b.r};
}
I adjusted(I t,I m,int j){
    I u(U(t,m.r).l,U(t,m.l).r);
    if(j==0)return t/2-u;
    if(j==1)return u*(t-u-1);
    return u*(t-u);
}
int leaves=0;
void test(I m,int j,int d=0){
    I center=adjusted(2,m,j);
    auto sec=[&](I y){return (adjusted(2+y,m,j)-center)/y;};
    if((4*(sec(Q(106,1000))-sec(Q(-1,10)))-sec(Q(4,10))).r<0){++leaves;return;}
    require(d<26,"secant");
    test(I(m.l,m.mid()),j,d+1);
    test(I(m.mid(),m.r),j,d+1);
}
int main(){
    arithmetic_check();
    I c=Q(225,1000),r=Q(38,10);
    auto f=[&](I z){return phi(1+r)+phi(1-z)-r*z-c*sq(r-z)/2;};
    auto g=[&](I z){return -ln(1-z)-r+c*(r-z);};
    I z=Q(9576,10000);
    require(g(Q(95,100)).r<0&&g(Q(97,100)).l>0&&
        (f(z)+g(z)*(I(.94,.98)-z)).l>0,"Young at 3.8");
    require((Q(19,10)*Q(16,10)-4*exneg(Q(4,10))).l>0,"z convex start");
    require((Q(19,10)*Q(6,10)-4*exneg(Q(14,10))).l>0,"z convex end");
    require((2*Q(4,10)-2+2*exneg(Q(4,10))).r<.25,"w lower");
    require((Q(19,10)*Q(14,10)-2+2*exneg(Q(14,10))).l>1,"w upper");
    require((sq(Q(19,10)-2*exneg(Q(14,10)))-Q(19,10)).l>0,"W+z convex");
    test(I(.25,1),0);
    test(I(1,2.5),1);
    test(I(2.5,90),2);
    I t=Q(2106,1000),v=Q(24,10);
    require(((4*Q(4,10)/Q(106,1000))*t*exneg(90/t)+2*exneg(45)-(v-1)*exneg(92/v)).r<0,"tail");
    ifstream fdata("../uniform-small/all.log");string line;
    int rows=0;
    while(getline(fdata,line)){
        int k;double a,b;istringstream row(line);
        if(!(row>>k>>a>>b))continue;
        require(k==++rows,"order");
        require((I(b)/1.e9).r<70,"ceiling");
        if(k<=7)require((I(b)/1.e9).r<4,"small");
        if(k<=76)require((I(b)/1.e9).r<Q(1772,100).l,"moderate");
        if(k>=73&&k<=422){
             I n=k+1;
             I gap=(n-1/n)/ln(n)-I(b)/1.e9;
             require(gap.l>(k<=75?Q(21,10000):Q(59,10000)).r,"widest");
        }
    }
    require(rows==423,"count");
    printf("PASS %d dimensions, %d secant leaves, large-price tail, Young endpoint\n",rows,leaves);
}

