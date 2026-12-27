// Directed proof for the scalar and endpoint estimates in hundred.md.
#define main omit_pair_main
#include "../../unequal/pair.cpp"
#undef main
namespace hundred {
I q(int n,int d=1000){return I(n)/d;}
I ep(I x){return exneg(-x);}
I phi(I x){return x*ln(x)-x+1;}
I beta=q(9897,10000), cap=q(1098), gamma0=q(1124), ymax=q(1042);
I entropy(I v){return v*(1-ln(v));}
I fun(I v){return gamma0/(2*cap)*(ep(2*cap*entropy(v)/beta)-1);}
void pos(I x,const char* label){require(x.l>0,label);}
int boxes=0; double minmargin=1.;
void check(I v,int depth=0){
    I margin=q(11)+q(58,10)*v.l-fun(v.r);
    if(margin.l>0) {
        ++boxes; minmargin=min(minmargin,margin.l);
        return;
    }
    require(depth<50,"scalar subdivision");
    check({v.l,v.mid()},depth+1);
    check({v.mid(),v.r},depth+1);
}
void band(I p,I Z,I t){
    I b=q(35,100)*ymax*beta*p*p;
    I eta=(1-beta*p)/(1-q(1,100000000));
    I gain=(q(887)*(1-ep(-b*t))-b*(ep(t)-1)*gamma0*eta)/ymax;
    I loss=((1+ln(Z))/p+cap)/Z;
    pos(gain-loss-q(25,10000),"overlap margin");
    printf("p0 %.3f, gain > %.8f, loss < %.8f, margin > %.8f\n",
       p.l,gain.l-1.e-8,loss.r+1.e-8,(gain-loss).l-1.e-8);
}
}
int main(){
    using namespace hundred;
    I L=100, p=q(9599,10000), zero=q(1,100000000);
    pos((1-2/sq(L))*(1-1/(L-q(1)))-beta,"beta");
    pos(ep(L*q(50))-2*ep(1)*10/q(450),"shift");
    pos(L+q(1041)-L/beta,"u");
    pos(beta*ep(-q(2041))-q(125),"z min");
    pos(1-(1-ln(beta)+ln(20))/L-p,"central p");
    pos(ymax-1/p,"central maximum");
    pos(cap-1/(beta*p*p),"central scale");
    pos(5-1/(beta*q(450)*q(450)),"total scale");
    pos(gamma0-1/q(890),"density");
    pos(1-20*ep(-10)-I(5)/100-q(948),"posterior slack");
    pos(q(501,10000)-(1-beta*p)/(1-zero),"truncated mean");
    pos(q(55)-1/(20*beta*p*p),"fraction cap");
    pos(beta*(1-q(55)-zero)*(1-(1-beta*p)/(1-ep(-q(6990))))-q(887),"M");
    pos(ep(20)-5*(sq(L)+1)-L*(1+(sq(L)+2)*I(19)/3),"omitted");
    pos(ep(q(14,100)*L)-(sq(L)+1)/q(450)/ep(1),"exceptional");
    pos(q(1210)*entropy(q(10))-fun(q(10)),"secant");
    pos(q(4200)-fun(1),"large v");
    pos(q(11)-q(1210)*ep(-q(5800)/q(1210)),"small tangent");
    pos(q(45500)-q(4200)*(1+ln(100)),"large tangent");
    pos(q(120)*phi(ymax/2)-q(11),"small z");
    pos(q(120)*phi(ymax/10)-q(11)-q(1250)*q(501,10000),"intermediate z");
    check({q(10).l,1});
    printf("interval bound: %d boxes, margin > %.9g\n",boxes,minmargin*.9999);
    pos(ep(5-1+ln(beta))-53,"second band");
    pos(ep(10-1+ln(beta))-7800,"third band");
    pos(ep(20-1+ln(beta))-100000000,"last band");
    band(q(950),20,2);
    band(q(900),53,q(1300));
    band(q(800),7800,q(1100));
    band(q(450),100000000,q(250));
    pos(q(910)/(q(1100)*q(1210))-q(680),"small residual");
    pos(q(120)*phi(ymax/q(1100))-q(1210)*ep(-q(45500)/q(1210)),"small interval");
    pos(1-13*ep(-q(40)*L)-800*ep(-q(380)*L)-ep(-q(10)*L),"final envelope");
    pos(1-16*L*(1+q(450)*L)*ep(-q(150)*L)/q(860)/(1-zero),"high shell");
    pos(q(200)-ln(1/q(49))/(3*L/19),"remaining output");
    puts("hundred checks passed");
}
