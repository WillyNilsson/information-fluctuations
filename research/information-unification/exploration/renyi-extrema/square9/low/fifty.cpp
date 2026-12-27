// Directed proof for the scalar and endpoint estimates in fifty.md.
#define main omit_pair_main
#include "../../unequal/pair.cpp"
#undef main
namespace fifty {
I q(int n,int d=1000){return I(n)/d;}
I ep(I x){return exneg(-x);}
I phi(I x){return x*ln(x)-x+1;}
I beta=q(9794,10000), cap=q(1208), gamma0=q(1096), ymax=q(1088);
I pmin=q(9196,10000), coeff=q(600)*beta*pmin*pmin;
I entropy(I v){return v*(1-ln(v));}
I fun(I v){return gamma0*coeff*(ep(entropy(v)/(coeff*beta))-1);}
void pos(I x,const char* label){require(x.l>0,label);}
int boxes=0; double minmargin=1.;
void check(I v,int depth=0){
    I margin=q(185,10000)+q(52,10)*v.l-fun(v.r);
    if(margin.l>0) {
        ++boxes; minmargin=min(minmargin,margin.l);
        return;
    }
    require(depth<50,"scalar subdivision");
    check({v.l,v.mid()},depth+1);
    check({v.mid(),v.r},depth+1);
}
void band(I p,I Z,I t){
    I b=q(600)*beta*beta*p*p;
    I eta=(1-beta*p)/(1-q(1,100000000));
    I gain=q(9395,10000)*(1-ep(-b*t))-(b/beta)*(ep(t)-1)*gamma0*eta;
    I loss=((1+ln(Z))/p+cap)/Z;
    pos(gain-loss-q(3),"overlap margin");
    printf("p0 %.3f, gain > %.8f, loss < %.8f, margin > %.8f\n",
       p.l,gain.l-1.e-8,loss.r+1.e-8,(gain-loss).l-1.e-8);
}
}
int main(){
    using namespace fifty;
    I L=50, p=pmin, zero=q(1,100000000);
    pos((1-2/sq(L))*(1-1/(L-q(1)))+q(600)/sq(L)-beta,"beta");
    pos(ep(L*q(100))-2*ep(1)*8/q(400),"shift");
    pos(L+q(1052)-L/beta,"u");
    pos(beta*ep(-q(2052))-q(125),"z min");
    pos(1-(1-ln(beta)+ln(20))/L-p,"central p");
    pos(ymax-1/p,"central maximum");
    pos(cap-1/(beta*p*p),"central scale");
    pos(gamma0-1/(1-(1+ln(20/q(700)))/L),"density");
    pos(q(994,10000)-(1-beta*p)/(1-zero),"truncated mean");
    pos(1-1/(20*beta*p*p)-zero-q(9395,10000),"fraction cap");
    pos(ep(14)-q(6050)*(sq(L)+1)-L*(1+(sq(L)+2)*I(19)/3),"omitted");
    pos(ep(q(16,100)*L)-(sq(L)+1)/q(400)/ep(1),"exceptional");
    pos(q(1187)*entropy(q(10))-fun(q(10)),"secant");
    pos(q(3706)-fun(1),"large v");
    pos(q(185,10000)-q(1187)*ep(-q(5200)/q(1187)),"small tangent");
    pos(L*q(955)/2-q(3706)*(1+ln(100)),"large tangent");
    pos(q(385)*phi(ymax/2)-q(185,10000),"small z");
    pos(q(385)*phi(ymax/20)-q(185,10000)-(q(5200)-L*q(955)/20)*q(994,10000),"intermediate z");
    check({q(10).l,1});
    printf("interval bound: %d boxes, margin > %.9g\n",boxes,minmargin*.9999);
    pos(ep(q(4250)-1+ln(beta))-25,"second band");
    pos(ep(5-1+ln(beta))-53,"third band");
    pos(ep(q(7500)-1+ln(beta))-650,"fourth band");
    pos(ep(15-1+ln(beta))-1000000,"last band");
    band(q(915),20,q(1400));
    band(q(900),25,q(1350));
    band(q(850),53,q(1150));
    band(q(700),650,q(750));
    band(q(400),1000000,q(300));
    pos(q(955)/(q(1100)*q(1187))-q(730),"small residual");
    pos(q(385)*phi(ymax/q(1100))-q(1187)*ep(-q(955)*L/(2*q(1187))),"small interval");
    pos(1-23*ep(-q(130)*L)-1000*ep(-q(490)*L)-ep(-q(10)*L),"final envelope");
    pos(1-16*L*(1+q(400)*L)*ep(-q(210)*L)/q(700)/(1-zero),"high shell");
    pos(q(400)-ln(1/q(49))/(3*L/19),"remaining output");
    puts("fifty checks passed");
}
