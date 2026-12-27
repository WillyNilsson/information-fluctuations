// Directed proof of the shifted comparison.  See shifted.tex.
// Interval arithmetic is shared with the endpoint proof.
#define main archived_pair_program
#include "../unequal/pair.cpp"
#undef main
#include <array>
namespace shifted {
I q(int n,int d){return I(n)/d;}
I hull(I a,I b){a.hull(b);return a;}
I maximum(I x,I y){return {max(x.l,y.l),max(x.r,y.r)};}
I minimum(I x,I y){return -maximum(-x,-y);}
I pos(I a){return maximum(a,0);}
I lower(I a){return I(a.l);}
I upper(I a){return I(a.r);}
I sqr(I x){return x.l>0||x.r<0?sq(x):I(0,sq(x).r);}
I J(double x){return I(x)-1-ln(x);}
I J(I x){I v=hull(J(x.l),J(x.r));if(x.l<=1&&1<=x.r)v.l=0;return v;}
I lerp(I t,int n,int* nodes,int* vals) {
    I ans;
    bool got=false;
    for(int i=1;i<n;i++)if(t.r>=nodes[i-1]&&t.l<=nodes[i]){
        I v=vals[i-1]+(t-nodes[i-1])*(vals[i]-vals[i-1])/(nodes[i]-nodes[i-1]);
        if(got)ans.hull(v);else ans=v;
        got=true;
    }
    require(got,"interpolation node");
    return ans/1000;
}
I gu(double w,bool pot){
    if(w>=1)return 0;
    if(pot){
        if(w<=1./128)return q(1460,1000);
        I t=minimum(100,1/I(w));
        if(t.r<=1.5)return q(8,100)*sqr(t-1);
        int node[]={15,20,27,40,60,90,200,500,1000};
        int val[]={20,65,170,350,530,760,1000,1320,1460};
        I z=lerp(maximum(t,1.5)*10,9,node,val);
        if(t.l<1.5)z.hull(q(8,100)*sqr(t-1));
        return z;
    }
    if(w<=1./32)return q(1100,1000);
    int node[]={10,13,15,26,40,80,180};
    int val[]={0,42,70,290,450,730,1100};
    return lerp(minimum(18,1/I(w))*10,7,node,val);
}
I U(I w){return hull(gu(w.l,true),gu(w.r,true));}
I G(I w){return hull(gu(w.l,false),gu(w.r,false));}
I coeff(I p,I w){return G(w)*(p-1)+U(w)-U(p);}
long long nMid=0,nCore=0,nCentral=0,nCut=0;
double lowMid=1,lowCore=1;
void mid(I p,I L,I w,int dep){
    if(L.l>(q(5,2)*ln(p)).r)return;
    I j=ln(12);
    for(int i=0;i<8;i++)j=maximum(j,L-ln(p*L)+ln(q(999,1000)*j/2));
    I cost=L*(L/(q(999,1000)*(j-q(6,5))*(1+2*p*L*exneg(L)))-1);
    I val=G(w)*(p-1)+w*L*(1-q(201,100)*L/p)-(1-w)*cost-q(1,10);
    if(val.l>0){++nMid;lowMid=min(lowMid,val.l);return;}
    if(dep>=60){printf("mid p %.15g L %.15g w %.15g\n",p.l,L.l,w.l);throw runtime_error("mid");}
    double dp=p.width()/p.l,dw=w.width(),dl=L.width()/2;
    if(dp>=dw&&dp>=dl){
        mid({p.l,p.mid()},L,w,dep+1);mid({p.mid(),p.r},L,w,dep+1);
    }else if(dl>=dw){
        mid(p,{L.l,L.mid()},w,dep+1);mid(p,{L.mid(),L.r},w,dep+1);
    }else{
        mid(p,L,{w.l,w.mid()},dep+1);mid(p,L,{w.mid(),w.r},dep+1);
    }
}
struct Band {
    I l,il,e,e1,e2,h1,h2,q0,a,theta;
    I penalty;
    bool last;
    // 0 is the infinite right endpoint. Three admissible families.
    Band(double from,double to,int type) : l(from), last(to==0) {
        penalty=type==3?q(12,100):I(0);
        I h=type==2?20*exneg((15-l)/6):I(2);
        I z=exneg(l);
        theta=type==2?I(0,q(3,5).r):type==3?I(0,.5):q(type==1?4:3,5);
        e=hull(z,to?exneg(to):I(0));
        e1=hull(z*l,to?exneg(to)*to:I(0));
        e2=hull(z*l*l,to?exneg(to)*to*to:I(0));
        h1=hull(h*z*l,to?2*exneg(to)*to:I(0));
        h2=hull(h*z*l*l,to?2*exneg(to)*to*to:I(0));
        il=hull(1/l,to?1/I(to):I(0));
        q0=h1+e*(theta+e);
        a=1-q0;
    }
};
I estimate(const Band &b,I p,I r,I w){
    I z=ln(r/p), rr=sq(r);
    I x=b.e1*p/b.a,y=b.h1*p/b.a,ly=b.h2*p/b.a;
    I t=2*r-1;
    I low=0;
    if(t.l>=0||!b.last){
        I lr=t.l>=0?t*b.l:t/b.il;
        low=pos(lower(lr-z-2*x-ly-y*z));
    }
    I m=exneg(w*low/(p+w*y));
    I eta=exneg(low/upper(y)); // upper for eta_h / h
    I d=maximum(J(p)-p*m,p*(1-m)-1-ln(p));
    I D=b.l*sqr(r-1)-J(r)+d;
    I C=b.a*r*(r-(1+y)*b.il);
    I Z=coeff(p,w)-b.penalty*sqr(pos(1-p));
    if(p.r>=2 && b.penalty.r>0)Z=Z-q(1,10);
    I dis=b.h2*(p-rr)+b.h1*(r-1+p*(1+ln(b.a)+z-b.a*r-w*m-(1-w)*eta))
         +b.e1*(p-(b.theta+b.e)*rr)+b.e*(b.theta+b.e)*(r-1)-sq(b.q0)/b.a;
    I result=D+C*Z+dis;
    // Alternative bound using W_t <= lambda - y lambda/(lambda+t).
    if(result.l<=0 && p.l>=1 && (t.r<=0 || !b.last)){
        I a0=pos(t-b.il*(z+ln(b.a))), u0=pos((t.r<=0?t*b.l:t/b.il)-z-ln(b.a));
        I saving=w/(1+w*(u0+y)/p);
        result=maximum(result,C*(1+Z*b.il)-a0*(1-saving));
    }
    return result;
}
bool central(I p,I r,I w){
    return (50*I(p.l)).l>=49 &&(50*I(p.r)).r<=51 &&
        (200*I(r.l)).l>=199 && (200*I(r.r)).r<=201 && (51*I(w.l)).l>=50;
}
// All upper bounds below are at the left endpoint of each parameter ray.
// Their monotonicity on the ray is proved in the note.
void nearCenter(int type) {
    I l=(type==0||type==3)?10:15, h=type==2?20:2, t=type==1?q(4,5):type==3?I(.5):q(3,5);
    I eps=exneg(l),q0=(h*l+t+eps)*eps,a=1-q0;
    I y=h*l*eps*q(102,100)/a;
    require(a.l>q(999,1000).r && (l*q0/a).r<q(11,1000).l,"a");
    require(y.r<q(93,100000).l && (l*y).r<q(93,10000).l,"Y");
    require(((2*l+1)*y/q(98,100)).r<q(2,100).l,"exponent");
    I fluct=exneg(-q(58,1000)*l);
    I m=eps*fluct*exneg(-q(2,100));
    I error=q(102,100)*h*l*(q0/a+m)+sq(q0)/(a*eps)+eps*l;
    require(error.r<q(7,100).l,"center error");
    I cr=(h*l+q(81,100))*(q(201,100)*l+1)+q(23,10)*l*fluct;
    I cp=l*(h*(l-q(97,100))+1)+q(13,10)*l*fluct;
    I ct=q(11,10)*l*fluct;
    I loss=eps*(sq(cr)/(4*(l-q(51,100)))+sq(cp+ct)/q(type==3?888:1376,1000)+sq(ct)/q(284,1000));
    I gap=(1-t)*l-q(112,100)-loss;
    require(gap.l>q(27,100).r,"center quadratic");
    printf("case %d: loss < %.10g, margin/eps > %.10g\n",type,loss.r,gap.l);
}
// The remaining high sizes for h=2 and L>=10.
void mini(I H,I x,int depth){
    I r=H-1, lambda=2*r-(x+2)*ln(H);
    if(lambda.r<=0 || x.l>r.r)return;
    I D=maximum(H*(H-2-x),sq(r)*r/(3*(H+1)));
    if((sq(x)*lambda/D).r<2.5 && (x*sq(lambda)/D).r<5){++nCut;return;}
    require(depth<50,"small high split");
    if(H.width()>=x.width()){
        mini({H.l,H.mid()},x,depth+1);mini({H.mid(),H.r},x,depth+1);
    }else{
        mini(H,{x.l,x.mid()},depth+1);mini(H,{x.mid(),x.r},depth+1);
    }
}
void core(double a,double b,int type,I p,I r,I w,int dep){
    if(central(p,r,w)){++nCentral;return;}
    a=max(a,(q(5,2)*ln(p)).l);
    if(b>0&&a>b){++nCut;return;}
    Band band(a,b,type);
    I val=estimate(band,p,r,w);
    if(val.l>0){++nCore;lowCore=min(lowCore,val.l);return;}
    if(dep>=85){
        printf("FAIL type %d [%.13g,%.13g] p %.15g,%.15g r %.15g,%.15g w %.15g,%.15g margin %.10g\n",type,a,b,p.l,p.r,r.l,r.r,w.l,w.r,val.l);
        throw runtime_error("core depth");
    }
    double dp=p.width()/p.l,dw=w.width(),dr=r.width()/r.l;
    // Branch heuristics do not decide any mathematical comparison.
    double dist=max({.02,abs(p.mid()-1),3*abs(r.mid()-1),1-w.mid()});
    double dl=b==0?(a>=50?0.:(a<20?.27:.1)):(b-a)*.10;
    dl=dl*min(1.,max(.45,.04/dist));
    if(dl>=max({dp,dr,dw})&&dl>0){
        double m=b==0?(a<20?20:a<30?30:50):(a+b)/2;
        core(a,m,type,p,r,w,dep+1);core(m,b,type,p,r,w,dep+1);
    }else if(dp>=dw&&dp>=dr){
        core(a,b,type,{p.l,p.mid()},r,w,dep+1);core(a,b,type,{p.mid(),p.r},r,w,dep+1);
    }else if(dr>=dw){
        core(a,b,type,p,{r.l,r.mid()},w,dep+1);core(a,b,type,p,{r.mid(),r.r},w,dep+1);
    }else{
        core(a,b,type,p,r,{w.l,w.mid()},dep+1);core(a,b,type,p,r,{w.mid(),w.r},dep+1);
    }
}
}
int main(){
    using namespace shifted;
    setbuf(stdout,nullptr);
    mini({2,12},{0,11},0);
    printf("small high: %lld boxes\n",nCut);
    mid({54,1024},{10,18},{0,1},0);
    printf("middle %lld, lower %.10g\n",nMid,lowMid);
    for(int type=0;type<=3;type++){
        nearCenter(type);
        nCore=nCut=nCentral=0;lowCore=1;
        core((type==0||type==3)?10:15,type==0?15:0,type,{1./128,1024},{.171875,4},{0,1},0);
        printf("case %d: leaves %lld, central %lld, pruned %lld, lower %.10g\n",type,nCore,nCentral,nCut,lowCore);
    }
}

