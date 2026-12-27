// Scalar endpoint certificates for the finite transition.
// Price certification and rectangle interpolation adapt ../low/local.cpp.
#define main saturated_certificate
#include "../unequal/pair.cpp"
#undef main
#include <cstdlib>
const int endPt=524288;
I b0,c0,baseB,logN,flat,thick;
I overGrid;
int pivot,regime,stage;
double knots[9];
I vals[9];
I g(double s) {
    for(int i=1;i<9;i++)if(s<=knots[i])
        return (vals[i-1]+(I(s)-knots[i-1])*(vals[i]-vals[i-1])/(I(knots[i])-knots[i-1]))/logN;
    throw runtime_error("node");
}
I penalty(I s,bool costly){
    I x=s-2, p=baseB/x;
    I u=(I(16)/100)/logN*sq(max(0.,(flat-p).r));
    I a=I(13)/10/sq(x)-I(25)/100000;
    I z=(regime==0?I(4)/1000:I(0))*(I(1001)/1000*p-thick);
    I w=(costly?I(1)/10/logN:I(0));
    return max({0.,a.r,z.r,u.r,w.r});
}
I shift(I e){return e.l>.1?I(24)/100:I(0);}
I K(I l,I t,I e,I v){
    return (t-B)*(l-1)+b0*W(l,t,v)+e*max(0.,(t-B).r)+shift(e)*(t-2);
}
long long splitcount=0;
double coefmin=1;
I price(I H,I s){return 2*(H-1)-s*ln(H);}
// Check a residual interval to the LEFT of the quadratic test.
// K is convex so chord interpolation dominates it. Delta is convex.
// H goes from Hlo (may lie below the price cutoff) to Hhi.
void left(double s,double t,double e,I xi,double Hlo,double Hhi,int depth){
    I a=price(Hlo,s),z=price(Hhi,s);
    if(z.r<3)return;
    ++splitcount;
    if(depth>=50){printf("bad left s %.12g t %.12g H %.12g\\n",s,t,Hlo);throw runtime_error("left intervals");}
    if(a.l>=3) {
        I ka=K(a,t,e,low(a,t)),kz=K(z,t,e,low(z,t));
        I u=low(a,s),D=(Hlo-u)*(Hlo+u-s);
        if((xi*D-ka).l>0&&(xi*(D+(Hlo-u)*(z-a))-kz).l>0)return;
    }else{
        I h(Hlo,Hhi), l(3,max(3.,z.r));
        I v=low(l,s);
        if((xi*(h-v)*(h+v-s)-K(l,t,e,low(l,t))).l>0)return;
    }
    double m=(Hlo+Hhi)*.5;
    left(s,t,e,xi,Hlo,m,depth+1);
    left(s,t,e,xi,m,Hhi,depth+1);
}
map<tuple<double,double,int>,double> memo2;
double peak2(double s,double t,int flag){
    auto key=make_tuple(s,t,flag);
    auto it=memo2.find(key);if(it!=memo2.end())return it->second;
    double e=flag?.20:0x1p-40;
    double y=t-2,b1=b0.mid();
    double lo=s,hi=(s+70)*40;
    // Search only for a good quadratic comparison point.
    for(int n=0;n<55;n++){
        double x=(lo+hi)*.5;
        double l=2*(x-1)-s*log(x);
        if(l<3.00001){lo=x;continue;}
        double u=un(l,s),v=un(l,t);
        double G=y*(l-1+(flag?.24:0.))-b1*(y*(1-v)-v*(2-v))+e*max(0.,t-B.mid());
        if(G<=0||(y-b1*v)*(x+u-s)>G)lo=x;else hi=x;
    }
    I H=hi,l=price(H,s),u=low(l,s),v=low(l,t);
    I D=(H-u)*(H+u-s),G=K(l,t,e,v),gp=I(y)-b0*v;
    I xi=G/D*(1+I(1)/10000000000.);
    require(xi.l>0 && H.l>s && l.l>3,"positive proposal");
    I p=xi*D-G,q1=xi*(H-u)-gp;
    I curv=xi/2-b0*v/(t-2*v);
    auto direct=[&](){
        I cap=xi*(1+I(1)/10000);
        left(s,t,e,cap,s,(I(s)+2*I(y)/cap).r,0);
        return memo2[key]=(sq(I(s)-2)*cap/c0).r;
    };
    if(flag && t>40) {
        double l0=s,h0=(s+70)*40;
        for(int it=0;it<56;it++){
            double x=(l0+h0)/2;
            if(2*(x-1)-s*log(x)<3)l0=x;else h0=x;
        }
        I smallU=low(3,s),smallD=(h0-smallU)*(h0+smallU-s);
        double trial=(K(3,t,e,low(3,t))/smallD).r;
        if(trial>xi.l){xi=trial;return direct();}
    }
    if(!(p.l>0&&curv.l>0&&(p*curv*2-q1*q1).l>0))return direct();
    // First try all the way to 3, then shorten the left end if needed.
    for(int j=0;j<=16;j++){
        double a= j==0?3 : (hi-(hi-s)/pow(2.,j));
        I z=j==0?I(3):price(a,s);
        if(z.l<3)continue;
        I shift=l-z, chord=xi*(D-(H-u)*shift+sq(shift)/4)-K(z,t,e,low(z,t));
        if(chord.l<=0)continue;
        // Splitting at half the distance to the left endpoint is not
        // required. The divided second difference of K is monotone.
        I gamma=(chord-p+q1*shift)/sq(shift);
        if(gamma.l>0&&(4*p*gamma-q1*q1).l>0){
            if(j>0)left(s,t,e,xi,s,a,0);
            return memo2[key]=(sq(I(s)-2)*xi/c0).r;
        }
    }
    return direct();
}
double vmin2=1;
bool prove2(I s,I t){
    I es=errorI(s),et=errorI(t);
    if(max(es.r,et.r)>.25)return false;
    double u=0,v=0,m=1e20;
    for(double x:{s.l,s.r})for(double y:{t.l,t.r}){
        double a=peak2(x,y,s.l<50),z=peak2(y,x,t.l<50);
        u=max(u,a);v=max(v,z);
        I test=2*(I(x)-2)*(I(y)-2)+g(x)*(I(x)-2)*(B-y)+g(y)*(I(y)-2)*(B-x)-a-z;
        test=test-(penalty(x,s.l<pivot)+penalty(y,t.l<pivot))*(I(x)-2)*(I(y)-2);
        if(stage<600&&((s.l>=8 && s.r<=20 && t.l>=50 && t.r<=100)||(t.l>=8 && t.r<=20 && s.l>=50 && s.r<=100)))
            test=test-I(12)/100*(I(x)-2)*(I(y)-2);
        m=min(m,test.l);
        vmin2=min(vmin2,(test/((I(x)-2)*(I(y)-2))).l);
        if(m<=0){
            printf("a %.6g z %.6g g %.7g %.7g\n",a,z,g(x).l,g(y).l); printf("failure x %.12g y %.12g margin %.9g\n",x,y,m);
            throw runtime_error("failed corner");
        }
    }
    I rem=I(m)-u*es/(1-es)-v*et/(1-et);
    rem=rem-(g(s.r)-g(s.l))*(I(s.r)-s.l)*max(0.,(B-t).r)/4;
    rem=rem-(g(t.r)-g(t.l))*(I(t.r)-t.l)*max(0.,(B-s).r)/4;
    if(rem.l>0){margin=min(margin,rem.l);return true;}
    return false;
}
void grid2(I s,I t,int dep=0){
    if(prove2(s,t)){++leaves;return;}
    require(dep<60,"depth");
    if(s.width()/s.l>=t.width()/t.l){
        grid2({s.l,s.mid()},t,dep+1);grid2({s.mid(),s.r},t,dep+1);
    }else{
        grid2(s,{t.l,t.mid()},dep+1);grid2(s,{t.mid(),t.r},dep+1);
    }
}

long long tails=0;
double spare=100;
void check(I s,int dep){
    I a=ln(s.l)-1+2/I(s.l),z=1;
    for(int i=0;i<14;i++)z=a+ln(z);
    I bound=(1-2/s)/(z*c0);
    I tail=I(10)/138/c0;
    I slack=2+g(endPt)*(b0/(s-2)-1)-g(s.r)-tail-penalty(s,s.l<pivot)-I(16)/100/logN-bound;
    if(slack.l>0){++tails;spare=min(spare,slack.l);return;}
    if(dep>50){printf("tail %g %g margin %.10g\n",s.l,s.r,slack.l);throw runtime_error("tail failed");}
    check({s.l,s.mid()},dep+1);check({s.mid(),s.r},dep+1);
}
void node(int n,int theta,int step,int a,int t){
    logN=ln(n); baseB=(I(n)-1/I(n)-I(theta)/10000)/logN-2;
    overGrid=(I(14)/100)*sq(I(step)/10000);
    b0=I(n)/(I(n)/baseB+overGrid);
    B=b0+2;c0=b0/n;flat=I(a)/1000;thick=I(t)/1000;
    tails=leaves=splitcount=0;
    memo2.clear();
    spare=margin=vmin2=1;
    int pos[]={0,126,160,220,290,440,730,1035,0};
    int val[]={0,0,50,175,361,695,925,1000,1000};
    regime=stage>=700;
    if(regime){
        pos[1]=115;val[2]=104;
        if(stage>=1600){pos[1]=108;val[2]=122;}
        if(stage>=4000){pos[1]=103;val[2]=123;}
    }
    pivot=2+int(ceil((baseB*I(54)/100).r));
    knots[0]=6;knots[8]=endPt;
    for(int i=1;i<8;i++)knots[i]=2+ceil((baseB*pos[i]/100).r);
    for(int i=0;i<9;i++)vals[i]=I(val[i])/1000;
    vector<double> nodes={6,8,9,10,14,20,30,40,50,100,double(pivot)};
    for(int i=1;i<9;i++)nodes.push_back(knots[i]);
    sort(nodes.begin(),nodes.end());
    nodes.erase(unique(nodes.begin(),nodes.end()),nodes.end());
    int count=int(nodes.size())-1;
    for(int i=0;i<count;i++)check({nodes[i],nodes[i+1]},0);
    require((1-g(endPt)-I(10)/138/c0-I(16)/100/logN).l>0,"double tail");
    for(int i=0;i<count;i++)
        for(int j=i;j<count;j++)grid2({nodes[i],nodes[i+1]},{nodes[j],nodes[j+1]});
    printf("k %d theta %d step %d A %d t %d leaves %lld peaks %zu tail %lld, margins %.8g %.8g %.8g\n",n,theta,step,a,t,leaves,memo2.size(),tails,spare,margin,vmin2);
}
int main(){
    setbuf(stdout,nullptr);
    int n,th,step,a,t;
    int checked=0;
    while(scanf("%d %d %d %d %d %d",&n,&th,&step,&a,&t,&stage)==6){
        node(n,th,step,a,t);
        ++checked;
    }
    require(feof(stdin)&&checked>0,"node file");
}
