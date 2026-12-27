#define SIGNED
#include "smallprice.cpp"
I capq=I(103)/100;
struct Face {double lambda,j,h;};
I rate(I s){return I(s.l<12?130:s.l<14?142:s.l<24?160:180)/1000;}
I rootBox(I a){
    double p=sqrt(a.l)*(1-1e-14);
    require(sq(I(p)).r<=a.l,"sqrt lower");
    return {p,sqrtupper(a).r};
}
I positiveLow(I l,double s){
    if(s==0)return 0;
    I v(0,1);
    for(int i=0;i<5;i++)v=exneg((l+2-2*v)/s);
    return v;
}
long long visits2=0;
map<pair<double,double>,vector<Face>> tabs;
void form(I s,I H,vector<Face>& out){
    I lo=price(H.l,s.r),hi=price(H.r,s.l);
    if(hi.r<.718||lo.l>hi.r)return;
    ++visits2;
    I l(max(lo.l,.718),hi.r);
    if(l.l*10000<7181)l.l=(I(718)/1000).l;
    I u(0,1);
    if(H.width()<H.l/16)u=I(0,positiveLow(l.l,s.r).r);
    if(((H-u)*(H+u-s)*c*capq).l>sq(F(s.r,s)).r && s.l>=8)return;
    if(H.width()>.002*H.l){
        form(s,{H.l,H.mid()},out);form(s,{H.mid(),H.r},out);return;
    }
    u.l=positiveLow(l.r,s.l).l;
    I X=H-u,A=H+u-s;
    for(int j:{0,5}){
        if((j==0&&l.r<3)||(j==5&&l.l>3))continue;
        I F1=j==0?F(s,s):G(s,s);
        I C=c*capq*X*(A+j);
        if(sq(F1).r<=C.l)continue;
        I F2=(72*s+30)/100;
        I f0(min(F1.l,F2.l),min(F1.r,F2.r));
        I f1=rootBox(C);
        I hj=max(double(j),(sq(f0)/(c*capq*X)-A).r);
        I h=2*max(f0.l,f1.l)-s;
        out.push_back({j==5?min(3.,l.r):l.r,hj.r,h.l});
    }
}
map<tuple<double,double,double>,double> seen2;
I adjusted(I s,double t){
    auto key=make_tuple(s.l,s.r,t);
    if(seen2.count(key))return seen2[key];
    auto g=make_pair(s.l,s.r);
    if(!tabs.count(g))form(s,{2.718,560},tabs[g]);
    double m=1e10;
    for(auto p:tabs.at(g)){
        I l=p.lambda,j=p.j;
        if((p.h-capq*(l+1+j)).l>=m)continue;
        I cost=l+1+j;
        if(t>2){
            I w=(l/2+j)*l/(I(t)-2);
            if((p.h-capq*w).l>=m)continue;
            cost=min(cost.r,w.r);
        }
        if(t>0){
            I v=positiveLow(l,t);
            I w=l+1-t+v*(t-v)+j*(1-v);
            cost=min(cost.r,w.r);
        }
        m=min(m,(p.h-capq*cost).l);
    }
    return seen2[key]=m;
}
double signedPair(I s,I t,int mode,int alt){
    double m=1e20,v=0;
    if(mode==0&&loss(t).r>.24)return -1;
    I g=adjusted(s,t.l);
    for(double x:{s.l,s.r})for(double y:{t.l,t.r}){
        I val=g+rate(s)*(B-y);
        if(mode==0){auto q=single(y,x,t,alt);v=max(v,q.err);val=val+q.val;}
        if(mode==1)val=val+lowbound(t,s,y,x);
        if(mode==2)val=val+adjusted(t,s.l)+rate(t)*(B-x);
        m=min(m,val.l);
    }
    if(mode)return m;
    I e=loss(t);
    return (I(m)-v*e/(1-e)).l;
}
void signedTile(I s,I t,int mode,int dep=0){
    double m=signedPair(s,t,mode,0);
    if(!mode&&clip(t)&&s.r<=B.l&&m<=0)m=max(m,signedPair(s,t,mode,1));
    if(!mode&&clip(t)&&s.r>B.l&&m>0)m=min(m,signedPair(s,t,mode,1));
    if(m>0){margin=min(margin,m);++leaves;return;}
    if(dep>28){
        printf("failure %.10g %.10g %d at %.9g %.9g, pieces %.9g\n",s.l,t.l,mode,signedPair(s,t,mode,0),signedPair(s,t,mode,1),adjusted(s,t.l).l);
        throw runtime_error("signed depth");
    }
    if(s.width()/(s.l+3)>=t.width()/(t.l+3)){
        signedTile({s.l,s.mid()},t,mode,dep+1);signedTile({s.mid(),s.r},t,mode,dep+1);
    }else{
        signedTile(s,{t.l,t.mid()},mode,dep+1);signedTile(s,{t.mid(),t.r},mode,dep+1);
    }
}
void floorTest(I s,int mode,int dep=0){
    if(!mode&&clip(s))return; // true by construction
    double m=1e20,v=0;
    for(double x:{s.l,s.r}){
        I test=(B-x)*13/100+I(s.l<12?13:65)/100;
        if(mode==0){auto q=single(x,0,s,0);v=max(v,q.err);test=test+q.val;}
        if(mode==1)test=test+lowbound(s,0,x,0);
        if(mode==2)test=test+adjusted(s,0)+rate(s)*B;
        m=min(m,test.l);
    }
    if(!mode){I e=loss(s);m=e.r>=.24?-1:(I(m)-v*e/(1-e)).l;}
    if(m>0){margin=min(margin,m);++leaves;return;}
    if(dep>20){printf("floor failure %.12g %d at %.9g\n",s.l,mode,m);throw runtime_error("floor");}
    floorTest({s.l,s.mid()},mode,dep+1);floorTest({s.mid(),s.r},mode,dep+1);
}
int main(){
    setbuf(stdout,nullptr);
    vector<double> a={0,1,2,3,4,5,6,7,8,10,12,14,20,24,40,50,96,180,220,300,16384};
    for(size_t i=1;i<a.size();i++)for(int k1=0;k1<(a[i]<=180?3:2);k1++)floorTest({a[i-1],a[i]},k1);
    printf("floors %lld, margin %.8g\n",leaves,margin);
    for(size_t i=1;a[i]<=180;i++){
        for(size_t j=1;j<a.size();j++){
            for(int m=0;m<2+(j>=i&&a[j]<=180);m++)signedTile({a[i-1],a[i]},{a[j-1],a[j]},m);
        }
        printf("from %.8g: %lld leaves, %zu cached, %lld visits, margin %.7g\n",a[i-1],leaves,seen2.size(),visits2,margin);
    }
}
