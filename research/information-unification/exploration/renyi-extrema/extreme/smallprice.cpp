#define SUBCHECK
#include "extend.cpp"
I G(I s,I slab){return slab.l>=8?F(s,slab):(55*s+40)/100;}
I shift(I s){return 2*G(s,s)-s;}
I sw(I s){return 2*G(s.l,s)-s.l;} // h increasing
I sqrtupper(I y){
    double p=sqrt(y.r)*(1+1e-14);
    require(sq(I(p)).l>=y.r,"sqrt");return p;
}
// For price z<=3 use tangent count with j=5. For t>=6 the
// upper bound is proportional to 1/(t-2), hence convex in t.
I numer(double z,double t){
    I l=z;
    if(t>=6)return l*(l/2+5)/(I(t)-2);
    double v=min(1.,sqrtupper(3*l).r);
    if(t>=2)v=min(v,sqrtupper(l).r);
    if(t>0){
        I a=0;
        for(int i=0;i<5;i++)a=exneg((l+2-2*a)/t).l;
        v=min(v,(1-a).r);
    }
    I w=(l+v)*v;
    if(t>=2)w=min(w.r,z);
    if(t>2)w=min(w.r,(sq(l)/(2*(I(t)-2))).r);
    return w+5*I(v);
}
long long visits=0;
struct Piece{double lambda,inv;};
map<pair<double,double>,vector<Piece>> boxes;
void fill(I s,I H,vector<Piece>& out){
    ++visits;
    I x=H-1;
    I l=price(H.l,s.r),r1=price(H.r,s.l);
    if(r1.r<=0||l.l>3)return;
    double lo=max(0.,l.l),hi=min(3.,r1.r);
    if(H.r<=2.718){
        if(s.r<=2)return;
        hi=min(hi,(sq(x)/3).r);
    }
    if(lo>hi)return;
    if(H.width()>.005*min(x.l,3.0)){
        fill(s,{H.l,H.mid()},out);fill(s,{H.mid(),H.r},out);return;
    }
    I u=1;
    if(s.r==0)u=0;
    else if(lo>0)for(int j=0;j<7;j++)u=exneg((I(lo)+2-2*u)/s.r).r;
    I den=max((5*(H-u)).l,min((H*(H+5-s)).l,((H-u)*(H+u+5-s)).l));
    out.push_back({hi,(sq(G(s.r,s))/(c*den)).r});
}
map<tuple<double,double,double>,double> seen;
double mixed(I s,double t){
    auto key=make_tuple(s.l,s.r,t>=6?6:t);
    if(!seen.count(key)){
        double y=min(t,6.);
        I m=0;
        if(s.l>=40){
            // H>2.2s. Use H-u>=H-1 and H+u-s+5>=H-s.
            m=numer(3,y)/(c*(I(22)/10-I(1)/40)*I(12)/10);
        }else{
            if(s.r>2&&s.l<=2.11){
                // For 1<H<1.1 we use sqrt(3 lambda) <= .8 (H-u).
                I z=I(1)/10;
                I q=y>=6? z/3*(5+sq(z)/6)/4 :
                       (I(5)+z+sq(z)/3)*(y>=2?I(58)/100:I(8)/10);
                m=q*sq(G(min(2.11,s.r),s))/(5*c);
            }
            auto ky=make_pair(s.l,s.r);
            if(!boxes.count(ky)){
                auto &out=boxes[ky];
                fill(s,{1.099,2.718},out);fill(s,{2.718,200},out);
            }
            for(auto p:boxes.at(ky)){
                if((I(p.inv)*9).r<=m.r)continue;
                m=max(m.r,(I(p.inv)*numer(p.lambda,y)).r);
            }
        }
        seen[key]=m.r;
    }
    I v=seen[key];
    return t>=6?(4*v/(I(t)-2)).r:v.r;
}
I lowbound(I s,I t,double x,double y){
    return sw(s)+coef(x,s)*(B-y)-mixed(s,t.l>=6?y:t.l);
}
double together(I s,I t,bool both,int alt){
    double m=1e20,v=0;
    if(!both&&loss(t).r>.24)return -1;
    for(double x:{s.l,s.r})for(double y:{t.l,t.r}){
        I z=lowbound(s,t,x,y);
        if(both)z=z+lowbound(t,s,y,x);
        else{auto k1=single(y,x,t,alt);v=max(v,k1.err);z=z+k1.val;}
        m=min(m,z.l);
    }
    if(both)return m;
    I e=loss(t);
    return (I(m)-v*e/(1-e)).l;
}
bool confirm(I s,I t,bool both){
    double m=together(s,t,both,0);
    if(!both&&clip(t)&&s.r<=B.l&&m<=0)m=max(m,together(s,t,false,1));
    if(!both&&clip(t)&&s.r>B.l&&m>0)m=min(m,together(s,t,false,1));
    if(m<=0)return false;
    margin=min(margin,m);return true;
}
void tile(I s,I t,bool both,int dep=0){
    if(confirm(s,t,both)){++leaves;return;}
    if(dep>31){
        printf("fail %.10g %.10g %d at %.9g %.9g, pieces %.9g %.9g\n",s.l,t.l,both,together(s,t,both,0),together(s,t,both,1),lowbound(s,t,s.l,t.l).l,lowbound(t,s,t.l,s.l).l);
        throw runtime_error("too deep");
    }
    if(s.width()/(s.l+3)>=t.width()/(t.l+3)){
        tile({s.l,s.mid()},t,both,dep+1);tile({s.mid(),s.r},t,both,dep+1);
    }else{
        tile(s,{t.l,t.mid()},both,dep+1);tile(s,{t.mid(),t.r},both,dep+1);
    }
}
#ifndef SIGNED
int main(){
    setbuf(stdout,nullptr);
    vector<double> a={0,1,2,3,4,5,6,7,8,10,12,14,20,24,40,50,96,220,300,16384};
    for(size_t i=1;i<a.size();i++){
        for(size_t j=1;j<a.size();j++){
            tile({a[i-1],a[i]},{a[j-1],a[j]},false);
            if(j>=i)tile({a[i-1],a[i]},{a[j-1],a[j]},true);
        }
        printf("from %.8g: %lld leaves, %zu cached, %lld visits, margin %.7g\n",a[i-1],leaves,seen.size(),visits,margin);
    }
}
#endif
