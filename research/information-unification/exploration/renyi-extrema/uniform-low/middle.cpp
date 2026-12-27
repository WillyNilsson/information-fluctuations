// Scalar and one-dimensional checks for middle.md.
#define main archived_main
#include "../unequal/pair.cpp"
#undef main

I q(int n,int d){return I(n)/d;}
I root(I x) {
    auto f=[](double y,mpfr_rnd_t dir){
        require(y>=0&&mpfr_set_d(R.a,y,MPFR_RNDN)==0,"sqrt");
        mpfr_sqrt(R.v,R.a,dir);
        return mpfr_get_d(R.v,dir);
    };
    return {f(x.l,down),f(x.r,up)};
}
I maximum(I a,I b){return {max(a.l,b.l),max(a.r,b.r)};}

I R0(int j,int n,int T) {
    if(j==0)return 0;
    I x=q(j*T,n),r=x;
    for(int k=0;k<36;++k)r=(x+2)*ln(1+r)/2;
    return r;
}
I kernel(I x,I y,I R0,I d){
    if(x.r==0)return 0;
    I z=0;
    if(y.l>0)for(int j=0;j<7;++j)z=ln(1+R0/(d*y)+z);
    return sq(x)/(4*q(999,1000)*(R0+d*y*(1+z)));
}

void weak(int T,I l){
    I b=q(999,1000)*exneg(-l)/l;
    I d=q(6,11)-T*l/(q(999,1000)*b);
    require(d.l>0,"positive weak denominator");
    I coeff=q(12,100)*sq(b-T)/(sq(l)*b);
    require(coeff.l>2.5,"Jensen lower bound");
    require((T*l/b).r<q(14,100).l && (3*l/b).r<q(14,1000).l,"small mass errors");
    const int N=512;
    I R=R0(N,N,T);
    double top=0;
    for(int i=1;i<=N;i++){
        I y0=q((i-1)*T,N),y1=q(i*T,N);
        I v=kernel(T,y0,R,d)+kernel(y1,y0,R0(i,N,T),d);
        top=max(top,v.r/2);
    }
    printf("T %d weak %.8g vs %.8g, gap %.8g\n",T,top,coeff.l,(coeff-top).l);
    require((coeff-top).l>q(42,100).r,"weak gap");
}

struct Segment{I w0,w1,g;};
vector<Segment> mesh;
void setup(){
    int nodes[]={10,13,15,26,40,80,180};
    int vals[]={0,42,70,290,450,730,960};
    int m=16;
    for(int j=1;j<=6;++j)for(int i=0;i<m;++i){
        I a=(nodes[j-1]+q(i,m)*(nodes[j]-nodes[j-1]))/10;
        I b=(nodes[j-1]+q(i+1,m)*(nodes[j]-nodes[j-1]))/10;
        I g=(vals[j-1]+q(i,m)*(vals[j]-vals[j-1]))/1000;
        mesh.push_back({1/b,1/a,g});
    }
    mesh.push_back({0,q(1,18),q(96,100)});
}

void high(int T,I H0,I lo,I hi){
    I a=q(999,1000), eta=q(97,100);
    I z=ln(H0);
    require((2*(H0-1)/z).r<T+2,"high minimum");
    I cap=hi/a*sq(2-(2+2*z)/H0)/(z*(z-2));
    printf("H0 %.4g, coefficient cap %.9g\n",H0.l,cap.r);
    require(cap.r<(4*eta).l,"coefficient cap");
    I b=a*exneg(-lo)/lo,c=a/hi;
    I d=(1+root(1+4/(c*eta)))/2;
    require((2*d).r<12 && (exneg(-2*d)/d).r<b.l,"x below b");
    double best=1e6;
    int cells=0;
    for(int i=800;i<2400;++i){
        I t=I(i,i+1)/200;
        if(t.l>(2*d).r)break;
        I H=exneg(-t);if(H.r<H0.l)continue;
        I s=maximum(T+2,H/d);
        I x=s-2,lambda=2*(H-1)-s*t;
        if(lambda.r<0)continue;
        lambda.l=max(0.,lambda.l);
        I base=2*root(eta*c*H*(H-s))-x;
        for(auto seg:mesh){
            I margin=base-eta*lambda*(1-seg.w0+sq(seg.w1)*lambda/(2*b))+seg.g*(b-x)/hi;
            best=min(best,margin.l);
            if(margin.l<=0){
                printf("failure L %.10g %.10g H %.10g s %.10g w %.10g margin %.10g\n",lo.l,hi.r,H.l,s.l,seg.w0.l,margin.l);
                throw runtime_error("comparison");
            }
        }
        ++cells;
    }
    printf("L %.5g to %.5g: %d cells, lower %.9g\n",lo.l,hi.r,cells,best);
}

int main(){
    setbuf(stdout,nullptr);
    require((exneg(20)+q(41,2)*exneg(10)).r<q(1,1000).l,"scale coefficient");
    require(ln(68).l>q(42,10).r,"price threshold");
    require((2/ln(2)-2).r<q(886,1000).l,"first ratio");
    require((2/ln(5)-q(1,2)).r<q(744,1000).l,"second ratio");
    require((8/ln(5)-2).r<3,"weak threshold");
    require(ln(384).r<6,"weak logarithm bound");
    require((I(68)*q(12,10)/q(52,10)+2).l>17,"least price");
    require((q(3,100)*17*q(32,10)/2).l>q(1,2).r,"least price debit");
    require((q(42,100)*sq(q(11,10))).l>q(1,2).r,"large Q");
    require((q(886,1000)*q(11,10)+q(14,1000)).r<q(999,1000).l,"small Q first");
    require((q(744,1000)*q(11,10)+q(14,100)).r<q(999,1000).l,"small Q second");
    require((sq(q(886,1000))/10+q(14,100)).r<q(1,2).l,"small Q reserve");
    setup();
    int T[]={30,37,50,62},nodes[]={100,106,118,138,150};
    double H0[]={68.5,88,126,164};
    for(int i=0;i<4;i++){
        weak(T[i],q(nodes[i],10));
        high(T[i],H0[i],q(nodes[i],10),q(nodes[i+1],10));
    }
}
