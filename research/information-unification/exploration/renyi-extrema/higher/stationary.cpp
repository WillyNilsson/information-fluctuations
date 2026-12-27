// Directed proof for the stationary systems with k = 2 and k = 3.
// See README-stationary.md for the equations, coverage, and hypotheses.
#include <mpfr.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <stdexcept>
#include <limits>
using namespace std;

static_assert(numeric_limits<double>::radix==2 && numeric_limits<double>::digits==53,
              "binary64 endpoints required");
void require(bool ok,const char* why){if(!ok) throw runtime_error(why);}
struct Empty {}; // Only a proved disjoint intersection can prune a box.

// Every interval endpoint is a finite dyadic. Conversion into MPFR is
// exact. Both the operation and export use the same directed rounding.
// Native elementary functions appear only in proposals checked below.
struct Directed {
    mpfr_t a,b,v;
    Directed(){mpfr_inits2(53,a,b,v,(mpfr_ptr)0);}
    ~Directed(){mpfr_clears(a,b,v,(mpfr_ptr)0);}
    template<auto op> double calc(double x,double y,mpfr_rnd_t d){
        require(mpfr_set_d(a,x,MPFR_RNDN)==0 && mpfr_set_d(b,y,MPFR_RNDN)==0,"import");
        op(v,a,b,d);
        double z=mpfr_get_d(v,d);
        require(isfinite(z),"non-finite interval arithmetic");
        return z;
    }
    double logarithm(double x,mpfr_rnd_t d){
        require(x>0 && mpfr_set_d(a,x,MPFR_RNDN)==0,"log domain");
        mpfr_log(v,a,d);
        double z=mpfr_get_d(v,d);
        require(isfinite(z),"non-finite log");
        return z;
    }
} R;
constexpr auto down=MPFR_RNDD, up=MPFR_RNDU;
struct I {
    double l,r;
    I(double a=0):l(a),r(a){require(isfinite(a),"point");}
    I(double a,double b):l(a),r(b){require(isfinite(a)&&isfinite(b)&&a<=b,"invalid interval");}
    double width()const{return r-l;} // for branch scheduling only
    double mid()const{return (l+r)/2;}
    void meet(I x){l=max(l,x.l);r=min(r,x.r);if(l>r)throw Empty{};}
    void hull(I x){l=min(l,x.l);r=max(r,x.r);}
    bool away()const{return l>0||r<0;}
};
I operator+(I x,I y){return {R.calc<mpfr_add>(x.l,y.l,down),R.calc<mpfr_add>(x.r,y.r,up)};}
I operator-(I x,I y){return {R.calc<mpfr_sub>(x.l,y.r,down),R.calc<mpfr_sub>(x.r,y.l,up)};}
I operator-(I x){return {-x.r,-x.l};}
I operator*(I x,I y){
    auto d=[](double a,double b){return R.calc<mpfr_mul>(a,b,down);};
    auto u=[](double a,double b){return R.calc<mpfr_mul>(a,b,up);};
    if(x.l>=0){
        if(y.l>=0)return {d(x.l,y.l),u(x.r,y.r)};
        if(y.r<=0)return {d(x.r,y.l),u(x.l,y.r)};
        return {d(x.r,y.l),u(x.r,y.r)};
    }
    if(x.r<=0)return -((-x)*y);
    if(y.l>=0)return {d(x.l,y.r),u(x.r,y.r)};
    if(y.r<=0)return {d(x.r,y.l),u(x.l,y.l)};
    return {min(d(x.l,y.r),d(x.r,y.l)),max(u(x.l,y.l),u(x.r,y.r))};
}
I operator/(I x,I y){
    require(y.away(),"division by interval containing zero");
    return x*I(R.calc<mpfr_div>(1,y.r,down),R.calc<mpfr_div>(1,y.l,up));
}
I ln(I a){return {R.logarithm(a.l,down),R.logarithm(a.r,up)};}
I ph(I x){return x*ln(x)-x+1;}
I h(I x){return (x-1)*(x-1)-2*ph(x);}
I phi(I x){require(x.l>=1,"upper branch");return {ph(x.l).l,ph(x.r).r};}
I philo(I x){require(x.l>0&&x.r<=1,"lower branch");return {ph(x.r).l,ph(x.l).r};}

long long lowTests,invTests;
// For lambda>0 and m>=0, g(b)=2(b-1)-(2+m)log b-lambda decreases
// strictly on 0<b<1. Newton proposes an endpoint, never a proof.
double root(double lam,double m,bool lower){
    ++lowTests;
    require(lam>0 && m>=0,"low parameters");
    double z=-lam/(2+m);
    for(int n=0;n<12;n++){
        double e=exp(z);
        z-=(2*(e-1)-(2+m)*z-lam)/(2*e-(2+m));
    }
    double p=exp(z);
    for(double rad=0x1p-44;rad<0.5;rad*=8){
        double q=min(1.,p*(lower?1-rad:1+rad));
        if(!(q>0&&q<=1))continue;
        I g=2*(I(q)-1)-(I(2)+m)*ln(q)-lam;
        if(lower?g.l>=0:g.r<=0)return q;
    }
    throw runtime_error("unverified low endpoint");
}
I low(I la,I m){return {root(la.r,m.l,true),root(la.l,m.r,false)};}

// Increasing inverse of phi on [1,infinity).
double high(double t,bool lower){
    ++invTests;
    require(t>0,"high inverse domain");
    double x=sqrt(2*t)+t/5;
    for(int n=0;n<10;n++)x-=((1+x)*log(1+x)-x-t)/log(1+x);
    for(double rad=0x1p-44;rad<0.5;rad*=8){
        double q=(1+x)*(lower?1-rad:1+rad);
        if(!(q>=1))continue;
        I value=ph(q);
        if(lower?value.r<=t:value.l>=t)return q;
    }
    throw runtime_error("unverified upper endpoint");
}
I invlow(I c){return {high(c.l,true),high(c.r,false)};}
I gap(I la,I L,I B){return la*B-(1-L)*(1-L)-h(B);}

int k;
enum Field{HIGH,SCALE,MASS,PRICE,MULT,EPS};
constexpr int N=19;
using Vector=array<I,N>;
struct Box {
    I H[3],a[3],p[3],la[3],m[3],ep[3],V;
    Box(){
        V={(I(k==2?62816:91991)/100000).l,(I(32283*k)/100000).r};
        for(int i=0;i<k;i++){
            H[i]={4,100};a[i]={0,(I(1)/5).r};p[i]={0,0.25};
            la[i]={1,100};m[i]={0,100};ep[i]={0,100};
        }
    }
    int widest()const{
        int j=0;
        for(int i=1;i<k;i++)if(H[i].width()>H[j].width())j=i;
        return j;
    }
    double width()const{return H[widest()].width();}
    // Exchangeability: the new box must contain ALL index permutations.
    Vector symHull()const{
        Vector v{};
        for(int i=0;i<k;i++){
            I values[]={H[i],a[i],p[i],la[i],m[i],ep[i]};
            for(int j=0;j<k;j++)for(int f=0;f<6;f++){
                if(i==0)v[f*k+j]=values[f];
                else v[f*k+j].hull(values[f]);
            }
        }
        v[6*k]=V;
        return v;
    }
    void step(){
        I B[3][3],L[3],C[3],Z[3],b[3],p0=1;
        for(int i=0;i<k;i++){
            if(i)H[i].meet({H[i-1].l,100});
            if(i<k-1)H[i].meet({4,H[i+1].r});
            C[i]=phi(H[i]);Z[i]=ln(H[i]);
            p[i].meet(I(0,1)/H[i]);
            p0=p0-p[i];
            I ratio=1;
            for(int j=0;j<k;j++)if(j!=i)ratio=ratio-I(0,a[j].r);
            a[i].meet(ratio/C[i]);
            H[i].meet(invlow(ratio/a[i]));
            ep[i].meet((I(0,1)+I(0,V.r)/a[i])/H[i]);
            la[i].meet(H[i]-2*Z[i]-ep[i]);
            m[i].meet((H[i]-2+ep[i])/Z[i]);
            m[i].meet((2*(H[i]-1)-la[i])/Z[i]-2);
            L[i]=low(la[i],0);
            b[i]=la[i]-(1-L[i])*(1-L[i]);
        }
        I v1=0;
        for(int i=0;i<k;i++){
            for(int j=0;j<k;j++)if(j!=i)B[i][j]=low(la[j],m[i]);
            v1=v1+a[i]*b[i];
        }
        V.meet(v1);
        for(int i=0;i<k;i++){
            I u=1,w=1-p0*L[i],E=0,M=0,vo=0;
            for(int j=0;j<k;j++)if(j!=i){
                u=u-a[j]*philo(B[i][j]);
                w=w-p[j]*B[j][i];
                I g=gap(la[j],L[j],B[i][j]);
                if(g.r<0)throw Empty{};
                g.l=max(0.,g.l);
                E=E+a[j]*g;
                M=M+p[j]*B[j][i]*(H[i]-B[j][i]+m[j]-m[i]);
                vo=vo+a[j]*b[j];
            }
            a[i].meet(u/C[i]);p[i].meet(w/H[i]);
            ep[i].meet((L[i]*(2-L[i])+E/a[i])/H[i]);
            la[i].meet((V-vo)/a[i]+(1-L[i])*(1-L[i]));
            M=M+p0*L[i]*(H[i]-L[i]-m[i]);
            I T=2*Z[i]-1+V-M;
            m[i].meet(T+ep[i]);
            H[i].meet(2+Z[i]*T+(Z[i]-1)*ep[i]);
        }
    }
};

long long nodes,leaves;
Vector terminal;
void scan(Box b,int depth){
    ++nodes;
    require(nodes<=2000000 && depth<=120,"branch limit");
    try{
        for(int r=0;r<12;r++){
            double W=b.width();
            b.step();
            if(r>=2 && b.width()>.90*W)break;
        }
        if(b.width()<1e-6){
            Vector q=b.symHull();
            if(!leaves)terminal=q;
            else for(int i=0;i<=6*k;i++)terminal[i].hull(q[i]);
            ++leaves;return;
        }
        int j=b.widest();Box c=b;double m=b.H[j].mid();
        require(b.H[j].l<m && m<b.H[j].r,"stalled split");
        b.H[j].r=m;c.H[j].l=m;scan(b,depth+1);scan(c,depth+1);
    }catch(const Empty&){}
}
void show(const Vector& v){
    const char* names[]={"H","a","p","lambda","m","eps","V"};
    for(int f=0;f<7;f++){
        I z=v[f*k];if(f<6)for(int j=1;j<k;j++)z.hull(v[f*k+j]);
        mpfr_set_d(R.a,z.l,MPFR_RNDN);mpfr_set_d(R.b,z.r,MPFR_RNDN);
        mpfr_printf("  %-6s [%.17RDg, %.17RUg]\n",names[f],R.a,R.b);
    }
}
// Forward interval differentiation. On the symmetric hull the implicit
// low root is smooth, since 2-(2+m)/b is strictly negative there.
struct Jet {
    I v;
    Vector d{};
    Jet(double c=0):v(c){}
    explicit Jet(I x):v(x){}
};
Jet operator+(const Jet& x,const Jet& y){
    Jet z(x.v+y.v);
    for(int j=0;j<=6*k;j++)z.d[j]=x.d[j]+y.d[j];
    return z;
}
Jet operator-(const Jet& x,const Jet& y){
    Jet z(x.v-y.v);
    for(int j=0;j<=6*k;j++)z.d[j]=x.d[j]-y.d[j];
    return z;
}
Jet operator*(const Jet& x,const Jet& y){
    Jet z(x.v*y.v);
    for(int j=0;j<=6*k;j++)z.d[j]=x.d[j]*y.v+x.v*y.d[j];
    return z;
}
Jet ln(const Jet& x){
    Jet z(ln(x.v));
    for(int j=0;j<=6*k;j++)z.d[j]=x.d[j]/x.v;
    return z;
}
Jet ph(const Jet& x){return x*ln(x)-x+1;}
Jet h(const Jet& x){return (x-1)*(x-1)-2*ph(x);}
Jet low(const Jet& la,const Jet& m){
    Jet z(low(la.v,m.v));
    I den=2-(2+m.v)/z.v;
    require(den.r<0,"implicit denominator");
    I l=ln(z.v);
    for(int j=0;j<=6*k;j++)z.d[j]=(la.d[j]+l*m.d[j])/den;
    return z;
}
using Residual=array<Jet,N>;
Residual equations(const Vector& v){
    Residual x{},f{};
    for(int j=0;j<=6*k;j++){x[j].v=v[j];x[j].d[j]=1;}
    auto H=&x[HIGH*k],a=&x[SCALE*k],p=&x[MASS*k],la=&x[PRICE*k],
         m=&x[MULT*k],ep=&x[EPS*k];
    Jet V=x[6*k],B[3][3],L[3],p0=1;
    f[6*k]=V;
    for(int i=0;i<k;i++){
        L[i]=low(la[i],0);
        p0=p0-p[i];
        f[6*k]=f[6*k]-a[i]*(la[i]-(1-L[i])*(1-L[i]));
        for(int j=0;j<k;j++)if(i!=j)B[i][j]=low(la[j],m[i]);
    }
    for(int i=0;i<k;i++){
        Jet cost=a[i]*ph(H[i])-1,balance=p[i]*H[i]+p0*L[i]-1;
        Jet E=0,M=p0*L[i]*(H[i]-L[i]-m[i]),Z=ln(H[i]);
        for(int j=0;j<k;j++)if(i!=j){
            cost=cost+a[j]*ph(B[i][j]);
            balance=balance+p[j]*B[j][i];
            E=E+a[j]*(la[j]*B[i][j]-(1-L[j])*(1-L[j])-h(B[i][j]));
            M=M+p[j]*B[j][i]*(H[i]-B[j][i]+m[j]-m[i]);
        }
        f[6*i]=cost;
        f[6*i+1]=balance;
        f[6*i+2]=la[i]-H[i]+2*Z+ep[i];
        f[6*i+3]=m[i]*Z-H[i]+2-ep[i];
        f[6*i+4]=a[i]*(H[i]*ep[i]-L[i]*(2-L[i]))-E;
        f[6*i+5]=m[i]-2*Z+1-V+M-ep[i];
    }
    return f;
}

// Every pivot must exclude zero for the ENTIRE interval matrix.
// Solving J(X) delta = -F(center) encloses all point-matrix solutions.
using Matrix=array<array<I,N+1>,N>;
Vector solve(Matrix A,int n){
    for(int j=0;j<n;j++){
        int best=-1;double score=0;
        for(int i=j;i<n;i++)if(A[i][j].away()){
            double s=min(abs(A[i][j].l),abs(A[i][j].r));
            if(s>score){best=i;score=s;}
        }
        require(best>=0,"Jacobian pivot contains zero");
        swap(A[j],A[best]);
        for(int i=j+1;i<n;i++){
            I factor=A[i][j]/A[j][j];
            for(int t=j+1;t<=n;t++)A[i][t]=A[i][t]-factor*A[j][t];
        }
    }
    Vector z{};
    for(int i=n-1;i>=0;i--){
        I w=A[i][n];
        for(int j=i+1;j<n;j++)w=w-A[i][j]*z[j];
        z[i]=w/A[i][i];
    }
    return z;
}

Vector intervalNewton(const Vector& X,bool existence){
    int n=6*k+1;
    Vector c{};
    for(int j=0;j<n;j++){
        c[j]=X[j].mid();
        require(X[j].l<=c[j].l && c[j].r<=X[j].r,"center");
    }
    auto F=equations(c),J=equations(X);
    Matrix A{};
    for(int i=0;i<n;i++){
        for(int j=0;j<n;j++)A[i][j]=J[i].d[j];
        A[i][n]=-F[i].v;
    }
    Vector delta=solve(A,n),out=X;
    for(int j=0;j<n;j++){
        I image=c[j]+delta[j];
        if(existence)require(X[j].l<image.l && image.r<X[j].r,"no strict inclusion");
        out[j].meet(image);
    }
    return out;
}

// Strict decimal claims are tested as exact ratios. Integers <2^53
// are represented exactly and outward rounding works against the test.
void inside(I x,double lower,double upper,double den){
    require((I(lower)/den).r<x.l && x.r<(I(upper)/den).l,"claimed decimal interval");
}
void finalChecks(const Vector& v){
    // Confirm the root belongs to the initial coordinate ranges.
    Box initial;
    auto bounds=initial.symHull();
    for(int i=0;i<=6*k;i++)
        require(bounds[i].l<v[i].l && v[i].r<bounds[i].r,"outside initial box");
    for(int i=0;i<k;i++)require(v[SCALE*k+i].r<(I(1)/5).l,"scale range");
    inside(v[6*k],k==2?62816:91991,32283*k,100000);
    // All coordinates are now equal by uniqueness and permutation symmetry.
    I H=v[HIGH*k],a=v[SCALE*k],p=v[MASS*k],la=v[PRICE*k],m=v[MULT*k],V=v[6*k];
    I L=low(la,0),B=low(la,m),p0=1-k*p;
    require(p0.l>0&&L.l>0&&L.r<B.l&&B.r<1,"profile signs");
    require((k*a*philo(L)).r<1,"slack");
    I cost=a*(ph(H)+(k-1)*ph(B));
    I balance=p*H+(k-1)*p*B+p0*L;
    I direct=k*a*(p*h(H)+(k-1)*p*h(B)+p0*h(L));
    // These are consistency checks. Exact equalities follow from F=0.
    cost.meet(1);balance.meet(1);direct.meet(V);
    if(k==2){
        inside(H,157621137436.,157621137438.,10000000000.);
        inside(V,62816982421.,62816982422.,100000000000.);
    }else{
        inside(H,173985672277.,173985672278.,10000000000.);
        inside(V,91991795664.,91991795666.,100000000000.);
    }
}
int main(){
    printf("MPFR %s, GMP %s\n",mpfr_get_version(),gmp_version);
    for(k=2;k<=3;k++){
        nodes=leaves=lowTests=invTests=0;
        scan(Box(),0);
        require(leaves>0,"empty surviving set");
        printf("k=%d: %lld nodes, %lld surviving boxes, %lld low and %lld high endpoints checked\n",
               k,nodes,leaves,lowTests,invTests);
        show(terminal);fflush(stdout);
        // Keep the entire symmetric hull and a small explicit margin.
        Vector x=terminal;
        for(int j=0;j<=6*k;j++)x[j]=x[j]+I(-0x1p-17,0x1p-17);
        x=intervalNewton(x,true);
        for(int n=0;n<2;n++)x=intervalNewton(x,false);
        finalChecks(x);
        printf("PASS: %d by %d Jacobian regular, strict inclusion, unique symmetric root.\n",6*k+1,6*k+1);
        show(x);fflush(stdout);
    }
}
