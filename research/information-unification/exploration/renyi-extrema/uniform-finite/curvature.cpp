// Enclosures for the first curvature coefficient of the relaxed branch.
// Hold the interval root from the proof of that branch fixed throughout.
#include "relaxed-root.hpp"
int main(){
    arithmetic_check();
    puts("d  E_lower_1e9 E_upper_1e9 Gamma_lower_1e9 Gamma_upper_1e9 penalty_lower_1e9");
    for(idx=1;idx<=422;idx++){
        k=idx;
        root();
        Root r(Hc,ec);
        I M=k*r.p,rho=1-M,a=1/r.C,logL=(2*r.L-2-r.la)/2;
        I S=1-k*a*phi(r.L,logL),A=k*a*(1-r.L);
        I Gamma=2*rho*(S*S/3-A*S+X*rho*sq(A)/(4*M));
        I G=(sq(S)*(rho-M/X)-rho*S*k*a*sq(logL)*r.L/(1-r.L))/9;
        require(r.L.l>=0 && r.L.r<1 && S.l>0 && rho.l>0,"domain");
        require(Gamma.l>0 && G.l>0,"curvature or skew");
        I u=(b+2)*1000000000,v=Gamma*1000000000,h=G*1000000000;
        printf("%d %.0f %.0f %.0f %.0f %.0f\n",idx+2,floor(u.l),ceil(u.r),floor(v.l),ceil(v.r),floor(h.l));
    }
    puts("PASS curvature and unequal-split penalty for 1 <= k <= 422");
    return 0;
}
