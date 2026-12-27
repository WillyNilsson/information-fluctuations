// Directed nondegeneracy test for the analytic channel branch.
#include "relaxed-root.hpp"
int main(){
    arithmetic_check();
    puts("d  H_lower_1e6  K_lower_1e6 det_radial_lower_1e6 det_contrast_lower_1e6");
    for(idx=1;idx<=422;idx++){
        k=idx;
        root();
        Root r(Hc,ec);
        I Z=ln(Hc),s=2+X,V=(r.la+2-2*r.u)/s;
        I a=1/(2-s/Hc),h=r.u/(s-2*r.u),j=r.L/(2-2*r.L);
        I cH=phi(Hc,Z)-phi(r.u,-V), ratio=Hc+r.u-s;
        I M=k*r.p;
        I H=a*sq(Z)-(k-1)*h*sq(V);
        I K=a-(k-1)*h-(1-M)*j/r.p;
        I B1=a*Z+(k-1)*h*V-r.C*(1-r.L)/r.w;
        I B2=a*Z-h*V-cH/ratio;
        I rad=H*K-sq(B1),ctr=H*K-sq(B2);
        I unit=1000000;
        printf("%d %.0f %.0f %.0f %.0f\n",idx+2,
            floor((unit*H).l),floor((unit*K).l),
            floor((unit*rad).l),floor((unit*ctr).l));
        require(ratio.l>0 && H.l>0 && K.l>0 && rad.l>0 && ctr.l>0,"nondegenerate");
    }
    puts("PASS both blocks at all 422 relaxed witnesses.");
    return 0;
}
