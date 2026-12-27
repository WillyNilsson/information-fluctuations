// Local support test. Use exactly the witness enclosures of the square branch.
#include "relaxed-root.hpp"

int main() {
    arithmetic_check();
    puts("d  quartic_gap_1e9  rare_gap_1e9  prior_separation_1e9");
    for (idx = 1; idx <= 71; ++idx) {
        k = idx;
        root();
        Root r(Hc, ec);
        I s = 2 + X, M = k * r.p, rho = 1 - M;
        require(X.l > 0 && rho.l > 0 && r.p.l > 0 && Hc.l > 12, "mass domain");
        require((2 - s / Hc).l > 0 && (s - 2 * r.u).l > 0 && (1 - r.L).l > 0,
                "simple branches");
        I fourth = rho - 3 * M / X;
        I rare = 1 / (2 - s / Hc) - (k - 1) * r.u / (s - 2 * r.u)
                 - rho * r.L / (r.p * (2 - 2 * r.L));
        I separation = rho / 2 - r.p;
        require((100 * fourth).l > 27, "strict quartic");
        require((2 * rare).l > 1, "rare maximum");
        require((100 * separation).l > 16, "prior separation");
        printf("%d", idx + 2);
        for (I t : {fourth, rare, separation}) printf(" %.0f", floor((t * 1000000000).l));
        puts("");
    }
    puts("PASS all local support signs, 3 <= d <= 73");
}
