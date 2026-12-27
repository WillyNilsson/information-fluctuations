// Report native intervals solely for comparison against the independent roots.
#include "relaxed-root.hpp"

int main() {
    arithmetic_check();
    for (idx = 1; idx <= 423; ++idx) {
        k = idx;
        root();
        Root r(Hc, ec);
        I s = r.m + 2;
        I v = (r.la + 2 - 2 * r.u) / s;
        I w = (r.la + 2 - 2 * r.L) / 2;
        printf("%d", idx);
        for (I t : {Hc, s, r.la, v, w})
            printf(" %a %a", t.l, t.r);
        printf("\n");
    }
}
