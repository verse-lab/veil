#include "Path.h"
#include <assert.h>
#include <stdio.h>

static void check_pick(void) {
    PathEdge row[] = {{0, 0, 0}, {0, 1, 0}, {0, 1, 2}, {0, 0, UINT64_C(1) << 63}};
    assert(!lasso_pick(NULL, 0, -1, -1));
    for (Word n = 0; n <= 4; ++n) {
        for (Word i = 0; i < 128; ++i) {
            Word mask = UINT64_C(1) << (i % 64), lo = i < 64 ? mask : 0, hi = i < 64 ? 0 : mask;
            Word j = 0;
            while (j < n && !(row[j].low & lo) && !(row[j].high & hi)) ++j;
            assert(lasso_pick(row, n, lo, hi) == n - j);
        }
    }
    assert(lasso_pick(row, 4, -1, -1) == 3);
    assert(!lasso_pick(row, 4, 0, 0));
}

int main(void) {
    check_pick();
    puts("Lasso witness path tests passed");
    return 0;
}
