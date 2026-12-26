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

static void check_enqueue(void) {
    const Word gen = UINT64_MAX - 2, stamp = UINT64_MAX - 1;
    Word a[] = {0, gen}, b[] = {0, gen}, c[] = {0, 0}, d[] = {0, gen};
    PathEdge row[] = {{a,0,1},{c,1,1},{a,0,1},{b,1,1},{c,0,0},{d,0,0},{d,0,0}};
    PathSlot q[6] = {0};
    assert(lasso_enqueue(NULL, 0, q, NULL, gen, stamp) == q);
    PathSlot *next = lasso_enqueue(row, 3, q, NULL, gen, stamp);
    assert(next == q + 2 && q[0].target == a && q[1].target == a);
    assert(!q[0].parent && !q[1].parent && a[0] == stamp && !c[0]);
    next = lasso_enqueue(row, 7, next, q, gen, stamp);
    assert(next == q + 4 && q[2].target == b && q[3].target == d);
    assert(q[2].parent == q && q[3].parent == q && b[0] == stamp && d[0] == stamp);
    assert(lasso_enqueue(row, 7, next, q + 1, gen, stamp) == next);
    assert(!q[4].target && !q[4].parent && !c[0]);
    next = lasso_enqueue(row + 5, 2, next, q + 3, gen, 0);
    assert(next == q + 5 && q[4].target == d && q[4].parent == q + 3 && !d[0]);
    assert(!q[5].target && !q[5].parent);
    Word *out[5] = {0};
    assert(lasso_restore(NULL, out + 4) == out + 4);
    assert(lasso_restore(q + 4, out + 4) == out + 1);
    assert(!out[0] && out[1] == a && out[2] == d && out[3] == d && !out[4]);
}

int main(void) {
    check_enqueue();
    check_pick();
    puts("Lasso witness path tests passed");
    return 0;
}
