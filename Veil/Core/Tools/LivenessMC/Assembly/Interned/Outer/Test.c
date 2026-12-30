#include "Branches.h"
#include <assert.h>
#include <stdio.h>

static void check(uint64_t tag, uint64_t total, uint64_t next, uint64_t i, uint64_t n) {
    LassoBranch actual = lasso_branches(tag, total, next, i, n);
    uint64_t sum;
    if (tag != LASSO_EMPTY) {
        assert(actual.code == tag && actual.total == total);
    } else if (__builtin_add_overflow(total, next, &sum)) {
        assert(actual.code == LASSO_COUNT_OVERFLOW && actual.total == total);
    } else {
        assert(actual.code == (i == n ? LASSO_EMPTY : i + 1) && actual.total == sum);
    }
}

int main(void) {
    const uint64_t big = UINT64_MAX;
    uint64_t samples[] = {0, 1, 2, big/2, big/2+1, big-1, big};
    for (unsigned i = 0; i < 7; ++i)
        for (unsigned j = 0; j < 7; ++j)
            for (unsigned tag = 0; tag <= 2; ++tag) {
                check(tag, samples[i], samples[j], 3, 3);
                check(tag, samples[i], samples[j], 3, 4);
                check(tag, samples[i], samples[j], big-1, big);
            }
    for (unsigned n = 0; n < 128; ++n) {
        LassoBranch b = lasso_branches(LASSO_EMPTY, 0, 0, 3, n+3);
        for (unsigned j = 0; j < n; ++j) {
            assert(b.code == j+4);
            check(LASSO_FOUND, b.total, big, b.code, n+3);
            check(LASSO_FALLBACK, b.total, big, b.code, n+3);
            b = lasso_branches(LASSO_EMPTY, b.total, j, b.code, n+3);
        }
        assert(b.code == LASSO_EMPTY && b.total == n*(n-1)/2);
    }
    puts("branch order, early exits, count boundaries and overflow passed");
}
