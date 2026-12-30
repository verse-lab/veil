#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>

typedef uint64_t W;
typedef struct { W role, term, unused[6]; } Row;
extern W raft_validate(const Row *, W);

static W reference(const Row *rows, size_t n, W decrease) {
    for (size_t i = 0; i < n; ++i)
        if (rows[i].term >= 3) return 2;
    for (size_t i = 0; i < n; ++i) {
        if (rows[i].role != 2) continue;
        for (size_t j = 0; j < i; ++j)
            if (rows[j].role == 2 && rows[j].term == rows[i].term) return 1;
    }
    return decrease;
}

void test_raft_validate(size_t n) {
    Row *snapshot = calloc(n+1, sizeof(Row));
    assert(n && snapshot);
    Row *rows = snapshot+1;
    W seed = 7;
    for (size_t k = 0; k < 8000; ++k) {
        for (size_t i = 0; i < n; ++i) {
            seed = seed * 6364136223846793005ul + 1;
            rows[i].term = (seed >> 10) % 3;
            rows[i].role = (seed >> 40) % (k % 7 ? 3 : 2);
        }
        if (k % 5 == 0) rows[n-1].term = k % 10 == 0 ? 3 : UINT64_MAX;
        snapshot[0].unused[0] = k%2;
        assert(raft_validate(snapshot, n) == reference(rows, n, k%2));
    }
    printf("%zu servers, 8000 property scans\n", n);
    free(snapshot);
}
