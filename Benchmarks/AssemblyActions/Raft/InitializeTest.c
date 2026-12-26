#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>

typedef uint64_t W;
typedef struct { W slots[8]; } Row;
extern void raft_init(Row *, size_t);
extern W raft_validate(const Row *, W, W);

void test_raft_init(size_t n) {
    Row *rows = malloc((n+3)*sizeof(Row));
    assert(n && rows);
    memset(rows, 0xff, (n+3)*sizeof(Row));
    raft_init(rows+1, n);
    for (size_t j = 0; j < 8; ++j) {
        assert(rows[0].slots[j] == UINT64_MAX && rows[n+2].slots[j] == UINT64_MAX);
        for (size_t i = 1; i < n+2; ++i)
            assert(rows[i].slots[j] == (j == 1));
    }
    assert(raft_validate(rows+2, n, rows[1].slots[2]) == 0);
    printf("%zu servers initialized and validated\n", n);
    free(rows);
}
