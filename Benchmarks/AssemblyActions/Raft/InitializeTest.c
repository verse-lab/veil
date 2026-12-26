#include "Intern.h"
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
    // A single bucket forces a collision when one server changes.
    LaceSnapshot *heads[1] = {NULL}, *keys[3] = {NULL};
    LaceTable table = {heads,0,keys,8,24};
    const size_t bytes = (n+1)*sizeof(Row);
    LaceSnapshot *a = calloc(1,sizeof(*a)+bytes), *b = calloc(1,sizeof(*b)+bytes);
    assert(a && b);
    a->bytes = b->bytes = bytes;
    raft_init((Row *)a->data, n);
    raft_init((Row *)b->data, n);
    assert(lace_intern(&table,a) == 8 && keys[1] == a);
    assert(lace_intern(&table,b) == 8 && keys[1] == a);
    b->data[n*8+1] = 2;
    assert(lace_intern(&table,b) == 16 && keys[2] == b);
    free(a);
    free(b);
    printf("%zu servers initialized, validated and interned\n", n);
    free(rows);
}
