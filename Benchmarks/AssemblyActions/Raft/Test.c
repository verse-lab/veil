#include "Intern.h"
#include <stdio.h>
#include <string.h>
#include <assert.h>
#include <stdlib.h>

extern void test_raft_local(size_t);
extern void test_raft_packets(size_t);
extern void test_raft_append(size_t);
extern void test_raft_elect(size_t);
extern void test_raft_vote(size_t);
extern void test_raft_replicate(size_t);
extern void test_raft_commit(size_t);
extern void test_raft_receive(size_t);
extern void test_raft_validate(size_t);
extern void test_raft_init(size_t);
extern void test_raft_gather(size_t);
extern void test_raft_history(size_t);
extern void test_raft_cursor(size_t);

typedef uint64_t W;
typedef struct { const W *start; W words; } Slice;
typedef struct { W insert, suffix; } Result;
extern Result raft_history(const W *, W, const Slice *, W);
extern void raft_init(W *dst, W n);
extern W raft_local(W *history, W *rows, W i, W timeout);
extern W raft_validate(const W *snapshot, W n);
extern void raft_gather(const Slice *src, W count, LaceSnapshot *dst);

// Run every Restart and Timeout from the actual initial state. All logs
// are empty here, so allLogs becomes the singleton containing the empty log.
static void local_successors(size_t n) {
    const size_t words = (n+1)*8;
    LaceSnapshot **heads = calloc(4096, sizeof(*heads));
    LaceSnapshot **keys = calloc(n+3, sizeof(*keys));
    LaceTable table = {heads,4095*8,keys,8,(n+3)*8};
    LaceSnapshot *initial = calloc(1,sizeof(*initial)+words*8);
    W *rows = malloc(n*64);
    assert(initial && rows && keys && heads);
    initial->bytes = words*8;
    raft_init(initial->data,n);
    assert(lace_intern(&table,initial) == 8);
    Result union_step = raft_history(NULL,0,NULL,0);
    assert(union_step.insert == 1 && !union_step.suffix);
    for (W timeout = 0; timeout < 2; ++timeout) {
        for (size_t i = 0; i < n; ++i) {
            W history = 0, empty = 0;
            memcpy(rows, initial->data+8, n*64);
            assert(raft_local(&history, rows, i, timeout) == 1 && history == 1);
            Slice slices[] = {{initial->data,5}, {&union_step.insert,1}, {initial->data+6,2},
                {rows,n*8}, {&empty,1}};
            LaceSnapshot *out = calloc(1,sizeof(*out)+(words+1)*8);
            assert(out);
            raft_gather(slices,5,out);
            assert(out->bytes == (words+1)*8 && out->data[5] == 1 && !out->data[words]);
            assert(raft_validate(out->data,n) == 0);
            W key = lace_intern(&table,out);
            assert(key == (timeout ? (3+i)*8 : 16));
            if (keys[key/8] != out) free(out);
        }
    }
    assert(table.next_key == table.end_key);
    for (size_t i = 1; i < n+3; ++i) free(keys[i]);
    free(rows);
    free(keys);
    free(heads);
    printf("%zu local actions, %zu distinct successor snapshots\n", n*2, n+1);
}

extern int raft_run(int, char **);
int main(int argc, char **argv) {
    if (argc != 2) return raft_run(argc,argv);
    assert(argc == 2);
    size_t n = strtoull(argv[1], NULL, 10);
    test_raft_local(n);
    test_raft_packets(n);
    test_raft_append(n);
    test_raft_elect(n);
    test_raft_vote(n);
    test_raft_replicate(n);
    test_raft_commit(n);
    test_raft_receive(n);
    test_raft_validate(n);
    test_raft_init(n);
    test_raft_gather(n);
    test_raft_history(n);
    test_raft_cursor(n);
    local_successors(n);
}
