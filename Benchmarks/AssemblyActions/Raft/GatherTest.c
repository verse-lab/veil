#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>

typedef uint64_t W;
typedef struct { const W *start; W words; } Slice;
typedef struct { W bytes, link, key, data[]; } Candidate;
extern void raft_gather(const Slice *, W, Candidate *);

void test_raft_gather(size_t n) {
    W *words = malloc(n*sizeof(W));
    Slice *parts = malloc(n*sizeof(Slice));
    Candidate *out = malloc(sizeof(*out)+(n*8+1)*sizeof(W));
    assert(n && words && parts && out);
    for (size_t i = 0; i < n; ++i) words[i] = i*i + 1;
    for (size_t i = 0; i < n; ++i) {
        size_t j = (17*i) % n, k = (13*i) % 9;
        parts[i] = (Slice){words+j, k <= n-j ? k : n-j};
    }
    out->link = 55;
    out->key = 91;
    for (size_t m = 0; m <= n; ++m) {
        size_t total = 0;
        for (size_t i = 0; i < m; ++i) total += parts[i].words;
        out->data[total] = UINT64_MAX;
        raft_gather(parts, m, out);
        assert(out->bytes == total*8 && out->link == 55 && out->key == 91);
        assert(out->data[total] == UINT64_MAX);
        size_t next = 0;
        for (size_t i = 0; i < m; ++i)
            for (size_t j = 0; j < parts[i].words; ++j)
                assert(out->data[next++] == parts[i].start[j]);
    }
    printf("%zu materialized records\n", n+1);
    free(out);
    free(parts);
    free(words);
}
