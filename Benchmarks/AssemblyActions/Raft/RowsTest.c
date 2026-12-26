#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint64_t role, term, vote, sent, grants, voter_log, commit, replication;
} Row;

extern uint64_t raft_local(uint64_t *history, Row *rows, uint64_t i, uint64_t timeout);

int main(int argc, char **argv) {
    assert(argc == 2);
    size_t n = strtoull(argv[1], NULL, 10);
    assert(n > 0 && n <= SIZE_MAX / sizeof(Row));
    Row *rows = calloc(n, sizeof(Row)), *expected = calloc(n, sizeof(Row));
    assert(rows && expected);
    for (size_t j = 0; j < n; ++j)
        rows[j] = (Row){j%3, j%3, 1, j%2, 1, 1, 1, 1};
    size_t checks = 0;
    for (size_t i = 0; i < n; ++i)
    for (uint64_t role = 0; role < 3; ++role)
    for (uint64_t term = 0; term < 3; ++term)
    for (uint64_t timeout = 0; timeout < 2; ++timeout) {
        uint64_t history = 0, enabled = !timeout || role != 2;
        rows[i] = (Row){role, term, 1, i%2, 1, 1, 1, 1};
        memcpy(expected, rows, n * sizeof(Row));
        if (enabled)
            expected[i] = timeout ? (Row){1, term+1, 0, 0, 0, 0, 1, 1}
                                  : (Row){0, term, 1, 0, 0, 0, 0, 0};
        uint64_t result = raft_local(&history, rows, i, timeout);
        assert(result == enabled && history == enabled);
        assert(memcmp(expected, rows, n * sizeof(Row)) == 0);
        ++checks;
    }
    printf("%zu servers, %zu local transitions\n", n, checks);
    free(rows);
    free(expected);
}
