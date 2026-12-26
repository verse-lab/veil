#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t term, value; } Entry;

extern uint64_t raft_append(Entry *log, size_t length, uint64_t role,
                            uint64_t term, uint64_t count, uint64_t limit);

int main(int argc, char **argv) {
    assert(argc == 2);
    size_t n = strtoull(argv[1], NULL, 10);
    assert(n > 0 && n < SIZE_MAX / sizeof(Entry));
    Entry *log = calloc(n+1, sizeof(Entry)), *expected = calloc(n+1, sizeof(Entry));
    assert(log && expected);
    for (size_t j = 0; j < n; ++j)
        log[j] = (Entry){j%3, j};
    size_t checks = 0;
    uint64_t counts[] = {0, 1, n, INT64_MAX-1, INT64_MAX};
    for (size_t len = 0; len <= n; ++len)
    for (uint64_t role = 0; role < 3; ++role)
    for (size_t choice = 0; choice < sizeof(counts)/sizeof(*counts); ++choice) {
        uint64_t count = counts[choice], limit = choice >= 3 ? INT64_MAX : n;
        uint64_t term = len%3, enabled = role == 2 && count < limit;
        memcpy(expected, log, (n+1)*sizeof(Entry));
        if (enabled)
            expected[len] = (Entry){term, count};
        uint64_t result = raft_append(log, len, role, term, count, limit);
        assert(result == (enabled ? count+1 : 0));
        assert(memcmp(expected, log, (n+1)*sizeof(Entry)) == 0);
        ++checks;
    }
    printf("%zu log entries, %zu client transitions\n", n, checks);
    free(log);
    free(expected);
}
