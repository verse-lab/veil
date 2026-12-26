#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t dest, source, term, index, commit; } Key;

extern uint64_t raft_replicate(uint64_t role, Key *header, uint64_t dest,
                               const Key *dictionary, size_t count, uint64_t next);

int main(int argc, char **argv) {
    assert(argc == 2);
    size_t n = strtoull(argv[1], NULL, 10);
    assert(n > 0 && n < INT64_MAX - 2 && n <= SIZE_MAX / sizeof(Key));
    Key *keys = calloc(n, sizeof(Key));
    assert(keys);
    for (size_t j = 0; j < n; ++j)
        keys[j] = (Key){1, 0, 2, j, j};
    size_t checks = 0;
    for (uint64_t role = 0; role < 3; ++role)
    for (uint64_t dest = 0; dest < 2; ++dest)
    for (uint64_t next = 0; next <= n+2; ++next)
    for (uint64_t size = 0; size <= 1; ++size)
    for (uint64_t branch = 0; branch < 3; ++branch) {
        size_t len = size ? n : 0;
        uint64_t prev = next == 0 ? 0 : next-1;
        uint64_t last = next < len ? next : len;
        uint64_t commit = branch == 0 ? 0 : branch == 1 ? prev : n+2;
        Key header = {UINT64_MAX, 0, 2, len, commit};
        Key expected = header;
        uint64_t status = 0;
        if (role == 2 && dest != 0) {
            if (prev > len)
                status = 3;
            else {
                expected = (Key){dest, 0, 2, prev, last < commit ? last : commit};
                status = prev < n && expected.commit == prev ? 2 : 1;
            }
        }
        uint64_t actual = raft_replicate(role, &header, dest, keys, n, next);
        assert(actual == status && memcmp(&header, &expected, sizeof(header)) == 0);
        ++checks;
    }
    printf("%zu active requests, %zu replication attempts\n", n, checks);
    free(keys);
}
