#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t dest, source, term, index, last; } Key;

extern uint64_t raft_vote(uint64_t role, Key *header, uint64_t dest,
                          const Key *dictionary, size_t count);

int main(int argc, char **argv) {
    assert(argc == 2);
    size_t n = strtoull(argv[1], NULL, 10);
    assert(n > 0 && n <= SIZE_MAX / sizeof(Key));
    Key *keys = calloc(n, sizeof(Key)), *copy = calloc(n, sizeof(Key));
    assert(keys && copy);
    for (size_t j = 0; j < n; ++j)
        keys[j] = (Key){j%3, j%5, j%2, j, j%3};
    memcpy(copy, keys, n * sizeof(Key));
    size_t checks = 0;
    for (uint64_t role = 0; role < 3; ++role)
    for (size_t j = 0; j < n; ++j)
    for (size_t field = 0; field <= 5; ++field) {
        Key wanted = keys[j];
        if (field < 5) {
            uint64_t words[5];
            memcpy(words, &wanted, sizeof(words));
            words[field] ^= UINT64_C(1) << 40;
            memcpy(&wanted, words, sizeof(wanted));
        }
        Key header = wanted;
        header.dest = UINT64_MAX;
        Key expected = role == 1 ? wanted : header;
        uint64_t result = raft_vote(role, &header, wanted.dest, keys, n);
        assert(result == (role != 1 ? 0 : field == 5 ? 2 : 1));
        assert(memcmp(&expected, &header, sizeof(header)) == 0);
        ++checks;
    }
    Key empty = {0};
    assert(raft_vote(1, &empty, 0, keys, 0) == 1);
    assert(memcmp(copy, keys, n * sizeof(Key)) == 0);
    printf("%zu active requests, %zu sends\n", n, checks+1);
    free(keys);
    free(copy);
}
