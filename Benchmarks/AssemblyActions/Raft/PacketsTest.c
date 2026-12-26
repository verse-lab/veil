#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t key, value; } Entry;

extern Entry *raft_packets(const Entry *src, size_t count, Entry *dst, uint64_t duplicate);

int main(int argc, char **argv) {
    assert(argc == 2);
    size_t n = strtoull(argv[1], NULL, 10);
    assert(n > 0 && n <= SIZE_MAX / sizeof(Entry));
    Entry *src = calloc(n, sizeof(Entry)), *dst = calloc(n, sizeof(Entry));
    Entry *expected = calloc(n, sizeof(Entry)), *copy = calloc(n, sizeof(Entry));
    assert(src && dst && expected && copy);
    for (size_t i = 0; i < n; ++i)
        src[i] = (Entry){i, i%4 == 3 ? UINT64_MAX : i%4};
    memcpy(copy, src, n * sizeof(Entry));
    for (size_t count = 0; count <= n; ++count)
    for (uint64_t dup = 0; dup < 2; ++dup) {
        size_t used = 0;
        memset(dst, 0xA5, n * sizeof(Entry));
        memset(expected, 0xA5, n * sizeof(Entry));
        for (size_t j = 0; j < count; ++j) {
            uint64_t v = src[j].value;
            if (dup ? v == 1 : v > 0)
                expected[used++] = (Entry){src[j].key, dup ? 2 : v-1};
        }
        Entry *end = raft_packets(src, count, dst, dup);
        assert(end == dst + used);
        assert(memcmp(expected, dst, n * sizeof(Entry)) == 0);
        assert(memcmp(copy, src, n * sizeof(Entry)) == 0);
    }
    printf("%zu packet slots, %zu enumerations\n", n, 2 * (n + 1));
    free(src);
    free(dst);
    free(expected);
    free(copy);
}
