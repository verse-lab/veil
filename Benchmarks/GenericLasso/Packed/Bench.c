/* Time the linked assembly search and reuse an initially zeroed arena.
 * Keep argument checks, allocation and output outside the timed interval. */
#define main standalone_main
#include "../../../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Runner.c"
#undef main
#include <time.h>

static uint64_t positive(const char *s) {
    char *end;
    errno = 0;
    uintmax_t value = strtoumax(s, &end, 10);
    if (*s < '0' || *s > '9' || *end || errno || !value || value >= (UINT64_C(1) << 63))
        fail("expected a positive decimal batch size below 2^63");
    return value;
}

static uint64_t nanos(void) {
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now))
        fail("clock_gettime failed");
    return (uint64_t) now.tv_sec * 1000000000 + (uint64_t) now.tv_nsec;
}

#include "Reuse.h"

int main(int argc, char **argv) {
    if (argc < 4)
        fail("usage: Bench ROUNDS CHECKS MAX_BYTE_OFFSET [ROOT ...]");
    uint64_t rounds = positive(argv[1]), checks = positive(argv[2]);
    size_t slots = offset(argv[3]) / 8;
    size_t count = (size_t)argc - 4;
    if (count >= (1u << INDEX_BITS))
        fail("too many initial keys");
    size_t bytes = (slots + 1 + 1 + count + slots + 1 + count) * sizeof(uint64_t);
    uint64_t *marks = mmap(NULL, bytes, PROT_READ | PROT_WRITE,
                           MAP_ANONYMOUS | MAP_PRIVATE | MAP_NORESERVE, -1, 0);
    if (marks == MAP_FAILED)
        fail("mmap failed");
    uint64_t *boundary = marks + slots + 2 + count;
    uint64_t *roots = boundary + slots + 1;
    for (size_t i = 0; i < count; ++i) {
        roots[i] = offset(argv[4 + i]);
        if (!roots[i] || roots[i] / 8 > slots)
            fail("root out of bounds");
    }

    /* Run the complete search once as a consistency check. Every measured
     * call receives the same initial keys, empty queue and zeroed markers. */
    Result first = lace(UINT64_MAX, boundary, marks, roots, count);
    size_t used = clear_used(boundary, marks);
    if (!first.code || used > slots || (first.code == 1
        ? !first.bad || first.bad % 8 || first.bad / 8 > slots
        : first.bad || first.code - 2 != used))
        fail("invalid result or discovery count");
    printf("{\"code\":%" PRIu64 ",\"bad\":%" PRIu64 ",\"discoveries\":%zu,\"ns\":[",
           first.code, first.bad, used);
    for (uint64_t round = 0; round <= rounds; ++round) {
        uint64_t n = round ? checks : 1 + checks / 4;
        uint64_t start = nanos();
        for (uint64_t i = 0; i < n; ++i) {
            Result r = lace(UINT64_MAX, boundary, marks, roots, count);
            size_t touched = clear_used(boundary, marks);
            if (r.code != first.code || r.bad != first.bad || touched != used)
                fail("inconsistent result after arena reset");
        }
        uint64_t elapsed = nanos() - start;
        if (round)
            printf("%s%" PRIu64, round == 1 ? "" : ",", elapsed);
    }
    puts("]}");
    munmap(marks, bytes);
    return fflush(stdout) || ferror(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
