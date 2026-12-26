/* Independent integer interpretation of the 27-bit model. No stored rows. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

enum { N = 100000000 };
extern uint64_t probe(uint64_t key, uint64_t cursor);

static uint64_t key(uint64_t x) {
    return 8 * (x + 1);
}

static void check(uint64_t x, unsigned cursor, uint64_t expected) {
    uint64_t actual = probe(key(x), cursor);
    if (actual != expected) {
        fprintf(stderr, "state %" PRIu64 " cursor %u returned %" PRIu64 ", expected %" PRIu64 "\n",
                x, cursor, actual, expected);
        exit(1);
    }
}

int main(void) {
    unsigned rotations = 0;
    for (unsigned x = 0; x < N; ++x) {
        unsigned toggle = x % 2 ? x - 1 : x + 1;
        unsigned rotate = (2 * x) % (1u << 27) + x / (1u << 26);
        check(x, 0, key(toggle));
        check(x, 1, rotate < N ? key(rotate) : 0);
        check(x, 2, 0);
        rotations += rotate < N;
    }
    for (unsigned x = N; x < (1u << 27); ++x)
        check(x, 0, 1);
    printf("Checked all rows, %u enabled transitions\n", N + rotations);
    return 0;
}
