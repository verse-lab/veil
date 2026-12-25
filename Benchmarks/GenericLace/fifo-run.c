/* Exercise a linked ToggleRotate routine against an independent FIFO search.
 * The reference calculates actions on unpacked state numbers as it visits them. */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

enum { N = 16, MAX_ROOTS = 3 * N + 1 };

uint64_t lace(uint64_t fuel, uint64_t *boundary, uint64_t *marks,
              const uint64_t *roots, uint64_t count);

typedef struct {
    uint64_t left, queue[MAX_ROOTS + N], marks[2 * N], roots[MAX_ROOTS], right;
} Arena;

static uint64_t key(unsigned state) {
    return 128 + 8 * state;
}

static uint64_t reference(Arena *a, uint64_t fuel, unsigned count) {
    /* Keep first occurrences, then reverse the representatives, as in Lace. */
    unsigned first[N], unique = 0;
    for (unsigned i = 0; i < count; ++i) {
        unsigned s = (a->roots[i] - 128) / 8;
        if (!a->marks[N + s]) {
            first[unique++] = s;
            a->marks[N + s] = 1;
        }
    }
    unsigned start = MAX_ROOTS - unique;
    unsigned head = start, tail = start;
    while (unique > 0)
        a->queue[tail++] = key(first[--unique]);
    while (fuel > 0) {
        if (head == tail)
            return tail - start + 2;
        --fuel;
        unsigned s = (a->queue[head++] - 128) / 8;
        if (FAULT && s % 4 == 3)
            return 1;
        unsigned children[] = {s ^ 1, (2 * s) % N + s / 8};
        for (unsigned i = 0; i < 2; ++i) {
            unsigned child = children[i];
            if (!a->marks[N + child]) {
                a->marks[N + child] = 1;
                a->queue[tail++] = key(child);
            }
        }
    }
    return 0;
}

static const char *name = FAULT ? "fault" : "safe";
static unsigned runs;

static int check(const uint64_t *roots, unsigned count) {
    for (unsigned i = 0; i <= N + 2; ++i) {
        uint64_t fuel = i == N + 2 ? UINT64_MAX : i;
        Arena a, expected;
        /* Compare all scratch slots, the read-only input and surrounding guards. */
        memset(&a, 0xa5, sizeof a);
        memset(a.queue + MAX_ROOTS - count, 0, (count + N) * sizeof *a.queue);
        memset(a.marks + N, 0, N * sizeof *a.marks);
        memcpy(a.roots, roots, count * sizeof *a.roots);
        memcpy(&expected, &a, sizeof a);
        uint64_t result = lace(fuel, a.queue + MAX_ROOTS, a.marks,
                               count ? a.roots : NULL, count);
        uint64_t want = reference(&expected, fuel, count);
        if (result != want || memcmp(&a, &expected, sizeof a) != 0) {
            fprintf(stderr, "%s roots=[", name);
            for (unsigned j = 0; j < count; ++j)
                fprintf(stderr, "%s%" PRIu64, j ? "," : "", roots[j]);
            fprintf(stderr, "] fuel=%" PRIu64 " got=%" PRIu64 " expected=%" PRIu64 "%s\n",
                    fuel, result, want,
                    memcmp(&a, &expected, sizeof a) ? " arena mismatch" : "");
            return 1;
        }
        ++runs;
    }
    return 0;
}

int main(void) {
    uint64_t roots[MAX_ROOTS];
    /* Every ordered list up to length three, including repeats and no roots. */
    for (unsigned count = 0, lists = 1; count <= 3; ++count, lists *= N) {
        for (unsigned code = 0; code < lists; ++code) {
            unsigned rest = code;
            for (unsigned i = 0; i < count; ++i, rest /= N)
                roots[i] = key(rest % N);
            if (check(roots, count))
                return 1;
        }
    }
    /* The Veil example enumerates the same state at both ends. */
    unsigned count = 0;
    for (int a = 1; a >= 0; --a)
        for (int b = 1; b >= 0; --b)
            roots[count++] = key((a ^ b) + 2 * (!a && b));
    if (check(roots, count))
        return 1;
    /* More input entries than possible distinct states. Exercise all duplicates,
     * repeated groups and repeated traversals of the full domain. */
    for (unsigned pattern = 0; pattern < 3; ++pattern) {
        for (unsigned i = 0; i < MAX_ROOTS; ++i)
            roots[i] = key(pattern == 0 ? 0 : (pattern == 1 ? i / 3 : i) % N);
        if (check(roots, MAX_ROOTS))
            return 1;
    }
    printf("%s passed %u result, FIFO, input and marker checks\n", name, runs);
    return 0;
}
