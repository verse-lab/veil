/* Exercise a linked ToggleRotate routine against an independent FIFO search.
 * The reference calculates actions on unpacked state numbers as it visits them. */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

enum { N = 16, MAX_ROOTS = 3 * N + 1, INDEX_BITS = 24 };

typedef struct { uint64_t code, bad; } Result;

Result lace(uint64_t fuel, uint64_t *boundary, uint64_t *marks,
            const uint64_t *roots, uint64_t count);

typedef struct {
    uint64_t left, queue[MAX_ROOTS + N], marks[2 * N], roots[MAX_ROOTS], right;
} Arena;

/* The independent reference copies a full path on each first discovery.
 * These paths are used only by the test and never passed to lace. */
typedef struct {
    unsigned root, depth, success[N];
    uint64_t keys[N];
} Path;

static uint64_t key(unsigned state) {
    return 128 + 8 * state;
}

static Result reference(Arena *a, uint64_t fuel, unsigned count, Path *failure) {
    /* Keep first occurrences, then reverse the representatives, as in Lace. */
    Path paths[N];
    unsigned first[N], unique = 0;
    for (unsigned i = 0; i < count; ++i) {
        unsigned s = (a->roots[i] - 128) / 8;
        if (!a->marks[N + s]) {
            first[unique++] = s;
            a->marks[N + s] = count - i;
            paths[s] = (Path){ .root = i, .keys = {key(s)} };
        }
    }
    unsigned start = MAX_ROOTS - unique;
    unsigned head = start, tail = start;
    while (unique > 0)
        a->queue[tail++] = key(first[--unique]);
    while (fuel > 0) {
        if (head == tail)
            return (Result){tail - start + 2, 0};
        --fuel;
        unsigned s = (a->queue[head++] - 128) / 8;
        if (FAULT && s % 4 == 3) {
            *failure = paths[s];
            return (Result){1, key(s)};
        }
        unsigned children[] = {s ^ 1, (2 * s) % N + s / 8};
        for (unsigned i = 0; i < 2; ++i) {
            unsigned child = children[i];
            if (!a->marks[N + child]) {
                a->marks[N + child] = (key(s) << INDEX_BITS) | i;
                paths[child] = paths[s];
                paths[child].success[paths[child].depth] = i;
                paths[child].keys[++paths[child].depth] = key(child);
                a->queue[tail++] = key(child);
            }
        }
    }
    return (Result){0, 0};
}

/* Walk the returned records backwards and compare each position with the
 * reference path. A wrong parent, premature root or cycle fails the check. */
static int matches_path(const Arena *a, unsigned count, uint64_t k, const Path *p) {
    for (unsigned d = p->depth; ; --d) {
        if (k != p->keys[d])
            return 0;
        uint64_t word = a->marks[k / 8];
        uint64_t parent = word >> INDEX_BITS;
        uint64_t index = word & ((1u << INDEX_BITS) - 1);
        if (d == 0)
            return parent == 0 && index > 0 && index <= count &&
                   count - index == p->root && a->roots[p->root] == k;
        if (parent == 0 || index != p->success[d - 1])
            return 0;
        k = parent;
    }
}

static const char *name = FAULT ? "fault" : "safe";
static unsigned runs, traces, longest;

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
        Result result = lace(fuel, a.queue + MAX_ROOTS, a.marks, count ? a.roots : NULL, count);
        Path path;
        Result want = reference(&expected, fuel, count, &path);
        int wrong_path = want.code == 1 && !matches_path(&a, count, result.bad, &path);
        int wrong_arena = memcmp(&a, &expected, sizeof a);
        if (result.code != want.code || result.bad != want.bad || wrong_path || wrong_arena) {
            fprintf(stderr, "%s roots=[", name);
            for (unsigned j = 0; j < count; ++j)
                fprintf(stderr, "%s%" PRIu64, j ? "," : "", roots[j]);
            fprintf(stderr, "] fuel=%" PRIu64 " got=(%" PRIu64 ",%" PRIu64 ")"
                    " expected=(%" PRIu64 ",%" PRIu64 ")%s%s\n",
                    fuel, result.code, result.bad, want.code, want.bad,
                    wrong_path ? " path mismatch" : "", wrong_arena ? " arena mismatch" : "");
            return 1;
        }
        if (want.code == 1) {
            ++traces;
            if (path.depth > longest)
                longest = path.depth;
        }
        ++runs;
    }
    return 0;
}

/* Feed the raw two-word return and marker array to the Lean decoder.
 * This mode makes just one call and never runs the reference checker. */
static void dump_deep(void) {
    Arena a = {0};
    uint64_t roots[] = {key(0), key(0)};
    Result r = lace(4, a.queue + MAX_ROOTS, a.marks, roots, 2);
    printf("%" PRIu64 " %" PRIu64, r.code, r.bad);
    for (unsigned i = 0; i < N; ++i)
        printf(" %" PRIu64, a.marks[N + i]);
    putchar('\n');
}

int main(int argc, char **argv) {
    if (FAULT && argc == 2 && strcmp(argv[1], "--deep") == 0) {
        dump_deep();
        return 0;
    }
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
    /* With root 128 the path is 128 -> 136 -> 144 -> 152. */
    if (FAULT && longest < 3) {
        fprintf(stderr, "missing multi-step failure coverage\n");
        return 1;
    }
    printf("%s passed %u result, FIFO, input and marker checks, %u traces (max depth %u)\n",
           name, runs, traces, longest);
    return 0;
}
