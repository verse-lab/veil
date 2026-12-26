#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#ifdef FAULT
/* Reuse the independent C search and its input, trace and guard checks. */
#include "../../fifo-run.c"
#else
enum { N = 100000000 };
typedef struct { uint64_t code, bad; } Result;
#endif

typedef Result Search(uint64_t, void *, void *, const uint64_t *, uint64_t);
extern Search wide, compact;

static uint64_t unpack(uint32_t marker) {
    if (marker < (1u << 24)) return marker;
    uint64_t parent = (marker - (1u << 24)) & ~7u;
    return (parent << 24) | (marker & 7);
}

#ifdef FAULT
Result lace(uint64_t fuel, uint64_t *boundary, uint64_t *marks,
            const uint64_t *roots, uint64_t count) {
    uint32_t queue[MAX_ROOTS + N + 2], log[2 * N + 2];
    uint32_t *head = queue + MAX_ROOTS + 1;
    memset(queue, 0x55, sizeof queue);
    memset(head - count, 0, (count + N) * sizeof *head);
    memset(log, 0x55, sizeof log);
    memset(log + N + 1, 0, N * sizeof *log);
    Result r = compact(fuel, head, log + 1, roots, count);
    for (size_t i = 0; i <= MAX_ROOTS - count; ++i)
        if (queue[i] != 0x55555555) abort();
    for (unsigned i = 0; i <= N; ++i)
        if (log[i] != 0x55555555) abort();
    if (head[N] != 0x55555555 || log[2*N + 1] != 0x55555555) abort();
    for (int i = -(int)count; i < N; ++i)
        boundary[i] = 2ull * head[i];
    for (unsigned i = N; i < 2 * N; ++i)
        marks[i] = unpack(log[i + 1]);
    return r;
}
#else
/* ToggleRotate100 uses keys 8*(word + 1) and has at most two successes. */
_Static_assert(8ull * N < (1ull << 32) - (1u << 24), "key out of range");

static void *search(Search *fn, size_t width) {
    uint64_t root = 8;
    unsigned char *arena = calloc(2 * (N + 1), width);
    if (!arena) abort();
    Result r = fn(N + 1, arena + width, arena + (N + 1) * width, &root, 1);
    if (r.code != N + 2 || r.bad != 0 || root != 8) abort();
    return arena;
}

static double now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return t.tv_sec + 1e-9 * t.tv_nsec;
}

int main(int argc, char **argv) {
    uint64_t *a = search(wide, 8);
    uint32_t *b = search(compact, 4);
    for (unsigned i = 0; i <= N; ++i) {
        if (a[i] != 2ull * b[i] || a[N+1+i] != unpack(b[N+1+i])) {
            fprintf(stderr, "mismatched queue or marker at slot %u\n", i);
            return 1;
        }
    }
    free(a);
    free(b);
    fprintf(stderr, "%u states, all FIFO entries and decoded markers agree\n", N);
    /* Each argument is one fresh timed search, in the requested order. */
    for (int i = 1; i < argc; ++i) {
        int narrow = argv[i][0] == '4';
        double start = now();
        free(search(narrow ? compact : wide, narrow ? 4 : 8));
        printf("%.6f\n", now() - start);
    }
}
#endif
