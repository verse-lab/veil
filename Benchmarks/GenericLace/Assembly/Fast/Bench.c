/* Included after the generated Lean code. All three full-result paths
 * check the fingerprint, invariant name, trace and picks in compiled Lean. */
#include <stdint.h>
/* Lean's bundled C toolchain has a minimal sysroot. Use the Linux LP64
 * signatures for the timing and output calls. */
extern int printf(const char *, ...);
extern int puts(const char *);
extern long clock(void);
extern void qsort(void *, size_t, size_t, int (*)(const void *, const void *));
extern _Noreturn void exit(int);

typedef struct { uint64_t code, bad; } Result;
typedef struct { uint64_t parent, bad; } Edge;

extern Result lace(uint64_t fuel, uint64_t *boundary, uint64_t *markers,
                   const uint64_t *roots, uint64_t count);
extern Edge lace_fast(uint64_t fuel, uint64_t root);

static const uint64_t root = 8;
enum { SAMPLES = 11, FULL_CALLS = 10000, RAW_CALLS = 1000000 };
enum { REFERENCE, FIFO, WALK, RAW_FIFO, RAW_WALK, METHODS };

static uint64_t now(void) {
    long t = clock();  /* POSIX process CPU time in microseconds */
    if (t == -1) {
        puts("clock failed");
        exit(1);
    }
    return (uint64_t)t * 1000;
}

static double sample(unsigned method, uint64_t fuel, unsigned count) {
    uint64_t total = 0;
    /* Require a fresh read on every iteration even for the pure reference. */
    volatile uint64_t budget = fuel;
    uint64_t begin = now();
    if (method == REFERENCE) {
        for (unsigned i = 0; i < count; ++i)
            total += flip_reference(budget);
    } else if (method == WALK || method == RAW_WALK) {
        for (unsigned i = 0; i < count; ++i) {
            Edge e = lace_fast(budget, root);
            total += method == WALK ? flip_decode_edge(e.parent, e.bad) : e.bad;
        }
    } else {
        for (unsigned i = 0; i < count; ++i) {
            uint64_t queue[3] = {0}, marks[3] = {0};
            Result r = lace(budget, queue + 1, marks, &root, 1);
            total += method == FIFO ? flip_decode_fifo(r.code, r.bad, marks[1], marks[2]) : r.bad;
        }
    }
    uint64_t elapsed = now() - begin;
    if (total != count * (method < RAW_FIFO ? 1u : 16u)) {
        printf("incorrect checksum for method %u\n", method);
        exit(1);
    }
    return (double)elapsed / count;
}

static int compare(const void *p, const void *q) {
    double a = *(const double *)p, b = *(const double *)q;
    return (a > b) - (a < b);
}

lean_obj_res flip_measure(uint64_t fuel) {
    const uint64_t budgets[] = {0, 1, 2, 3, 42, UINT64_MAX};
    for (size_t i = 0; i < sizeof budgets / sizeof *budgets; ++i) {
        uint64_t n = budgets[i];
        uint64_t queue[3] = {0}, marks[3] = {0};
        Result r = lace(n, queue + 1, marks, &root, 1);
        Edge e = lace_fast(n, root);
        /* Flip requires an answer starting at fuel 2. A smaller budget
         * can yield either a validated trace or exhaustion. */
        int valid_edge = e.bad == 0 ? n < fuel && e.parent == 0 :
            e.bad == 16 && e.parent == root && flip_decode_edge(e.parent, e.bad);
        int valid_fifo = n < 2 ? r.code == 0 && r.bad == 0 :
            r.code == 1 && r.bad == 16 && marks[1] == 1 && marks[2] == (root << 24) &&
            flip_decode_fifo(r.code, r.bad, marks[1], marks[2]);
        if (!valid_edge || !valid_fifo) {
            printf("invalid Flip result at fuel %llu\n", (unsigned long long)n);
            exit(1);
        }
    }
    puts("Recovered clear violation, false → toggle → true, with initial and step picks.");

    /* Warm each path, then rotate the order in every batch. */
    double times[METHODS][SAMPLES], median[METHODS];
    for (unsigned m = 0; m < METHODS; ++m)
        sample(m, fuel, (m < RAW_FIFO ? FULL_CALLS : RAW_CALLS) / 10);
    for (unsigned i = 0; i < SAMPLES; ++i) {
        for (unsigned j = 0; j < METHODS; ++j) {
            unsigned m = (j + i) % METHODS;
            times[m][i] = sample(m, fuel, m < RAW_FIFO ? FULL_CALLS : RAW_CALLS);
        }
    }
    for (unsigned m = 0; m < METHODS; ++m) {
        qsort(times[m], SAMPLES, sizeof(double), compare);
        median[m] = times[m][SAMPLES / 2];
    }
    printf("Flip median process CPU time per call over %d batches, fuel %llu\n", SAMPLES, (unsigned long long)fuel);
    printf("Including trace, picks and validation (%d calls/batch)\n", FULL_CALLS);
    printf("Compiled Lean %.3f ns, FIFO %.3f ns, register walker %.3f ns\n",
           median[REFERENCE], median[FIFO], median[WALK]);
    printf("Search only (%d calls/batch, includes zeroing FIFO workspace)\n", RAW_CALLS);
    printf("FIFO %.3f ns, register walker %.3f ns, %.2fx speedup\n",
           median[RAW_FIFO], median[RAW_WALK], median[RAW_FIFO] / median[RAW_WALK]);
    return lean_io_result_mk_ok(lean_box(0));
}
