#define _POSIX_C_SOURCE 200809L
#include "engine.h"
#include <errno.h>
#include <pthread.h>
#include <semaphore.h>
#include <stdlib.h>

#ifdef KRAKEN_MARK
extern uint64_t lace_mark(uint64_t *word, uint64_t bit);
#endif

// Only used for a matched direct-call control build.
#ifdef LACE_STATIC_EXPAND
extern void LACE_STATIC_EXPAND(uint32_t, Row *);
#endif

// Two contiguous FIFO layers. On success no parent pointers are retained.
typedef struct {
    uint32_t *keys;
    size_t count, capacity;
} Frontier;

typedef struct {
    uint32_t state, parent;
} Node;

static bool reserve(Frontier *f, size_t extra) {
    if (f->count + extra <= f->capacity) return true;
    size_t n = f->capacity ? 2 * f->capacity : 1024;
    if (n < f->count + extra) n = f->count + extra;
    if (n > SIZE_MAX / sizeof(uint32_t)) return false;
    uint32_t *p = realloc(f->keys, n * sizeof(*p));
    if (!p) return false;
    f->keys = p;
    f->capacity = n;
    return true;
}

static inline bool fresh(uint64_t *seen, uint32_t state) {
    uint64_t *word = &seen[state >> 6];
    uint64_t bit = UINT64_C(1) << (state & 63);
#ifdef KRAKEN_MARK
    return !lace_mark(word, bit);
#else
    uint64_t old = *word;
    *word |= bit;
    return !(old & bit);
#endif
}

static const char *expand(const Model *model, uint32_t state, Row *row) {
    row->count = row->failed = 0;
    row->terminating = row->assertion = false;
    row->error = 0;
#ifdef LACE_STATIC_EXPAND
    (void)model;
    LACE_STATIC_EXPAND(state, row);
#else
    model->expand(state, row);
#endif
    return row->count <= LACE_CAPACITY ? NULL : "too many successor runs";
}

// Re-expand only the ancestors of the first violation. The first occurrence
// of the child in its parent's row is exactly the discovery transition.
static const char *recover(const Model *model, const Node *queue, size_t roots,
                           size_t index, LaceResult *r) {
    size_t length = 1;
    for (size_t i = index; i >= roots; i = queue[i].parent) length++;
    if (length > SIZE_MAX / sizeof(LaceStep)) return "trace size overflow";
    r->trace = malloc(length * sizeof(LaceStep));
    if (!r->trace) return "cannot allocate trace";
    r->trace_len = length;
    while (index >= roots) {
        uint32_t child = queue[index].state;
        index = queue[index].parent;
        Row row;
        const char *error = expand(model, queue[index].state, &row);
        if (error) return error;
        uint64_t offset = 0;
        uint32_t j = 0;
        while (j < row.count && row.edges[j].state != child)
            offset += row.edges[j++].copies;
        if (j == row.count) return "discovery transition missing during replay";
        r->trace[--length] = (LaceStep){child, row.edges[j].label, offset};
    }
    r->trace[0] = (LaceStep){queue[index].state, 0, queue[index].parent};
    return NULL;
}

// Expansion has no access to the bitmap. Workers can run ahead within the
// current frontier. Only the coordinator commits batches, in FIFO order.
enum { BLOCK = 1024 };

typedef struct {
    const Model *model;
    const uint32_t *input;
    size_t width;
    const char *error;
    size_t count;
    LaceResult delta;
    uint32_t ends[BLOCK]; // row boundaries for replay
    uint32_t keys[BLOCK * LACE_CAPACITY];
} Batch;

static const char *produce(Batch *b) {
    b->count = 0;
    b->delta = (LaceResult){0};
    LaceResult *d = &b->delta;
    uint64_t bound = UINT64_C(1) << b->model->key_bits;
    Row row;
    for (size_t i = 0; i < b->width; i++) {
        uint32_t state = b->input[i];
        const char *error = expand(b->model, state, &row);
        if (error) return error;
        d->steps++;
        if (row.failed) {
            d->verdict = 4;
            d->failed = row.failed;
        } else if (row.assertion) {
            d->verdict = 6;
            d->error = row.error;
        } else if (!row.count && !row.terminating) d->verdict = 5;
        if (d->verdict) break;

        // A run has only one possible discovery. A self-loop has none.
        // Count all its choices even when we skip the bitmap operation.
        for (size_t j = 0; j < row.count; j++) {
            Edge e = row.edges[j];
            if (!e.copies) return "empty successor run";
            if (e.state >= bound) return "state ID outside declared key width";
            d->edges += e.copies;
            if (e.state == state) d->self_loops += e.copies;
            else b->keys[b->count++] = e.state;
        }
        b->ends[i] = b->count;
    }
    return NULL;
}

typedef struct {
    pthread_t thread;
    sem_t start, done;
    Batch batch;
} Worker;

static void wait_for(sem_t *sem) {
    while (sem_wait(sem)) if (errno != EINTR) abort();
}

static void *worker_main(void *arg) {
    Worker *w = arg;
    for (;;) {
        wait_for(&w->start);
        if (!w->batch.width) return NULL;
        w->batch.error = produce(&w->batch);
        sem_post(&w->done);
    }
}

// One outstanding batch per worker. The calling thread commits, or runs
// both stages itself in the sequential case and on very small frontiers.
static const char *layer(Worker *team, size_t helpers, const uint32_t *input, size_t n,
                         Frontier *out, uint64_t *seen, LaceResult *r, Node *log, size_t limit) {
    bool parallel = helpers && n >= BLOCK;
    size_t slots = parallel ? helpers : 1;
    size_t block = parallel ? BLOCK : 32;
    const char *error = NULL;
    size_t next = 0, issued = 0, committed = 0;
    out->count = 0;
    while (next < n || committed < issued) {
        while (next < n && issued - committed < slots) {
            Worker *w = &team[issued++ % slots];
            w->batch.input = input + next;
            w->batch.width = n - next < block ? n - next : block;
            next += w->batch.width;
            if (parallel) sem_post(&w->start);
            else w->batch.error = produce(&w->batch);
        }
        Worker *w = &team[committed++ % slots];
        if (parallel) wait_for(&w->done);
        Batch *b = &w->batch;
        if (b->error) { error = b->error; break; }
        LaceResult *d = &b->delta;
        if (d->edges > UINT64_MAX - r->edges) { error = "edge count overflow"; break; }
        if (!reserve(out, b->count)) { error = "cannot grow frontier"; break; }
        size_t tail = out->count, parent = 0;
        for (size_t j = 0; j < b->count; j++) {
            uint32_t key = b->keys[j];
            if (j + 24 < b->count) __builtin_prefetch(seen + (b->keys[j + 24] >> 6), 1, 3);
            bool added = fresh(seen, key);
            out->keys[tail] = key;
            if (log && added) {
                if (r->visited + tail >= limit) { error = "unexpected discoveries during replay"; break; }
                while (j >= b->ends[parent]) parent++;
                log[r->visited + tail] = (Node){key, r->steps + parent};
            }
            tail += added;
        }
        if (error) break;
        r->duplicates += d->edges - (tail - out->count);
        out->count = tail;
        r->steps += d->steps;
        r->edges += d->edges;
        r->self_loops += d->self_loops;
        if (d->verdict) {
            r->verdict = d->verdict;
            r->failed = d->failed;
            r->error = d->error;
            break;
        }
    }
    // A later batch cannot affect the earliest violation, but holds a
    // borrowed input pointer until its worker signals completion.
    while (committed < issued) wait_for(&team[committed++ % slots].done);
    r->visited += out->count;
    return error;
}

// The second pass is only needed on failure. Replay the deterministic FIFO
// with room for at most the number of discoveries on the first pass.
static const char *run(const Model *model, uint64_t fuel, LaceResult *r,
                       Node *log, size_t limit, uint64_t *seen, Frontier *a, Frontier *b,
                       Worker *team, size_t helpers) {
    Initial init = {0};
    model->init(&init);
    if (init.count > LACE_CAPACITY) return "too many initial states";
    if (init.assumptions) {
        r->verdict = 3;
        r->failed = init.assumptions;
        return NULL;
    }
    uint64_t bound = UINT64_C(1) << model->key_bits;
    if (!reserve(a, init.count)) return "cannot allocate initial states";
    for (uint32_t i = 0; i < init.count; i++) {
        uint32_t key = init.states[i];
        if (key >= bound) return "state ID outside declared key width";
        if (!fresh(seen, key)) continue;
        if (log) {
            if (a->count >= limit) return "inconsistent initial states";
            log[a->count] = (Node){key, i};
        }
        a->keys[a->count++] = key;
    }
    size_t roots = r->visited = a->count;
    // Sequential Lace prepends each distinct initial representative.
    for (size_t i = 0; i < roots / 2; i++) {
        size_t j = roots - i - 1;
        uint32_t key = a->keys[i];
        a->keys[i] = a->keys[j];
        a->keys[j] = key;
        if (log) {
            Node p = log[i];
            log[i] = log[j];
            log[j] = p;
        }
    }

    while (r->steps < fuel && a->count) {
        size_t n = a->count;
        if (n > fuel - r->steps) n = fuel - r->steps;
        const char *error = layer(team, helpers, a->keys, n, b, seen, r, log, limit);
        if (error) return error;
        if (r->verdict) return log ? recover(model, log, roots, r->steps - 1, r) : NULL;
        Frontier *temp = a;
        a = b;
        b = temp;
    }
    if (r->steps < fuel) {
        r->steps++;
        r->verdict = 1;
    }
    return NULL;
}

static const char *pass(const Model *model, uint64_t fuel, LaceResult *r,
                        Node *log, size_t limit, size_t workers) {
    uint64_t *seen = calloc(((UINT64_C(1) << model->key_bits) + 63) / 64, sizeof(uint64_t));
    if (!seen) return "cannot allocate seen bitmap";
    Frontier a = {0}, b = {0};
    Worker *team = calloc(workers > 1 ? workers - 1 : 1, sizeof(Worker));
    if (!team) { free(seen); return "cannot allocate batches"; }
    size_t started = 0;
    team[0].batch.model = model;
    while (started < workers - 1) {
        Worker *w = &team[started];
        w->batch.model = model;
        if (sem_init(&w->start, 0, 0)) break;
        if (sem_init(&w->done, 0, 0)) { sem_destroy(&w->start); break; }
        if (pthread_create(&w->thread, NULL, worker_main, w)) {
            sem_destroy(&w->done);
            sem_destroy(&w->start);
            break;
        }
        started++;
    }
    const char *error = started == workers - 1
        ? run(model, fuel, r, log, limit, seen, &a, &b, team, started)
        : "cannot start workers";
    for (size_t i = 0; i < started; i++) {
        Worker *w = &team[i];
        w->batch.width = 0;
        sem_post(&w->start);
        pthread_join(w->thread, NULL);
        sem_destroy(&w->done);
        sem_destroy(&w->start);
    }
    free(team);
    free(a.keys);
    free(b.keys);
    free(seen);
    return error;
}

const char *lace_search(const Model *model, uint64_t fuel, unsigned workers, LaceResult *r) {
    *r = (LaceResult){0};
    if (model->key_bits > 32 || !model->init || !model->expand) return "invalid model";
#ifdef LACE_STATIC_EXPAND
    if (model->expand != LACE_STATIC_EXPAND) return "model does not match static binding";
#endif
    if (!workers || workers > 255) return "invalid worker count";
    const char *error = pass(model, fuel, r, NULL, 0, workers);
    if (!error && r->verdict >= 4) {
        Node *log = malloc(r->visited * sizeof(Node));
        if (!log) error = "cannot allocate replay log";
        else {
            LaceResult replay = {0};
            error = pass(model, r->steps, &replay, log, r->visited, 1);
            if (!error && (replay.verdict != r->verdict || replay.visited != r->visited ||
                replay.steps != r->steps || replay.edges != r->edges || replay.failed != r->failed ||
                replay.error != r->error || replay.duplicates != r->duplicates ||
                replay.self_loops != r->self_loops)) error = "inconsistent model during replay";
            free(log);
            *r = replay;
        }
    }
    if (error) {
        free(r->trace);
        *r = (LaceResult){0};
    }
    return error;
}
