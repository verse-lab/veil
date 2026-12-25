// Specialization of Examples/TLA/Paxos.lean (see ../TLA/Paxos/LICENSE).
// The three acceptors and three values are numbered 0..2. Internally ballots
// have indices 0..n-1. The Veil ballot and proposal codes start at one.
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error The validation files use little-endian 64-bit words
#endif

enum { MAX_BALLOTS = 4, RADIX = 105, BITS = 7, MAX_EDGES = 10 * MAX_BALLOTS };
typedef uint32_t State;

typedef struct {
    uint8_t replies, proposal, votes;
    uint8_t add_reply[3], add_vote[3], propose[3];
} Ballot;

static const unsigned quorums[] = {3, 5, 6};
static Ballot table[RADIX];

// 0 = unopened. 1..8 = prepared, with any subset of promises.
// Once proposed, the promises cover a quorum. There are four such sets,
// three choices of value, and eight sets of voters. 1 + 8 + 4*3*8 = 105.
static unsigned digit(unsigned replies, unsigned proposal, unsigned votes) {
    if (!proposal) return 1 + replies;
    static const unsigned index[8] = {0, 0, 0, 0, 0, 1, 2, 3};
    return 9 + 32 * (proposal - 1) + 8 * index[replies] + votes;
}

static bool majority(unsigned bits) { return (bits & (bits - 1)) != 0; }

static void initialize(void) {
    // Check the Veil quorum assumption before any search.
    for (unsigned i = 0; i < 3; i++)
        for (unsigned j = 0; j < 3; j++)
            if (!(quorums[i] & quorums[j])) abort();

    bool used[RADIX] = {true};
    unsigned count = 1;
    for (unsigned r = 0; r < 8; r++)
        for (unsigned p = 0; p <= (majority(r) ? 3u : 0u); p++)
            for (unsigned v = 0; v <= (p ? 7u : 0u); v++) {
                unsigned d = digit(r, p, v);
                if (d >= RADIX || used[d]) abort();
                used[d] = true;
                Ballot *t = &table[d];
                t->replies = r;
                t->proposal = p;
                t->votes = v;
                for (unsigned a = 0; a < 3; a++) {
                    t->add_reply[a] = digit(r | (1u << a), p, v);
                    if (p) t->add_vote[a] = digit(r, p, v | (1u << a));
                    if (majority(r)) t->propose[a] = digit(r, a + 1, 0);
                }
                count++;
            }
    if (count != RADIX) abort();
}

static unsigned get(State s, unsigned b) { return (s >> (BITS * b)) & 127; }
static State set(State s, unsigned b, unsigned d) {
    return (s & ~(127u << (BITS * b))) | (d << (BITS * b));
}

// Independent, explicit wire representation used for comparing with Veil.
// Restore every promise's historical maxVBal. After promising b, no acceptor
// can vote below b, so all votes below b must predate the promise.
static uint64_t pack(State s, unsigned n) {
    unsigned last[3] = {0};
    uint64_t out = 0;
    for (unsigned b = 0; b < n; b++) {
        unsigned d = get(s, b);
        const Ballot *t = &table[d];
        unsigned lane = (d != 0) | (t->proposal << 10) | (t->votes << 12);
        for (unsigned a = 0; a < 3; a++) {
            if (t->replies & (1u << a)) lane |= (1 + last[a]) << (1 + 3 * a);
            if (t->votes & (1u << a)) last[a] = b + 1;
        }
        out |= (uint64_t)lane << (15 * b);
    }
    return out;
}

typedef struct {
    State state;
    uint8_t label, copies;
} Edge;

typedef struct {
    Edge edges[MAX_EDGES];
    unsigned count;
    unsigned failed; // bit 0 = Consistency, bit 1 = TypeOK
} Expansion;

static inline void emit(Expansion *out, State s, unsigned label, unsigned copies) {
    out->edges[out->count++] = (Edge){s, label, copies};
}

// S contains all responders in a selected set. If nobody in S has voted,
// any value works. Otherwise only the highest prior vote's value works.
static inline void allow(unsigned counts[4], unsigned selected, unsigned history,
                         const Ballot *const ballots[]) {
    unsigned votes = history & (selected * 0x249u); // one 3-bit mask per ballot
    if (!votes) {
        counts[0]++;
    } else {
        unsigned highest = (31u - (unsigned)__builtin_clz(votes)) / 3;
        counts[ballots[highest]->proposal]++;
    }
}

static inline __attribute__((always_inline)) void expand(State s, unsigned n, Expansion *out) {
    const Ballot *ballots[MAX_BALLOTS];
    unsigned above[MAX_BALLOTS], participating = 0, voted = 0, chosen = 0;
    out->count = out->failed = 0;
    for (unsigned b = n; b-- > 0;) {
        const Ballot *t = ballots[b] = &table[get(s, b)];
        above[b] = participating;
        // Top-down, these masks accumulate acceptors with maxBal and
        // maxVBal at least b respectively. Inclusion at every b is TypeOK.
        participating |= t->votes | t->replies;
        voted |= t->votes;
        if (voted & ~participating) out->failed |= 2;
        if (majority(t->votes)) chosen |= 1u << t->proposal;
    }
    if (majority(chosen)) out->failed |= 1;
    if (out->failed) return;

    // Phase1a(b)
    for (unsigned b = 0; b < n; b++)
        if (!get(s, b)) emit(out, set(s, b, 1), b + 1, 1);

    // Phase1b(a), choosing an earlier prepare strictly above maxBal[a].
    for (unsigned a = 0; a < 3; a++)
        for (unsigned b = 0; b < n; b++) {
            const Ballot *t = ballots[b];
            if (get(s, b) && !((above[b] | t->votes | t->replies) & (1u << a)))
                emit(out, set(s, b, t->add_reply[a]), 10 + a, 1);
        }

    // Phase2a(b). For each qualifying Q the only two selected supersets
    // are Q and all three acceptors. Keep their multiplicities for each v.
    unsigned history = 0;
    for (unsigned b = 0; b < n; b++) {
        const Ballot *t = ballots[b];
        unsigned replies = t->replies;
        if (!t->proposal && majority(replies)) {
            unsigned counts[4] = {0};
            for (unsigned i = 0; i < 3; i++) {
                unsigned q = quorums[i];
                if ((replies & q) != q) continue;
                allow(counts, q, history, ballots);
                allow(counts, replies, history, ballots);
            }
            for (unsigned v = 0; v < 3; v++) {
                unsigned copies = counts[0] + counts[v + 1];
#ifdef TEST_IGNORE_PRIOR_VOTES
                copies = 1; // deliberately broken protocol for the regression test
#endif
                if (copies) emit(out, set(s, b, t->propose[v]), 21 + b, copies);
            }
        }
        history |= t->votes << (3 * b);
    }

    // Phase2b(a) allows b = maxBal[a], including a repeated vote.
    for (unsigned a = 0; a < 3; a++)
        for (unsigned b = 0; b < n; b++) {
            const Ballot *t = ballots[b];
            if (t->proposal && !(above[b] & (1u << a)))
                emit(out, set(s, b, t->add_vote[a]), 30 + a, 1);
        }
}

static void fail(const char *msg) {
    perror(msg);
    exit(1);
}

static void write_words(FILE *file, const uint64_t *words, size_t count) {
    if (fwrite(words, sizeof(*words), count, file) != count) fail("write");
}

static void write_row(FILE *file, unsigned n, State s, const Expansion *row) {
    // At most six choices per (ballot, proposed value) and one per other edge.
    uint64_t buf[3 + 2 * 25 * MAX_BALLOTS] = {pack(s, n), row->failed, 0};
    unsigned at = 3;
    for (unsigned i = 0; i < row->count; i++) {
        const Edge *e = &row->edges[i];
        uint64_t y = pack(e->state, n);
        for (unsigned j = 0; j < e->copies; j++) {
            buf[at++] = e->label;
            buf[at++] = y;
        }
    }
    buf[2] = (at - 3) / 2;
    write_words(file, buf, at);
}

typedef struct {
    unsigned verdict, visited, steps, failed;
    uint64_t edges;
} Result;

#include "discovery.h"
#include "summary.h"
#ifdef TEST_AUDIT
#include "audit.h"
#endif

// Keep just two consecutive layers, each split into contiguous ranges.
// An optional log retains the full discovery order for audit and traces.
typedef struct {
    Entry *entries;
    unsigned size, capacity;
    unsigned steps, failed;
    uint64_t edges;
} Range;

typedef struct {
    pthread_barrier_t barrier;
    State *log;
    unsigned n, count, max_ranges;
    uint64_t fuel;
    Result result;
    Range *current, *next;
    atomic_uint ticket;
} Team;

static void append(Range *out, Entry entry) {
    if (out->size == out->capacity) {
        out->capacity = out->capacity ? 2 * out->capacity : 256;
        out->entries = realloc(out->entries, (size_t)out->capacity * sizeof(Entry));
        if (!out->entries) fail("worker buffer");
    }
    out->entries[out->size++] = entry;
}

static inline __attribute__((always_inline)) void expand_range(
        Range *out, unsigned n, const Entry *entries, unsigned width) {
    for (unsigned i = 0; i < width; i++) {
        Entry x = entries[i];
        Actions row = actions(x, n);
#ifdef TEST_AUDIT
        audit_actions(x, n, row);
#endif
        out->steps++;
        if (row.failed) {
            out->failed = row.failed;
            break;
        }
        out->edges += row.edges;
        for (uint64_t bits = row.discoveries; bits; bits &= bits - 1)
            append(out, successor(x, __builtin_ctzll(bits), row.enabled));
    }
}

// Read [begin,end) from the logical concatenation of the current buffers.
static void expand_partition(Team *t, unsigned id, unsigned begin, unsigned end) {
    // Work on a private copy to avoid concurrent writes to adjacent counters.
    Range out = t->next[id];
    out.size = out.steps = out.failed = 0;
    out.edges = 0;
    unsigned offset = 0;
    for (unsigned j = 0; begin < end && !out.failed; j++) {
        const Range *in = &t->current[j];
        unsigned limit = offset + in->size;
        if (begin < limit) {
            unsigned width = (end < limit ? end : limit) - begin;
            const Entry *entries = in->entries + (begin - offset);
            if (t->n == MAX_BALLOTS) expand_range(&out, MAX_BALLOTS, entries, width);
            else expand_range(&out, t->n, entries, width);
            begin += width;
        }
        offset = limit;
    }
    t->next[id] = out;
}

static void commit_layer(Team *t, unsigned ranges) {
    Result *r = &t->result;
    Range *previous = t->current;
    t->current = t->next;
    t->next = previous;
    for (unsigned i = 0; i < ranges; i++) {
        const Range *out = &t->current[i];
        if (t->log)
            for (unsigned j = 0; j < out->size; j++)
                t->log[r->visited + j] = key(out->entries[j]);
        r->visited += out->size;
        r->edges += out->edges;
        r->steps += out->steps;
        if (out->failed) {
            r->failed = out->failed;
            r->verdict = 4;
            break; // Discard all work after the first violating range.
        }
    }
}

static void *run_worker(void *arg) {
    Team *t = arg;
    const Result *r = &t->result;
    while (!r->failed && r->steps < t->fuel && r->steps < r->visited) {
        uint64_t stop = r->visited < t->fuel ? r->visited : t->fuel;
        uint64_t width = stop - r->steps;
        unsigned limit = (width + 4095) / 4096;
        unsigned ranges = t->max_ranges < limit ? t->max_ranges : limit;
        for (;;) {
            unsigned id = atomic_fetch_add_explicit(&t->ticket, 1, memory_order_relaxed);
            if (id >= ranges) break;
            expand_partition(t, id, width * id / ranges, width * (id + 1) / ranges);
        }
        // Publish the completed ranges, then the new frontier and fuel.
        if (t->count == 1 || pthread_barrier_wait(&t->barrier) == PTHREAD_BARRIER_SERIAL_THREAD) {
            commit_layer(t, ranges);
            atomic_store_explicit(&t->ticket, 0, memory_order_relaxed);
        }
        if (t->count > 1) pthread_barrier_wait(&t->barrier);
    }
    return NULL;
}

static void check_pthread(int code) {
    if (code) {
        errno = code;
        fail("pthreads");
    }
}

static Result search(unsigned n, uint64_t fuel, State *log, unsigned count) {
    Team team = {.n = n, .fuel = fuel, .log = log, .count = count,
                 .result = {.visited = 1}};
    // Oversubscribe the workers to balance regions with different fan-out.
    team.max_ranges = count > 1 ? 8 * count : 1;
    team.current = calloc(team.max_ranges, sizeof(Range));
    team.next = calloc(team.max_ranges, sizeof(Range));
    pthread_t *threads = calloc(count, sizeof(pthread_t));
    if (!team.current || !team.next || !threads) fail("worker allocation");
    if (log) log[0] = 0;
    append(&team.current[0], BELOW(KEY_SHIFT));
    check_pthread(pthread_barrier_init(&team.barrier, NULL, count));
    for (unsigned i = 1; i < count; i++)
        check_pthread(pthread_create(&threads[i], NULL, run_worker, &team));
    run_worker(&team);
    for (unsigned i = 1; i < count; i++) check_pthread(pthread_join(threads[i], NULL));
    check_pthread(pthread_barrier_destroy(&team.barrier));
    for (unsigned i = 0; i < team.max_ranges; i++) {
        free(team.current[i].entries);
        free(team.next[i].entries);
    }
    free(threads);
    free(team.current);
    free(team.next);

    Result r = team.result;
    if (!r.failed && r.steps < fuel) {
        r.steps++;
        r.verdict = 1;
    }
    return r;
}

// Recover first-discovery predecessors only on failure. Each nontrivial
// transition adds one message, so a path has at most 8*n edges.
static void trace(unsigned n, const State *queue, unsigned index) {
    unsigned labels[8 * MAX_BALLOTS], depth = 0;
    State states[8 * MAX_BALLOTS + 1];
    states[0] = queue[index];
    while (index) {
        unsigned i;
        for (i = 0; i < index; i++) {
            Expansion row;
            expand(queue[i], n, &row);
            unsigned k = 0;
            while (k < row.count && row.edges[k].state != queue[index]) k++;
            if (k == row.count) continue;
            if (depth == 8 * n) abort();
            labels[depth++] = row.edges[k].label;
            states[depth] = queue[i];
            break;
        }
        if (i == index) abort();
        index = i;
    }
    printf(",\"states\":[%" PRIu64, pack(states[depth], n));
    for (unsigned j = depth; j-- > 0;) printf(",%" PRIu64, pack(states[j], n));
    printf("],\"labels\":[");
    for (unsigned j = depth; j-- > 0;) printf("%s%u", j == depth - 1 ? "" : ",", labels[j]);
    printf("]");
}

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) fail("clock_gettime");
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void usage(void) {
    fprintf(stderr, "usage: paxos [--max-ballot 0..3] [--workers 1..255] [--fuel N] [--reps N] "
            "[--mode fifo|summary] [--rows FILE | --states FILE]\n");
    exit(2);
}

static uint64_t number(const char *s) {
    char *end;
    errno = 0;
    uint64_t x = strtoull(s, &end, 10);
    if (*s < '0' || *s > '9' || errno || *end) usage();
    return x;
}

int main(int argc, char **argv) {
    uint64_t max_ballot = 3, fuel = UINT64_MAX, reps = 1, workers = 1;
    bool summary = false;
    const char *rowfile = NULL, *cert = NULL;
    if (!(argc & 1)) usage();
    for (int i = 1; i < argc; i += 2) {
        const char *arg = argv[i+1];
        if (!strcmp(argv[i], "--max-ballot")) max_ballot = number(arg);
        else if (!strcmp(argv[i], "--workers")) workers = number(arg);
        else if (!strcmp(argv[i], "--fuel")) fuel = number(arg);
        else if (!strcmp(argv[i], "--reps")) reps = number(arg);
        else if (!strcmp(argv[i], "--mode")) {
            if (!strcmp(arg, "summary")) summary = true;
            else if (!strcmp(arg, "fifo")) summary = false;
            else usage();
        } else if (!strcmp(argv[i], "--rows")) rowfile = arg;
        else if (!strcmp(argv[i], "--states")) cert = arg;
        else usage();
    }
    if (!workers || workers > UINT8_MAX) usage();
    if (summary && (workers > 1 || rowfile || cert)) usage();
#ifdef TEST_AUDIT
    if (workers != 1 || reps != 1 || summary || fuel != UINT64_MAX) usage();
#endif
    if (max_ballot >= MAX_BALLOTS || !reps || (rowfile && (cert || reps != 1))) usage();
    unsigned n = (unsigned)max_ballot + 1;
    size_t capacity = 1;
    for (unsigned i = 0; i < n; i++) capacity *= RADIX;
    State *queue = rowfile || cert ? malloc(capacity * sizeof(*queue)) : NULL;
    if ((rowfile || cert) && !queue) fail("malloc");
    FILE *rows = rowfile ? fopen(rowfile, "wb") : NULL;
    if (rowfile && !rows) fail("rows");
    initialize();
    init_events(n);

    Result r = {0};
    unsigned occupied = 0;
    uint64_t start = now();
    for (uint64_t trial = 0; trial < reps; trial++) {
        if (summary) {
            r = summarize(n, &occupied);
            if (!r.failed && r.steps <= fuel) continue;
            occupied = 0;
            // Grouping preserves complete safe results. Reconstruct partial
            // counts and the earliest violation by running the FIFO search.
        }
        r = search(n, fuel, queue, workers);
    }
    uint64_t elapsed = now() - start;
#ifdef TEST_AUDIT
    audit_groups(n);
#endif

    // Pay for a full discovery log only when diagnostics require it.
    if (r.failed && !queue) {
        queue = malloc(capacity * sizeof(*queue));
        if (!queue) fail("trace");
        Result replay = search(n, fuel, queue, 1);
        if (replay.failed != r.failed || replay.steps != r.steps || replay.edges != r.edges ||
            replay.visited != r.visited) abort();
    }
    if (rows) {
        unsigned expanded = r.steps - (r.verdict == 1);
        for (unsigned i = 0; i < expanded; i++) {
            Expansion row;
            expand(queue[i], n, &row);
            write_row(rows, n, queue[i], &row);
        }
        if (fclose(rows)) fail("rows");
    }
    if (cert && r.verdict == 1) {
        FILE *file = fopen(cert, "wb");
        if (!file) fail("states");
        for (unsigned i = 0; i < r.visited; i++) {
            uint64_t x = pack(queue[i], n);
            write_words(file, &x, 1);
        }
        if (fclose(file)) fail("states");
    }
    printf("{\"verdict\":%u,\"visited\":%u,\"steps\":%u,\"edges\":%" PRIu64
           ",\"ns\":%" PRIu64, r.verdict, r.visited, r.steps, r.edges, elapsed);
    if (summary) printf(",\"groups\":%u", occupied);
    if (r.failed) {
        printf(",\"failed\":%u", r.failed);
        trace(n, queue, r.steps - 1);
    }
    puts("}");
    free(queue);
    if (cert && r.verdict != 1) {
        fprintf(stderr, "Search did not finish cleanly. Certificate was not written.\n");
        return 1;
    }
    return 0;
}
