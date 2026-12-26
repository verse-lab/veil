// One sequential benchmark. Both engines consume the same on-demand product.
#include "../../GenericLace/engine.h"
#include "../../../Veil/Core/Tools/LivenessMC/Assembly/SCC/Recover.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

void paxos_init(Initial *);
void paxos_one(uint32_t, Row *);
void paxos_two(uint32_t, Row *);
void paxos_three(uint32_t, Row *);

enum { MISSING = 0x8000000 };
static uint64_t key(uint32_t state) { return ((uint64_t)state + 1) << 3; }

static void (*actions)(uint32_t, Row *);
static bool votes;
static size_t capacity;
typedef struct { uint64_t rows, edges, stutters; } Statistics;
static Statistics stats;

// A single disposable action row. Returning from a child recomputes the
// parent's actions when needed. No successor graph or property table.
uint64_t paxos_edge(uint64_t vertex, uint64_t cursor) {
    static uint64_t current;
    static Row row;
    uint32_t state = (vertex >> 3) - 1;
    if (!cursor) stats.rows++;
    if (!cursor || vertex != current) {
        assert(vertex && vertex == key(state) && (vertex >> 3) < capacity);
        current = vertex;
        memset(&row, 0, offsetof(Row, edges));
        actions(state, &row);
        assert(row.count <= LACE_CAPACITY && !row.assertion && row.terminating);
    }
    if (!row.count && !cursor) {
        // Totalize a deadlock with an unmarked stuttering step.
        stats.stutters++;
        stats.edges++;
        return vertex | MISSING;
    }
    for (uint32_t i = 0; i < row.count; i++) {
        Edge e = row.edges[i];
        if (cursor < e.copies) {
            assert(e.state + 1u < capacity);
            bool marked = votes ? (e.label >= 30 && e.label <= 32) : e.state != state;
            stats.edges++;
            return key(e.state) | (marked ? 0 : MISSING);
        }
        cursor -= e.copies;
    }
    return 0;
}

#if defined(LEAN_BASELINE) || defined(LEAN_VALIDATOR)
#include <lean/lean.h>
#endif

#ifdef LEAN_VALIDATOR
uint8_t lean_check_ranks(uint64_t base, uint64_t capacity, uint64_t root);
uint8_t lean_check_walk(uint64_t base, uint64_t root, uint64_t split, uint64_t count);

uint64_t scc_witness_edge(uint64_t base, uint64_t i) {
    return ((const uint64_t *)(uintptr_t)base)[i];
}

uint64_t scc_read(uint64_t base, uint64_t i) {
    assert(i < capacity);
    const LassoNode *node = (const LassoNode *)(uintptr_t)base + i;
    assert(node->rank < (1u << 27));
    return node->rank | (node->missing & LASSO_MISSING);
}
#endif

#ifdef LEAN_BASELINE
uint64_t lean_paxos_tarjan(uint64_t root);
#else
LassoAnswer lasso_scc(LassoNode *base, uint64_t root, uint64_t serial);

static bool transition(uint64_t from, uint64_t packed) {
    for (uint64_t i = 0, e; (e = paxos_edge(from, i)); i++)
        if (e == packed) return true;
    return false;
}

// These checks run only after measurement. Paxos's changing steps strictly
// increase its encoded state, so every reachable SCC here is a singleton.
static void validate(const LassoNode *nodes, uint64_t root, LassoAnswer result,
                     LassoWitness witness) {
    assert(nodes[root >> 3].status);
    if (result.anchor) {
        assert(witness.length > witness.loop_start + 1);
        assert(witness.vertices[0] == root);
        assert(witness.vertices[witness.loop_start] == result.anchor);
        assert(witness.vertices[witness.length - 1] == result.anchor);
        uint64_t missing = LASSO_MISSING;
        for (size_t i = 0; i + 1 < witness.length; i++) {
            uint64_t e = witness.edges[i];
            assert((e & LASSO_KEY) == witness.vertices[i + 1]);
            assert(transition(witness.vertices[i], e));
            if (i >= witness.loop_start) missing &= e;
        }
        assert(!missing);
        return;
    }
    uint64_t count = 0, rows = stats.rows;
    for (size_t i = 1; i < capacity; i++) {
        LassoNode n = nodes[i];
        if (n.status == 0) continue;
        count++;
        uint64_t v = i << 3;
        assert(n.status == 1 && n.rank && n.rank <= result.top);
        assert(v == root ? !n.parent : n.parent < v && n.parent && transition(n.parent, v | n.incoming));
        uint64_t missing = 0x78000001;
        for (uint64_t j = 0, e; (e = paxos_edge(v, j)); j++) {
            uint64_t w = e & LASSO_KEY;
            LassoNode target = nodes[w >> 3];
            assert(target.status == 1);
            if (v == w) missing &= e & MISSING;
            else assert(v < w && target.rank < n.rank);
        }
        assert(missing && n.missing == missing);
    }
    assert(count == rows && result.top == 1 + 2 * count);
}
#endif

static uint64_t nanos(clockid_t clock) {
    struct timespec t;
    if (clock_gettime(clock, &t)) abort();
    return t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

static void benchmark(uint64_t n, uint64_t mark_votes, uint64_t samples) {
    assert(n >= 1 && n <= 3 && mark_votes <= 1 && samples >= 1);
    actions = n == 1 ? paxos_one : n == 2 ? paxos_two : paxos_three;
    capacity = (1u << (7 * n)) + 1;
    votes = mark_votes;
    Initial init = {0};
    paxos_init(&init);
    assert(init.count == 1 && init.states[0] + 1u < capacity);
    uint64_t root = key(init.states[0]);

    for (uint64_t trial = 0; trial <= samples; trial++) {
        stats.rows = stats.edges = stats.stutters = 0;
        uint64_t cpu = nanos(CLOCK_THREAD_CPUTIME_ID);
        uint64_t start = nanos(CLOCK_MONOTONIC);
#ifdef LEAN_BASELINE
        uint64_t result = lean_paxos_tarjan(root);
        bool holds = !(result >> 63);
        uint64_t length = holds ? 0 : result & (UINT64_MAX >> 1);
        uint64_t explored = holds ? result : 0;
#else
        LassoNode *nodes = calloc(capacity, sizeof(*nodes));
        if (!nodes) abort();
        LassoAnswer answer = lasso_scc(nodes, root, 1);
        bool holds = answer.anchor == 0;
        LassoWitness witness = {0};
        if (!holds && !lasso_recover(nodes, capacity, root, answer, paxos_edge, &witness))
            abort();
        uint64_t length = witness.length;
        uint64_t explored = holds ? stats.rows : 0;
#endif
        uint64_t elapsed = nanos(CLOCK_MONOTONIC) - start, validation = 0;
        uint64_t used = nanos(CLOCK_THREAD_CPUTIME_ID) - cpu, check_cpu = 0;
#ifdef LEAN_VALIDATOR
        Statistics search = stats;
        cpu = nanos(CLOCK_THREAD_CPUTIME_ID);
        uint64_t verify_start = nanos(CLOCK_MONOTONIC);
        bool valid = holds ? lean_check_ranks((uintptr_t)nodes, capacity, root)
                           : lean_check_walk((uintptr_t)witness.edges, root, witness.loop_start,
                                             witness.length - 1);
        if (!valid) abort();
        validation = nanos(CLOCK_MONOTONIC) - verify_start;
        check_cpu = nanos(CLOCK_THREAD_CPUTIME_ID) - cpu;
        stats = search;
#endif
        if (trial)
            printf("{\"holds\":%s,\"explored\":%" PRIu64 ",\"rows\":%" PRIu64
                   ",\"edges\":%" PRIu64 ",\"stutters\":%" PRIu64
                   ",\"witness_vertices\":%" PRIu64 ",\"ns\":%" PRIu64
                   ",\"certificate_ns\":%" PRIu64 ",\"cpu_ns\":%" PRIu64
                   ",\"certificate_cpu_ns\":%" PRIu64 "}\n",
                   holds ? "true" : "false", explored, stats.rows, stats.edges, stats.stutters,
                   length, elapsed, validation, used, check_cpu);
#ifndef LEAN_BASELINE
        if (trial == samples) validate(nodes, root, answer, witness);
        free(witness.vertices);
        free(nodes);
#endif
    }
}

#if defined(LEAN_BASELINE) || defined(LEAN_VALIDATOR)
lean_obj_res lean_paxos_bench(uint64_t n, uint64_t mark_votes, uint64_t samples) {
    benchmark(n, mark_votes, samples);
    return lean_io_result_mk_ok(lean_box(0));
}
#else
int main(int argc, char **argv) {
    if (argc != 4) return 1;
    benchmark(strtoul(argv[1], NULL, 10), strtoul(argv[2], NULL, 10), strtoul(argv[3], NULL, 10));
}
#endif
