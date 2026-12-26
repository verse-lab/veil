// Differential testing against transitive closure on small generated graphs.
// The assembly sees the same cursor stream as the independent reference.
// No SCC implementation or traversal order is shared with the reference.
#include "Recover.h"
#include <stdio.h>
#include <string.h>

enum { CAP = 41 };
extern LassoAnswer lasso_scc(LassoNode *, uint64_t, uint64_t);

static unsigned example, n, marks, family;
static uint64_t reachable[CAP], component[CAP], missing[CAP], accepting;

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "graph %u at %s:%d failed %s\n", example, __FILE__, __LINE__, #test); \
    abort(); \
} } while (0)

static uint64_t bit(unsigned v) { return UINT64_C(1) << v; }
static unsigned index_of(uint64_t v) {
    CHECK(lasso_valid_key(v, n + 1));
    return v >> 3;
}

static uint64_t mix(uint64_t x) {
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

// Vary the number of acceptance marks independently of graph shape.
// Families include DAGs, disconnected graphs, directed rings and arbitrary
// graphs with dead ends, duplicate actions and differently marked parallels.
uint64_t sample_edge(uint64_t vertex, uint64_t cursor) {
    unsigned v = index_of(vertex);
    uint64_t s = mix(((uint64_t)example << 8) | v);
    unsigned active = (1u << marks) - 1;
    unsigned degree = family == 3 ? 3 : s % 9;
    if (cursor >= degree) return 0;
    uint64_t h = mix(s + cursor / 2);
    unsigned to = 1 + h % n;
    unsigned absent = (mix(h + (cursor & 1)) >> 28) & active;
    if (family == 0 || (family == 1 && v <= n / 2)) {
        unsigned end = family == 0 ? n : n / 2;
        if (v == end) return 0;
        to = v + 1 + h % (end - v);
    } else if (family == 1 || family == 2) {
        unsigned lo = v <= n / 2 ? 0 : n / 2;
        unsigned hi = lo ? n : n / 2;
        to = lo + 1 + h % (hi - lo);
        if (family == 2 && marks) absent |= 1;
    } else if (family == 3) {
        to = v % n + 1;
        absent = cursor == 1 && v <= marks ? active ^ (1u << (v - 1)) : active;
    }
    return ((uint64_t)to << 3) | ((uint64_t)absent << 27);
}

static void reference(void) {
    for (unsigned v = 1; v <= n; ++v) {
        reachable[v] = bit(v);
        for (uint64_t i = 0, e; (e = sample_edge(v << 3, i)); ++i)
            reachable[v] |= bit(index_of(e & LASSO_KEY));
    }
    // Warshall's algorithm with a bitset for each row.
    for (unsigned k = 1; k <= n; ++k)
        for (unsigned v = 1; v <= n; ++v)
            if (reachable[v] & bit(k)) reachable[v] |= reachable[k];

    accepting = 0;
    for (unsigned v = 1; v <= n; ++v) {
        component[v] = 0;
        for (unsigned u = 1; u <= n; ++u)
            if ((reachable[v] & bit(u)) && (reachable[u] & bit(v))) component[v] |= bit(u);
        missing[v] = LASSO_MISSING | 1;
        for (unsigned u = 1; u <= n; ++u) {
            if (!(component[v] & bit(u))) continue;
            for (uint64_t i = 0, e; (e = sample_edge(u << 3, i)); ++i)
                if (component[v] & bit(index_of(e & LASSO_KEY))) missing[v] &= e & LASSO_MISSING;
        }
        if (!missing[v]) accepting |= bit(v);
    }
}

static void check_empty(const LassoNode *base, uint64_t reached, uint64_t serial) {
    unsigned expected = 1;
    for (unsigned v = 1; v <= n; ++v) {
        if (!(reached & bit(v))) {
            CHECK(!base[v].status);
            continue;
        }
        ++expected;
        if (!(component[v] & (bit(v) - 1))) ++expected; // one close per SCC
        CHECK(base[v].status == 1 && base[v].missing == missing[v]);
        CHECK(base[v].rank && base[v].rank <= serial);
        for (unsigned u = 1; u <= n; ++u) {
            if (component[v] & bit(u)) CHECK(base[v].rank == base[u].rank);
            else if (reachable[v] & bit(u)) CHECK(base[v].rank > base[u].rank);
        }
    }
    CHECK(serial == expected);
}

static void check_failure(LassoNode *base, unsigned root, LassoAnswer answer) {
    unsigned a = index_of(answer.anchor);
    CHECK(accepting & reachable[root] & bit(a));
    uint64_t live = 0;
    for (unsigned v = index_of(answer.top); ; v = index_of(base[v].previous)) {
        CHECK(base[v].status > 1 && !(live & bit(v)));
        live |= bit(v);
        if (v == a) break;
    }
    CHECK(live == component[a]);

    LassoNode before[CAP];
    memcpy(before, base, sizeof(before));
    LassoWitness w;
    CHECK(lasso_recover(base, n + 1, root << 3, answer, sample_edge, &w));
    CHECK(!memcmp(before, base, sizeof(before)));
    CHECK(w.length <= 6 * n && w.length > w.loop_start + 1);
    CHECK(w.vertices[0] == root << 3 && w.vertices[w.loop_start] == answer.anchor);
    CHECK(w.vertices[w.length - 1] == answer.anchor);
    uint64_t need = LASSO_MISSING;
    for (size_t j = 0; j + 1 < w.length; ++j) {
        uint64_t e = w.edges[j];
        CHECK((e & LASSO_KEY) == w.vertices[j + 1]);
        bool found = false;
        for (uint64_t i = 0, x; (x = sample_edge(w.vertices[j], i)); ++i)
            if (x == e) found = true;
        CHECK(found);
        if (j >= w.loop_start) need &= e;
    }
    CHECK(!need);
    free(w.vertices);
}

int main(int argc, char **argv) {
    unsigned trials = argc == 2 ? strtoul(argv[1], NULL, 10) : 0;
    if (!trials) return 1;
    unsigned failed = 0, calls = 0;
    for (example = 0; example < trials; ++example) {
        n = 6 + mix(example) % (CAP - 6);
        marks = example % 5;
        family = (example / 5) % 6;
        LassoNode base[CAP] = {0};
        unsigned roots[] = {1, 1, n, n, n / 2, n / 2 + 1};
        uint64_t serial = 1, reached = 0;
        for (size_t i = 0; i < sizeof(roots) / sizeof(*roots); ++i) {
            unsigned root = roots[i];
            LassoAnswer answer = lasso_scc(base, root << 3, serial);
            ++calls;
            if (!i) reference();
            reached |= reachable[root];
            CHECK((answer.anchor != 0) == ((accepting & reached) != 0));
            if (answer.anchor) {
                ++failed;
                check_failure(base, root, answer);
                break;
            }
            serial = answer.top;
            check_empty(base, reached, serial);
        }
    }
    printf("%u graphs, %u searches, %u empty, %u replayed witnesses\n",
           trials, calls, trials - failed, failed);
}
