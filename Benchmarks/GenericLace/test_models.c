// Exercise the same CLI and engine with callbacks covering exceptional cases.
#include "engine.h"

static void roots(Initial *init) {
    lace_initial(init, 5);
    lace_initial(init, 3);
    lace_initial(init, 5);
    lace_initial(init, 4);
}

static void runs(uint32_t s, Row *out) {
    lace_emit(out, 120, s, 4);
    lace_emit(out, 121, 3, 5);
    if (s == 4 || s == 3) {
        lace_emit(out, 122, 7, 10);
        lace_emit(out, 123, 7, 100000);
    }
    if (s == 7) lace_emit(out, 124, 6, 2);
    if (s == 6) out->failed = 90;
}

static void root(Initial *init) { lace_initial(init, 0); }
static void linear(uint32_t s, Row *out) {
    if (s == 5000) out->assertion = true;
    else lace_emit(out, 23, s + 1, 1);
}

static void assumptions(Initial *init) { init->assumptions = 19; }
static void empty(Initial *init) { (void)init; }
static void deadlock(uint32_t s, Row *out) { (void)s; (void)out; }
static void priority(uint32_t s, Row *out) {
    out->failed = s;
    out->assertion = true;
    out->error = -47;
}

static void many_roots(Initial *init) {
    for (unsigned i = 0; i <= LACE_CAPACITY; i++) lace_initial(init, i);
}
static void many_edges(uint32_t s, Row *out) {
    for (unsigned i = 0; i <= LACE_CAPACITY; i++) lace_emit(out, i, s, 1);
}
static void invalid(uint32_t s, Row *out) { lace_emit(out, s, 99, 1); }
static void zero(uint32_t s, Row *out) { lace_emit(out, s, 6, 0); }

const Model models[] = {
    {"runs", 3, roots, runs}, {"linear", 13, root, linear},
    {"assumptions", 3, assumptions, priority}, {"empty", 0, empty, priority},
    {"deadlock", 3, roots, deadlock}, {"all", 3, roots, priority},
    {"assertion", 0, root, priority}, {"many-roots", 10, many_roots, priority},
    {"many-edges", 3, roots, many_edges}, {"invalid", 3, roots, invalid},
    {"zero", 3, roots, zero}, {"wide", 33, root, deadlock},
};
const size_t model_count = sizeof(models) / sizeof(*models);
