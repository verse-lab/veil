// Runtime adapters for the Boolean models and the separate Paxos objects.
#include "engine.h"
#include "actions.h"

static void simple_init(Initial *init) {
    lace_initial(init, 15); // v0 through v3 start true.
}

static void simple_expand(uint32_t state, Row *out) {
    // All four one-bit fields are Boolean by construction.
    out->terminating = true;
    simple_actions(state, out);
}

static void philosophers_init(Initial *init) {
    lace_initial(init, 7); // Only free0, free1 and free2 start true.
}

static void philosophers_expand(uint32_t state, Row *out) {
    // mutex01, mutex12, mutex20 in declaration order.
    uint32_t eat = state >> 6;
    out->failed = ((eat & 3) == 3) | (((eat & 6) == 6) << 1) | (((eat & 5) == 5) << 2);
    out->terminating = true;
    philosophers_actions(state, out);
}

void paxos_init(Initial *);
void paxos_one(uint32_t, Row *);
void paxos_two(uint32_t, Row *);
void paxos_three(uint32_t, Row *);
void paxos_four(uint32_t, Row *);
void unsafe_init(Initial *);
void unsafe_two(uint32_t, Row *);

const Model models[] = {
    {"simple", 4, simple_init, simple_expand},
    {"philosophers", 9, philosophers_init, philosophers_expand},
    {"paxos-1", 7, paxos_init, paxos_one},
    {"paxos-2", 14, paxos_init, paxos_two},
    {"paxos-3", 21, paxos_init, paxos_three},
    {"paxos-4", 28, paxos_init, paxos_four},
    {"paxos-unsafe", 14, unsafe_init, unsafe_two},
};
const size_t model_count = sizeof(models) / sizeof(*models);
