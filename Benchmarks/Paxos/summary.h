// Count reachable Paxos states by completing one ballot at a time. Every
// reachable set of messages has a legal execution in increasing ballot
// order, with promises before the proposal and votes last. Lower votes by a responder
// necessarily precede its promise. A proposal keeps its original quorum
// witness even if extra promises arrived later, since it can select just
// the original responders. Each final tuple of ballots is counted once.

typedef struct {
    uint64_t states;
    uint64_t stable;    // Phase1a and Phase2a edges survive higher ballots.
    uint64_t active[3]; // Phase1b and Phase2b edges for each acceptor.
} PrefixCounts;

enum { GROUPS = 4 * 256 };

// Each key combines the latest vote value for each possible set of
// responders (the four two-bit fields from discovery.h) and the chosen
// value, or zero. Higher ballots depend on a prefix only through this key.
// TypeOK holds by construction since every vote also advances maxBal.
static bool group_ballots(unsigned n, PrefixCounts groups[2][GROUPS]) {
    groups[0][0].states = 1;
    for (unsigned b = 0; b < n; b++) {
        PrefixCounts *current = groups[b & 1], *next = groups[(b + 1) & 1];
        for (unsigned k = 0; k < GROUPS; k++) {
            if (!current[k].states) continue;
            PrefixCounts old = current[k];
            current[k] = (PrefixCounts){0}; // Empty this buffer for reuse.
            unsigned history = k & 255, chosen = k >> 8;
            for (unsigned d = 0; d < RADIX; d++) {
                const Ballot *lane = &table[d];
                const Local *u = &local[0][d]; // History updates ignore position.
                Proposals choices = proposals[history][lane->replies + 1];
                unsigned p = lane->proposal;
                if (p && !(choices.values & (1u << (p - 1)))) continue;
                if (u->chosen && chosen && chosen != p) return false;
                unsigned winner = u->chosen ? p : chosen;
                unsigned updated = (history & u->history_keep) | u->history_set;
                PrefixCounts *out = &next[(winner << 8) | updated];

                // Count one state per legal digit, but all Phase2a choices
                // for the pending ballots, including duplicate successors.
                unsigned stable = !d;
                if (!p) stable += __builtin_popcount(choices.values) + choices.extra;
                out->states += old.states;
                out->stable += old.stable + old.states * stable;
                for (unsigned a = 0; a < 3; a++) {
                    // A promise or vote blocks earlier ballots for a. A
                    // proposal always enables a vote here, including repeats.
                    if (!((lane->replies | lane->votes) & (1u << a)))
                        out->active[a] += old.active[a] + (d ? old.states : 0);
                    if (p) out->active[a] += old.states;
                }
            }
        }
    }
    return true;
}

static Result summarize(unsigned n, unsigned *occupied) {
    PrefixCounts groups[2][GROUPS] = {0};
    if (!group_ballots(n, groups)) return (Result){.verdict = 4, .failed = 1};
    Result result = {.verdict = 1};
    *occupied = 0;
    for (unsigned k = 0; k < GROUPS; k++) {
        const PrefixCounts *g = &groups[n & 1][k];
        *occupied += g->states != 0;
        result.visited += g->states;
        result.edges += g->stable + g->active[0] + g->active[1] + g->active[2];
    }
    result.steps = result.visited + 1;
    return result;
}
