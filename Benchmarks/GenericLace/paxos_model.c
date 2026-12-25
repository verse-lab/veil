// Examples/TLA/Paxos.lean (see ../TLA/Paxos/LICENSE). Use the same seven
// bits per ballot as ../Paxos/paxos.c, decoding only the current state.
#include "engine.h"

typedef struct {
    unsigned digit, replies, proposal, votes, above;
} Ballot;

// Digit 0 is unopened, 1..8 contain only the promise set. Digits 9..104
// encode (proposal - 1, promises, voters) in 2, 2 and 3 bits, respectively.
// The four promise sets that cover a quorum are 011, 101, 110 and 111.
static inline Ballot decode(unsigned d, unsigned above) {
    if (d < 9) return (Ballot){d, d ? d - 1 : 0, 0, 0, above};
    unsigned fields = d - 9;
    unsigned set = (fields >> 3) & 3;
    return (Ballot){d, set ? set + 4 : 3, 1 + (fields >> 5), fields & 7, above};
}

static inline unsigned proposed(unsigned replies, unsigned proposal, unsigned votes) {
    unsigned set = replies == 3 ? 0 : replies - 4;
    return 9 + ((proposal - 1) << 5) + (set << 3) + votes;
}

static inline uint32_t replace(uint32_t state, unsigned b, unsigned digit) {
    unsigned shift = 7 * b;
    return (state & ~(127u << shift)) | (digit << shift);
}

static inline bool majority(unsigned bits) {
    return (bits & (bits - 1)) != 0;
}

// A responder's previous votes occupy one bit in each three-bit group.
// Zero means any value can be proposed, otherwise use the highest vote.
static inline unsigned required_value(const Ballot *ballots, unsigned history, unsigned responders) {
    unsigned votes = history & (responders * 0x249u);
    if (!votes) return 0;
    unsigned highest = (31u - (unsigned)__builtin_clz(votes)) / 3;
    return ballots[highest].proposal;
}

static inline __attribute__((always_inline)) void actions_for_ballots(
        unsigned n, uint32_t state, Row *out) {
    Ballot ballots[4];
    unsigned participating = 0, chosen = 0;
    for (unsigned b = n; b-- > 0;) {
        Ballot t = decode((state >> (7 * b)) & 127, participating);
        ballots[b] = t;
        // TypeOK holds by construction. Both promises and votes raise
        // maxBal, so maxVBal can never exceed maxBal for any acceptor.
        participating |= t.replies | t.votes;
        if (majority(t.votes)) chosen |= 1u << t.proposal;
    }
    out->failed = majority(chosen); // Consistency
    out->terminating = true;

    // Phase1a(b) sends a prepare once per ballot.
    for (unsigned b = 0; b < n; b++)
        if (!ballots[b].digit) lace_emit(out, 1 + b, replace(state, b, 1), 1);

    // Phase1b(a) requires a prepare strictly above maxBal[a].
    for (unsigned a = 0; a < 3; a++)
        for (unsigned b = 0; b < n; b++) {
            Ballot t = ballots[b];
            unsigned bit = 1u << a;
            if (!t.digit || ((t.above | t.replies | t.votes) & bit)) continue;
            unsigned replies = t.replies | bit;
            unsigned d = t.proposal ? proposed(replies, t.proposal, t.votes) : 1 + replies;
            lace_emit(out, 10 + a, replace(state, b, d), 1);
        }

    // Phase2a(b) selects a quorum Q and a superset, either Q or all three
    // acceptors. The alternatives remain distinct even if replies = Q.
    unsigned history = 0;
    for (unsigned b = 0; b < n; b++) {
        Ballot t = ballots[b];
        if (!t.proposal && majority(t.replies)) {
            unsigned counts[4] = {0};
            for (unsigned i = 0; i < 3; i++) {
                unsigned q = 7u ^ (1u << i);
                if ((t.replies & q) != q) continue;
                counts[required_value(ballots, history, q)]++;
                counts[required_value(ballots, history, t.replies)]++;
            }
            for (unsigned v = 1; v <= 3; v++) {
                unsigned copies = counts[0] + counts[v];
#ifdef TEST_IGNORE_PRIOR_VOTES
                copies = 1; // The same deliberate fault as ../Paxos/paxos.c.
#endif
                if (copies)
                    lace_emit(out, 21 + b, replace(state, b, proposed(t.replies, v, 0)), copies);
            }
        }
        history |= t.votes << (3 * b);
    }

    // Phase2b(a) allows b = maxBal[a], including repeated votes.
    for (unsigned a = 0; a < 3; a++)
        for (unsigned b = 0; b < n; b++) {
            Ballot t = ballots[b];
            unsigned bit = 1u << a;
            if (t.proposal && !(t.above & bit)) {
                unsigned d = t.digit + (bit & ~t.votes);
                lace_emit(out, 30 + a, replace(state, b, d), 1);
            }
        }
}

// Any two size-two quorums among three acceptors intersect. The sole
// initial state has no prepares, promises, proposals or votes.
#ifdef TEST_IGNORE_PRIOR_VOTES
void unsafe_init(Initial *out) { lace_initial(out, 0); }
void unsafe_two(uint32_t s, Row *out) { actions_for_ballots(2, s, out); }
#else
void paxos_init(Initial *out) { lace_initial(out, 0); }
void paxos_one(uint32_t s, Row *out) { actions_for_ballots(1, s, out); }
void paxos_two(uint32_t s, Row *out) { actions_for_ballots(2, s, out); }
void paxos_three(uint32_t s, Row *out) { actions_for_ballots(3, s, out); }
void paxos_four(uint32_t s, Row *out) { actions_for_ballots(4, s, out); }
#endif
