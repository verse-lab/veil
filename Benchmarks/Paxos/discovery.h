// One bit per possible distinct event, in the order used by expand().
// 1a[b]  1b[a,b]  2a[b,v]  2b[a,b]. Copies and repeated votes count
// towards the edge total, but cannot give a second first discovery.
enum { REPLY = 4, PROPOSE = 16, VOTE = 28, KEY_SHIFT = 36 };
#define BIT(i) (UINT64_C(1) << (i))
#define BELOW(i) (BIT(i) - 1)
#define RANGE(i, j) (BELOW(j) ^ BELOW(i))

// The high 28 bits hold the four ballot digits. The low 36 bits select
// possible first discoveries. The last four events (acceptor 2's votes)
// can never lose priority to another vote, so their bits are implicit.
typedef uint64_t Entry;
static inline State key(Entry e) { return e >> KEY_SHIFT; }

typedef struct {
    uint64_t enabled, blocked, repeats;
    uint8_t history_keep, history_set, pending, chosen;
} Local;

typedef struct {
    uint64_t keep, set, unless_enabled;
    unsigned shift;
    State delta[RADIX];
} Event;

typedef struct { uint8_t values, extra; } Proposals;
static Local local[MAX_BALLOTS][RADIX];
static Proposals proposals[256][9];
static Event events[MAX_EDGES];

// Track the latest vote value for each of the three pairs and for the
// full set, two bits each. Zero means no prior votes. For each quorum
// the selected responders are either that pair or all available replies.
static Proposals proposal_choices(unsigned history, unsigned replies) {
    if (!majority(replies)) return (Proposals){0};
    unsigned values = 0, copies = 0;
    for (unsigned i = 0; i < 3; i++) {
        if ((quorums[i] & replies) != quorums[i]) continue;
        for (unsigned j = 0; j < 2; j++) {
            unsigned group = j && replies == 7 ? 3 : i;
            unsigned v = (history >> (2 * group)) & 3;
            values |= v ? 1u << (v - 1) : 7;
            copies += v ? 1 : 3;
        }
    }
#ifdef TEST_IGNORE_PRIOR_VOTES
    values = 7;
    copies = 3;
#endif
    return (Proposals){values, copies - __builtin_popcount(values)};
}

// After an event, retain some discovery bits, unconditionally allow
// others, and allow the remaining selected ones only if unavailable in
// the parent. See FirstDiscovery.md for the reason behind each update.
static void event(unsigned pos, unsigned b, uint64_t keep, uint64_t set, uint64_t unless) {
    uint64_t mask = BELOW(KEY_SHIFT);
    events[pos] = (Event){.keep = keep | ~mask, .set = set & mask,
                          .unless_enabled = unless & mask, .shift = BITS * b};
}

static void init_events(unsigned n) {
    for (unsigned h = 0; h < 256; h++)
        for (unsigned d = 0; d < 9; d++)
            proposals[h][d] = proposal_choices(h, table[d].replies);

    for (unsigned b = 0; b < n; b++) {
        event(b, b, ~BELOW(b + 1), 0, 0); // prepares must be in ascending order
        for (unsigned a = 0; a < 3; a++) {
            unsigned reply = REPLY + 4 * a, vote = VOTE + 4 * a;
            uint64_t my_votes = RANGE(vote, vote + 4);
            event(reply + b, b, ~BELOW(reply), my_votes, 0);
            event(PROPOSE + 3 * b + a, b, ~BELOW(PROPOSE + 3 * b), 0, 0);
            event(vote + b, b, ~BELOW(vote + 4), RANGE(reply, reply + 4) | my_votes,
                  RANGE(PROPOSE, vote));
        }
        for (unsigned d = 0; d < RADIX; d++) {
            const Ballot *t = &table[d];
            Local *u = &local[b][d];
            u->history_keep = 255;
            for (unsigned i = 0; i < 4; i++) {
                if ((i == 3 ? 7 : quorums[i]) & t->votes) {
                    u->history_keep &= ~(3u << (2 * i));
                    u->history_set |= t->proposal << (2 * i);
                }
            }
            u->chosen = majority(t->votes) ? 1u << t->proposal : 0;
            u->pending = t->proposal ? 0 : d;
            if (!d) u->enabled |= BIT(b);
            events[b].delta[d] = 1u << (BITS * b);
            for (unsigned a = 0; a < 3; a++) {
                unsigned bit = 1u << a, reply = REPLY + 4 * a, vote = VOTE + 4 * a;
                // Participation at b suppresses earlier replies and votes.
                if ((t->replies | t->votes) & bit)
                    u->blocked |= BELOW(b) * (BIT(reply) | BIT(vote));
                else if (d) u->enabled |= BIT(reply + b);
                if (t->proposal) u->enabled |= BIT(vote + b);
                if (t->votes & bit) u->repeats |= BIT(vote + b);
                events[reply + b].delta[d] = (t->add_reply[a] - d) << (BITS * b);
                events[vote + b].delta[d] = (t->add_vote[a] - d) << (BITS * b);
                events[PROPOSE + 3 * b + a].delta[d] = (t->propose[a] - d) << (BITS * b);
            }
        }
    }
}

typedef struct {
    uint64_t enabled, discoveries;
    unsigned edges, failed;
} Actions;

#ifdef KRAKEN_CONSISTENCY
extern uint64_t paxos_consistency(uint64_t votes);
#endif

static inline __attribute__((always_inline)) Actions actions(Entry entry, unsigned n) {
    uint64_t enabled = 0, blocked = 0, repeats = 0;
#ifdef KRAKEN_CONSISTENCY
    unsigned history = 0, extra = 0;
    uint64_t votes = 0;
#else
    unsigned history = 0, chosen = 0, extra = 0;
#endif
    for (unsigned b = 0; b < n; b++) {
        const Local *u = &local[b][get(key(entry), b)];
        enabled |= u->enabled;
        blocked |= u->blocked;
        repeats |= u->repeats;
#ifdef KRAKEN_CONSISTENCY
        // Digits 9..104 encode a proposal. Each value has 32 digits,
        // with the low three bits of the offset identifying its voters.
        unsigned d = get(key(entry), b);
        if (d >= 9) {
            unsigned v = (d - 9) / 32, voters = (d - 9) & 7;
            for (unsigned a = 0; a < 3; a++)
                if (voters & (1u << a)) votes |= BIT(16 * a + 4 * b + v);
        }
#else
        chosen |= u->chosen;
#endif
        Proposals p = proposals[history][u->pending];
        enabled |= (uint64_t)p.values << (PROPOSE + 3 * b);
        extra += p.extra;
        history = (history & u->history_keep) | u->history_set;
    }
    // TypeOK follows from counting every vote as participation. Check
    // Consistency before expanding the state, including on the last layer.
    uint64_t legal = enabled & ~blocked;
    uint64_t first = legal & ~repeats & (entry | ~BELOW(KEY_SHIFT));
#ifdef KRAKEN_CONSISTENCY
    return (Actions){enabled, first, extra + __builtin_popcountll(legal), paxos_consistency(votes) != 0};
#else
    return (Actions){enabled, first, extra + __builtin_popcountll(legal), majority(chosen)};
#endif
}

static inline Entry successor(Entry entry, unsigned pos, uint64_t enabled) {
    const Event *e = &events[pos];
    unsigned d = (key(entry) >> e->shift) & 127;
    Entry next = (entry & e->keep) | e->set | (~enabled & e->unless_enabled);
    return next + ((Entry)e->delta[d] << KEY_SHIFT);
}
