// Only for -DTEST_AUDIT, a single complete FIFO search. Replay ordinary
// bitmap deduplication alongside the first-discovery filter. Keep the queue
// as well, so that a dropped or reordered range cannot escape the audit.
static uint64_t *audit_seen;
static State *audit_queue;
static unsigned audit_head, audit_tail;
static PrefixCounts audit_histogram[GROUPS];

static void audit_error(State s, const char *reason) {
    fprintf(stderr, "Paxos audit failed at state %" PRIu32 ": %s\n", s, reason);
    abort();
}

// Read the packed digits from highest to lowest. The first vote by a
// member of a responder set determines that set's latest proposal value.
// This calculation uses neither the Local history updates nor proposals[].
static unsigned audit_group(State s, unsigned n) {
    unsigned history = 0, chosen = 0;
    for (unsigned b = n; b-- > 0;) {
        unsigned d = get(s, b);
        if (d >= RADIX) audit_error(s, "invalid ballot digit");
        if (d < 9) continue;
        unsigned value = 1 + (d - 9) / 32, votes = (d - 9) & 7;
        if (__builtin_popcount(votes) >= 2) {
            if (chosen && chosen != value) audit_error(s, "inconsistent chosen values");
            chosen = value;
        }
        for (unsigned q = 0; q < 4; q++) {
            unsigned members = q == 3 ? 7 : quorums[q];
            if ((votes & members) && !(history & (3u << (2 * q))))
                history |= value << (2 * q);
        }
    }
    return (chosen << 8) | history;
}

static void audit_actions(Entry x, unsigned n, Actions row) {
    State s = key(x);
    if (!audit_seen) {
        size_t capacity = 1;
        for (unsigned i = 0; i < n; i++) capacity *= RADIX;
        audit_queue = malloc(capacity * sizeof(*audit_queue));
        audit_seen = calloc((size_t)1 << (BITS * n - 6), sizeof(*audit_seen));
        if (!audit_queue || !audit_seen) fail("audit allocation");
        audit_queue[audit_tail++] = 0;
        audit_seen[0] = 1;
    }
    if (audit_head == audit_tail || audit_queue[audit_head++] != s)
        audit_error(s, "unexpected FIFO order");

    Expansion raw;
    expand(s, n, &raw);
    if (raw.failed != row.failed) audit_error(s, "different invariant flags");
    if (raw.failed) audit_error(s, "expected a complete safe search");
    PrefixCounts *g = &audit_histogram[audit_group(s, n)];
    g->states++;
    uint64_t remaining = row.discoveries;
    unsigned count = 0;
    for (unsigned i = 0; i < raw.count; i++) {
        const Edge *e = &raw.edges[i];
        unsigned label = e->label;
        count += e->copies;
        if ((label >= 1 && label <= n) || (label >= 21 && label <= 20 + n))
            g->stable += e->copies;
        else if ((label >= 10 && label <= 12) || (label >= 30 && label <= 32))
            g->active[label % 10] += e->copies;
        else
            audit_error(s, "unknown action label");

        State y = e->state;
        uint64_t bit = UINT64_C(1) << (y & 63);
        uint64_t *word = &audit_seen[y >> 6];
        if (*word & bit) continue;
        *word |= bit;
        audit_queue[audit_tail++] = y;
        if (!remaining) audit_error(s, "missing first discovery");
        unsigned pos = __builtin_ctzll(remaining);
        if (pos >= MAX_EDGES || key(successor(x, pos, row.enabled)) != y)
            audit_error(s, "wrong first discovery");
        remaining &= remaining - 1;
    }
    if (remaining) audit_error(s, "extra first discovery");
    if (count != row.edges) audit_error(s, "different transition count");
}

static void audit_groups(unsigned n) {
    if (!audit_seen || audit_head != audit_tail) audit_error(0, "unfinished FIFO");
    free(audit_queue);
    free(audit_seen);
    PrefixCounts groups[2][GROUPS] = {0};
    if (!group_ballots(n, groups)) audit_error(0, "summary reported a violation");
    for (unsigned k = 0; k < GROUPS; k++) {
        const PrefixCounts *fifo = &audit_histogram[k], *summary = &groups[n & 1][k];
        if (fifo->states != summary->states || fifo->stable != summary->stable ||
            fifo->active[0] != summary->active[0] || fifo->active[1] != summary->active[1] ||
            fifo->active[2] != summary->active[2]) {
            fprintf(stderr, "Paxos audit failed in group %u: FIFO and summary disagree\n", k);
            abort();
        }
    }
}
