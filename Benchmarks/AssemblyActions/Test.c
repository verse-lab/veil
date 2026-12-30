/* Differential tests for the linked action and invariant routines.
   Inputs are local states and message choices. This runs no graph search. */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint64_t W;
extern W paxos_prepare(const W *, W);
extern W paxos_respond(W, W, W, W);
extern W paxos_propose(W, W, W, W);
extern W paxos_check(W, W, W, W);
extern W raft_timeout(W, W);
extern W raft_request_vote(W, W);
extern W raft_client(W, W, W);
extern W raft_leader(W, W, W);
extern W raft_conflict(W, W, W, W, W);
extern W raft_network(W, W);

static W checks;
static void check(const char *call, W got, W expected) {
    ++checks;
    if (got != expected) {
        fprintf(stderr, "case %" PRIu64 " %s returned %" PRIu64 ", expected %" PRIu64 "\n",
                checks, call, got, expected);
        exit(1);
    }
}
#define CHECK(call, expected) check(#call, (call), (expected))

static void paxos(W acceptors, W values, W ballots) {
    W *seen = calloc(ballots + 1, sizeof(W));
    if (!seen) { perror("prepare flags"); exit(2); }
    for (W b = 0; b <= ballots; ++b) {
        CHECK(paxos_prepare(seen, b), b != 0);
        seen[b] = 1;
        CHECK(paxos_prepare(seen, b), 0);
        for (W prior = 0; prior <= ballots; ++prior) {
            for (W tag = 0; tag <= 2; ++tag) {
                CHECK(paxos_respond(1, tag, b, prior), tag == 1 && b > prior);
                CHECK(paxos_respond(2, tag, b, prior), tag == 2 && b >= prior);
            }
            /* A prefix of the acceptors replied. The final responder
               reports the greatest prior ballot and the last value. */
            for (W replies = acceptors / 2; replies <= acceptors / 2 + 1; ++replies)
                for (W v = 0; v < values; ++v) {
                    W majority = 2 * replies > acceptors;
                    W matches = v == values - 1;
                    CHECK(paxos_propose(majority, prior, matches, b),
                          replies >= acceptors / 2 + 1 && (!prior || (matches && prior < b)));
                    CHECK(paxos_check(majority, !matches, prior, b),
                          prior <= b && !(majority && !matches));
                }
        }
    }
    free(seen);
}

static void raft(W servers, W limit) {
    for (W k = 0; k <= 2; ++k) {
        CHECK(raft_network(0, k), k ? 1 + (k - 1) : 0);
        CHECK(raft_network(1, k), k == 1 ? 1 + (k + 1) : 0);
    }
    for (W r = 0; r <= 2; ++r) {
        for (W k = 0; k <= 2; ++k)
            CHECK(raft_request_vote(r, k), r == 1 ? (k < 2 ? k + 1 : 2) : 0);
        for (W votes = 0; votes <= servers; ++votes)
            CHECK(raft_leader(r, votes, servers), r == 1 && votes * 2 > servers ? 2 : 0);
        W counts[] = {0, 1, limit ? limit - 1 : 0, limit, INT64_MAX};
        for (size_t j = 0; j < sizeof(counts) / sizeof(*counts); ++j) {
            W c = counts[j];
            CHECK(raft_client(r, c, limit), r == 2 && c < limit ? c + 1 : 0);
        }
        for (W t = 0; t < 3; ++t) {
            CHECK(raft_timeout(r, t), r != 2 && t + 1 < 3 ? t + 1 : 0);
            for (W other = 0; other <= 2; ++other)
                for (W u = 0; u < 3; ++u)
                    for (W bad = 0; bad <= 1; ++bad)
                        CHECK(raft_conflict(r, other, t, u, bad), bad || (r == 2 && other == 2 && t == u));
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 6) {
        fprintf(stderr, "usage: %s ACCEPTORS VALUES BALLOTS SERVERS MAX_CLIENT_REQUESTS\n", argv[0]);
        return 2;
    }
    W a[5];
    for (int i = 0; i < 5; ++i) {
        const char *s = argv[i+1];
        char *end;
        errno = 0;
        a[i] = strtoull(s, &end, 10);
        if (errno || *s < '0' || *s > '9' || *end || a[i] > INT64_MAX || (i < 4 && !a[i])) {
            fprintf(stderr, "invalid parameter %s\n", s);
            return 2;
        }
    }
    paxos(a[0], a[1], a[2]);
    raft(a[3], a[4]);
    printf("Passed %" PRIu64 " action and invariant checks.\n", checks);
}
