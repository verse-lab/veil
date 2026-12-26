#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>

typedef uint64_t W;
typedef struct { W term, value; } Entry;
typedef struct { W status, index; } Pair;
typedef struct {
    W role, term, previous, servers;
    const W *peers;
    W count;
    const Entry *entries;
    W size;
    const Entry *old;
    W length;
} Data;

extern Pair raft_commit(const Data *, W, const Entry *);

static Pair reference(const Data *d) {
    if (d->role != 2) return (Pair){0,0};
    W best = 0;
    for (W i = 1; i <= d->size; ++i) {
        W count = 1;
        for (W j = 0; j < d->count; ++j)
            count += d->peers[j] >= i;
        if (count * 2 > d->servers) best = i;
    }
    W k = best && d->entries[best - 1].term == d->term ? best : d->previous;
    if (k > 1 && k > d->size) return (Pair){3,k};
    W decrease = k < d->length;
    for (W i = 0; i < d->length; ++i)
        if (k <= 1 || i >= k || d->old[i].term != d->entries[i].term ||
            d->old[i].value != d->entries[i].value) decrease = 1;
    return (Pair){1+decrease,k};
}

int main(int argc, char **argv) {
    assert(argc == 2);
    W n = strtoull(argv[1],0,10), *peers = malloc(n * sizeof(W));
    assert(n && peers);
    Entry log[9], old[9];
    W trials = 0, status[4] = {0};
    for (W seed = 0; seed < 120; ++seed) {
        for (W i = 0; i < 9; ++i) old[i] = log[i] = (Entry){1+(seed+i)%2,i+1};
        if (seed % 3 == 1) old[(seed/3)%9].term++;
        if (seed % 3 == 2) old[(seed/3)%9].value++;
        for (W i = 0; i+1 < n; ++i) peers[i] = (i*37+seed)%11;
        for (W len = 0; len < 10; ++len)
            for (W m = 0; m < 10; ++m) {
                Data d = {seed % 7 ? 2 : seed % 2, 1 + (seed/2)%2, (m+seed)%11, n,
                          peers, n-1, log, len, old, m};
                Pair a = raft_commit(&d, 0, log+len), b = reference(&d);
                assert(a.status == b.status && a.index == b.index);
                ++status[a.status];
                ++trials;
            }
    }
    for (W i = 0; i < 4; ++i) assert(status[i] > 0);
    printf("%lu servers, %lu commit attempts\n", n, trials);
    free(peers);
}
