#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>

typedef uint64_t W;
typedef struct { W term, value; } Entry;
typedef struct { W status, index; } Pair;
typedef struct {
    W count, kind, sent, sender, last, index, grant, prev, prior, entries,
      first, committed, success, matched;
} Message;
typedef struct { W current, role, size, tail, voted, known, commit, next; } Row;
extern Pair raft_receive(const Message *, const Row *, const Entry *);

static Pair reference(const Message *p, const Row *q, const Entry *log) {
    if (!p->count) return (Pair){0,0};
    if (p->sent > q->current) return (Pair){1,0};
    int stale = p->sent < q->current;
    if (p->kind == 0) {
        int ok = p->last > q->tail || (p->last == q->tail && p->index >= q->size);
        int grant = !stale && ok && (!q->voted || q->voted == p->sender);
        return (Pair){grant ? 4 : 3, 0};
    }
    if (p->kind == 1) {
        if (stale || !p->grant) return (Pair){2,0};
        return (Pair){q->known ? 5 : 6, 0};
    }
    if (p->kind == 2) {
        int ok = p->prev == 0 || (p->prev <= q->size && log[p->prev-1].term == p->prior);
        if (stale || (q->role == 0 && !ok)) return (Pair){7,0};
        if (q->role == 1) return (Pair){8,0};
        if (q->role != 0 || !ok) return (Pair){0,0};
        if (!p->entries || (q->size > p->prev && log[p->prev].term == p->first)) {
            if (p->committed != q->commit) return (Pair){0,0};
            return (Pair){9,p->prev + p->entries};
        }
        if (q->size > p->prev) return (Pair){10,0};
        return (Pair){11,0};
    }
    if (stale) return (Pair){2,0};
    if (p->success) return (Pair){12,p->matched+1};
    return (Pair){13,q->next > 1 ? q->next-1 : 1};
}

static W seed = 193;
static W random_word(W max) {
    seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
    return (seed >> 32) % max;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    W n = strtoull(argv[1],0,10), seen = 0;
    Entry *log = calloc(n, sizeof(Entry));
    assert(n && log);
    for (W i=0; i<n; ++i) log[i] = (Entry){random_word(3),i};
    for (W i=0; i<50000; ++i) {
        Row q = {2, random_word(3), random_word(n+1), random_word(3),
                 random_word(n+1), random_word(2), random_word(3), random_word(n+1)};
        W prev = random_word(q.size+2);
        Message p = {random_word(5), random_word(4), i%2 ? 2 : 1+random_word(3),
                     1+random_word(n), random_word(3), random_word(n+1), random_word(2),
                     prev, random_word(3), random_word(4), random_word(3), random_word(3),
                     random_word(2), random_word(n+1)};
        if (prev && prev<=q.size && random_word(2)) p.prior = log[prev-1].term;
        if (random_word(2)) p.prev = q.size;
        Pair a = raft_receive(&p, &q, log), b = reference(&p, &q, log);
        assert(a.status == b.status && a.index == b.index);
        seen |= 1ULL << a.status;
    }
    assert(seen == (1ULL<<14)-1);
    printf("%lu log slots, 50000 receive attempts\n", n);
    free(log);
}
