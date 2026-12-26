#include "Prune.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

// Small synthetic graphs for checking candidate order and early success.
enum { MAX_N = 47, MAX_EDGES = MAX_N * 5, MAX_WORK = MAX_N * 16 };
typedef struct { Word status, generation; } Vertex;

static Word draw(Word x) { return (x * 1103515245 + 12345) % 2147483648ULL; }
static Word id(Vertex *vertices, Word *cell) { return (Vertex *)cell - vertices; }
static void put(Word v) { printf(" %" PRIu64, v); }

// For Nat IDs below 2^16, Lean's bucket hash is the ID. Insertion
// prepends in each bucket and toList visits the buckets in order.
static void capture(Vertex *v, Pending *fresh, Live *start, Live *end, Word **roots) {
    Word size = end - start, capacity = 1;
    while (capacity < size * 4 / 3) capacity *= 2;
    Word **p = roots;
    for (Word i = 0; i < capacity; ++i) {
        for (Live *l = end; l > start;) {
            --l;
            if (id(v,l->status) % capacity == i) *p++ = l->status;
        }
    }
    assert(p == roots + size);
    fresh->roots = roots;
    fresh->end = p;
}

static void trial(Word seed) {
    Word n = 1 + seed % MAX_N, k = seed / 7 % 4;
    Vertex v[MAX_N] = {0};
    Word *roots[] = {&v[0].status,&v[n/2].status,&v[0].status,&v[n-1].status,&v[draw(seed)%n].status};
    Live live[MAX_N];
    Frame frames[MAX_N];
    Edge edges[MAX_EDGES];
    Word marks[MAX_EDGES], spec[] = {1,1, 2,2, 4,4, 8,8, 3,12};
    Word order[MAX_WORK*2], *saved[MAX_WORK];
    Word first = 0, generation = 0, slots = 0, used = 0;
    Pending nodes[MAX_WORK], *head = NULL, **tail = &head;
    Pass p = {
        .root = roots, .rootsEnd = roots + (seed % 12 == 0 ? 0 : 5),
        .base = frames, .top = frames, .framesEnd = frames+n,
        .next = live, .liveEnd = live+n, .edges = edges, .marks = marks, .capacity = 5*n,
        .cycle = 1ULL << k, .full = (2ULL << k)-1,
        .spec = spec, .options = 4, .groups = 2, .allOptions = 15
    };
    for (;;) {
        Word ev = lasso_pass(&p);
        assert(ev == p.phase && p.explored <= MAX_WORK);
        Frame *f = p.top;
        if (ev == EXPAND) {
            Word q = id(v,f->slot->status);
            assert(q < n && v[q].generation == generation);
            order[2*p.explored-2] = p.committed;
            order[2*p.explored-1] = q;
            Item input[5];
            Word x = draw(seed*131+q), count = (x/8)%6, j = 0;
            for (Word i = 0; i < count; ++i) {
                x = draw(x);
                Word bits = x/16384%256;
                if ((bits & p.committed) == p.committed)
                    input[j++] = (Item){&v[x/256%n].status,bits,x/16%p.cycle};
            }
            assert(j <= p.capacity);
            f->size = lasso_filter(input,j,p.edges,p.marks,generation);
        } else if (ev == PENDING) {
            Word len = p.next - f->slot;
            assert(slots < MAX_WORK && used + len <= MAX_WORK);
            Pending *fresh = nodes + slots++;
            capture(v,fresh,f->slot,p.next,saved+used);
            used += len;
            tail = lasso_offer(tail,fresh,p.committed,p.selection);
        } else {
            assert(ev == EMPTY || ev == FOUND);
            if (!generation) first = p.explored;
            if (ev == EMPTY) {
                Candidate next = lasso_next(&head);
                if (next.component) {
                    assert(p.liveSize == 0 && p.top == p.base && p.next == live && p.edges == edges);
                    ++generation;
                    p.root = next.component->roots;
                    p.rootsEnd = next.component->end;
                    p.committed = next.regions;
                    for (Word **r = p.root; r < p.rootsEnd; ++r) {
                        Vertex *vertex = (Vertex *)*r;
                        vertex->generation = generation;
                        vertex->status = 0;
                    }
                    tail = &head;
                    continue;
                }
            }
            printf("%" PRIu64,seed);
            put(first); put(p.explored);
            for (Word i = 0; i < 2*p.explored; ++i) put(order[i]);
            if (ev == FOUND) {
                put(103); put(id(v,f->slot->status)); put(p.committed); put(p.selection);
                for (Live *l = f->slot; l < p.next; ++l) {
                    put(105); put(id(v,l->status));
                    for (Word j = 0; j < l->size; ++j) put(id(v,l->edges[j].status));
                }
            }
            putchar('\n');
            return;
        }
    }
}

int recheck(int argc, char **argv) {
    Word count = argc == 2 ? strtoull(argv[1],NULL,10) : 1024;
    for (Word i = 0; i < count; ++i) trial(i);
    return 0;
}
