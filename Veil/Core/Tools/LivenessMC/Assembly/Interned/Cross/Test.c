#include "../Pass.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { Word root, acc, entry; } Root;
typedef struct { Root *top; Word found; } Updated;
Updated lasso_cross_update(Root *, Root *, Word, Word, Word);
Word lasso_cross(Pass *);
_Static_assert(sizeof(Root) == 24, "Dijkstra root stride");

static Word draw(Word x) {
    return (x * 1103515245 + 12345) % 2147483648;
}

static void trial(Word seed) {
    enum { N = 47, degree = 6 };
    Word n = 1 + seed % N, k = seed / 7 % 6;
    Word status[N] = {0};
    Word *starts[] = {status, status + n/2, status, status + n - 1, status + draw(seed) % n};
    Frame frames[N];
    Live live[N];
    Edge edges[N * degree];
    Word marks[N * degree];
    Root roots[N];
    Pass p = {
        .root = starts, .rootsEnd = starts + (seed % 12 == 0 ? 0 : 5),
        .base = frames, .top = frames, .framesEnd = frames + N,
        .next = live, .liveEnd = live + N, .edges = edges, .marks = marks,
        .capacity = N * degree, .cycle = (Word)roots, .full = (1ULL << k) - 1,
        .spec = (Word *)roots, .options = (Word)(roots + N)
    };
    while (lasso_cross(&p) == EXPAND) {
        Frame *f = p.top;
        Word u = f->slot->status - status;
        Word x = draw(seed * 131 + u);
        f->size = x / 8 % 7;
        assert(f->size <= f->capacity);
        for (Word i = 0; i < f->size; ++i) {
            x = draw(x);
            Word v = x / 256 % n;
            f->edges[i] = (Edge){status + v, 0};
            f->marks[i] = (draw(seed * 7 + u * 197 + v) / 16) & p.full;
        }
    }
    assert(p.phase == EMPTY || p.phase == FOUND);
    assert(p.liveSize == (Word)(p.next - live));
    Word dead = 0;
    for (Word i = 0; i < n; ++i)
        if (status[i] == UINT64_MAX) dead |= 1ULL << i;
    printf("%"PRIu64" %"PRIu64" %"PRIu64" 100", seed, p.explored, dead);
    for (Live *v = live; v < p.next; ++v) printf(" %td", v->status - status);
    Root *top = (Root *)p.spec;
    for (Root *r = roots; r < top; ++r)
        printf(" 101 %"PRIu64" %"PRIu64" %"PRIu64, r->root, r->acc, r->entry);
    if (p.phase == FOUND) {
        assert(top > roots);
        printf(" 102 %td", p.top->slot->status - status);
        for (Frame *f = frames; f <= p.top; ++f) printf(" %td", f->slot->status - status);
        Word scc = 0;
        for (Live *v = live + top[-1].root; v < p.next; ++v)
            scc |= 1ULL << (v->status - status);
        printf(" 103 %"PRIu64, scc);
    }
    puts("");
}

int main(int argc, char **argv) {
    Root roots[] = {{0, 0, 32}, {1, 1, 2}, {3, 4, 8}};
    Updated x = lasso_cross_update(roots, roots, 0, 0, 0);
    assert(x.top == roots && !x.found);
    x = lasso_cross_update(roots, roots + 3, 0, 16, 31);
    assert(x.top == roots + 1 && x.found && roots[0].acc == 31 && roots[0].entry == 32);
    Word limit = argc > 1 ? strtoul(argv[1], NULL, 10) : 1024;
    for (Word i = 0; i < limit; ++i) trial(i);
    return 0;
}
