#include "Pass.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

// Generate the next row only when the pass requests it. Oracle.lean uses
// the same family of graphs directly with the shipped streettRunM.
static Word draw(Word x) {
    return (x * 1103515245 + 12345) % 2147483648ULL;
}

static void put(Word v) { printf(" %" PRIu64, v); }

static void trial(Word seed) {
    Word n = 1 + seed % 47, k = seed / 7 % 4;
    Word status[47] = {0}, *roots[5] = {status, status + n/2, status, status + n-1, status+draw(seed)%n};
    Live live[47];
    Frame frames[47];
    Word marks[47*5];
    Edge edges[47*5];
    // Two conjuncts of two options, one mark per option.
    Word spec[] = {1,1, 2,2, 4,4, 8,8, 3,12};
    Word fair = seed % 3 != 0, committed = fair ? seed / 29 % 16 : 0;
    Pass p = {
        .root = roots, .rootsEnd = roots + (seed % 12 == 0 ? 0 : 5),
        .base = frames, .top = frames, .framesEnd = frames + n,
        .next = live, .liveEnd = live + n, .edges = edges, .marks = marks, .capacity = 5*n,
        .cycle = 1ULL << k, .full = (2ULL << k)-1,
        .spec = spec, .options = fair*4, .groups = fair*2, .committed = committed,
        .allOptions = fair*15
    };
    Word seen[47] = {0}, numPending = 0;
    Pair pending[47 * 2];
    printf("%" PRIu64, seed);
    for (;;) {
        Word ev = lasso_pass(&p);
        assert(ev == p.phase && p.explored <= n && p.liveSize <= n);
        Frame *f = p.top;
        if (ev == EXPAND) {
            Word v = f->slot->status - status;
            assert(v < n && !seen[v] && *f->slot->status == f->pos + 1);
            seen[v] = 1;
            put(100); put(v);
            Word x = draw(seed * 131 + v);
            f->size = (x / 8) % 6;
            assert(f->size <= p.capacity);
            for (Word j = 0; j < f->size; ++j) {
                x = draw(x);
                Word t = x / 256 % n;
                p.edges[j] = (Edge){status+t, fair ? x / 16384 % 256 : 0};
                p.marks[j] = x / 16 % p.cycle;
            }
        } else if (ev == PENDING) {
            Word members = 0;
            for (Live *l = f->slot; l < p.next; ++l) members |= 1ULL << (l->status-status);
            for (Word i = 1; i < 16; i *= 2) {
                if (p.selection & i) pending[numPending++] = (Pair){members, committed | i};
            }
        } else {
            assert(ev == FOUND || ev == EMPTY);
            for (Word i = 0; i < numPending; ++i) {
                put(101); put(pending[i].first); put(pending[i].second);
            }
            put(102); put(p.explored);
            Word dead = 0;
            for (Word i = 0; i < n; ++i) if (status[i] == UINT64_MAX) dead |= 1ULL << i;
            put(dead);
            if (ev == FOUND) {
                put(103); put(f->slot->status-status);
                for (Frame *a = frames; a <= f; ++a) put(a->slot->status-status);
                put(104); put(p.selection);
                // Witness.readback uses one contiguous slice and the
                // per-vertex lengths, including zero-length rows.
                Edge *edge = f->edges;
                for (Live *l = f->slot; l < p.next; ++l) {
                    put(105); put(l->status-status);
                    assert(l->edges == edge && l->size <= (Word)(p.edges - edge));
                    for (Word i = 0; i < l->size; ++i) put((edge++)->status-status);
                }
                assert(edge == p.edges);
            }
            putchar('\n');
            return;
        }
    }
}

static void boundaries(void) {
    Word ids[257] = {0}, states[257] = {0}, size = 0;
    for (Word i = 0; i < 10000; ++i) {
        Word key = i * 19 % 257;
        Pair v = lasso_intern(ids, states, size, key);
        assert(v.first == i % 257 && v.second == (i < 257 ? i+1 : 257));
        assert(ids[key] == v.first+1 && states[v.first] == key);
        size = v.second;
    }
    Word pos[] = {0, UINT64_MAX, 1, INT64_MAX, 2};
    Edge es[] = {{pos,1}, {pos+1,2}, {pos+2,4}, {pos+3,UINT64_MAX}, {pos+4,8}};
    Pair r = lasso_scan(es, 5, INT64_MAX, UINT64_MAX);
    assert(r.first == UINT64_MAX && r.second == UINT64_MAX);
    r = lasso_scan(es, 5, 2, UINT64_MAX);
    assert(r.first == 8 && r.second == UINT64_MAX);
    r = lasso_scan(NULL, 0, 1, 123);
    assert(r.first == 123 && r.second == 0);
    Word one = 0, *root = &one;
    Frame f;
    Live slot;
    Pass p = {.root=&root, .rootsEnd=&root+1, .base=&f, .top=&f, .framesEnd=&f+1,
              .next=&slot, .liveEnd=&slot+1, .cycle=1, .full=1};
    assert(lasso_pass(&p) == EXPAND);
    f.size = 1;
    assert(lasso_pass(&p) == FULL);
}

// Neither the native call stack nor a fixed number of vertices should
// limit DFS depth. Supply a chain one edge at a time, optionally closing
// a cycle halfway back. Also run out of frames on the last push.
static void deep(Word n, int cycle, int limited) {
    Word *status = calloc(n, sizeof(*status)), *root = status;
    Frame *frames = malloc(n * sizeof(*frames));
    Live *live = malloc(n * sizeof(*live));
    Edge *edges = malloc(n * sizeof(*edges));
    Word *marks = malloc(n * sizeof(*marks));
    assert(status && frames && live && edges && marks);
    Pass p = {.root=&root, .rootsEnd=&root+1, .base=frames, .top=frames,
              .framesEnd=frames+n-limited, .next=live, .liveEnd=live+n,
              .edges=edges, .marks=marks, .capacity=n, .cycle=1, .full=1};
    for (Word i = 0; i < n-limited; ++i) {
        assert(lasso_pass(&p) == EXPAND && p.top == frames+i);
        assert(p.top->slot->status == status+i && status[i] == i+1);
        assert(p.edges == edges+i && p.capacity == n-i);
        p.top->size = (i+1 < n || cycle);
        if (p.top->size) {
            *p.edges = (Edge){status+(i+1 < n ? i+1 : n/2), 0};
            *p.marks = 0;
        }
    }
    Word result = lasso_pass(&p);
    assert(result == p.phase && p.explored == n-limited);
    if (limited) {
        assert(result == FULL && status[n-1] == 0);
    } else if (cycle) {
        assert(result == FOUND && p.top == frames+n/2 && p.next == live+n);
        for (Word i = 0; i < n; ++i) {
            assert(live[i].status == status+i && live[i].edges == edges+i && live[i].size == 1);
            assert(status[i] == (i < n/2 ? i+1 : UINT64_MAX));
        }
    } else {
        assert(result == EMPTY && p.liveSize == 0 && p.capacity == n);
        assert(p.next == live && p.edges == edges && p.marks == marks);
        for (Word i = 0; i < n; ++i) assert(status[i] == UINT64_MAX);
    }
    free(marks);
    free(edges);
    free(live);
    free(frames);
    free(status);
}

int main(int argc, char **argv) {
    boundaries();
    deep(100000, 0, 0);
    deep(100000, 1, 0);
    deep(100000, 0, 1);
    Word trials = argc == 2 ? strtoull(argv[1], NULL, 10) : 1024;
    for (Word i = 0; i < trials; ++i) trial(i);
    return 0;
}
