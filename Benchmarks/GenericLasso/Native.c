#include "Prune.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef struct { Word status, generation, hash, link; } Vertex;
typedef struct { Word first, explored, digest, anchor, members, committed, options; } Result;

static Word clock_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return 1000000000ULL * t.tv_sec + t.tv_nsec;
}

static Result run(Word mode, Word n) {
    Vertex *vertices = calloc(n,sizeof(Vertex));
    Live *live = malloc((n+1)*sizeof(Live));
    Frame *frames = malloc((n+1)*sizeof(Frame));
    Edge *edges = malloc(3*(n+1)*sizeof(Edge));
    Word *marks = malloc(3*(n+1)*sizeof(Word));
    Word **buckets = calloc(3*n,sizeof(Word *));
    Word **saved = malloc(2*n*sizeof(Word *));
    if (!vertices || !live || !frames || !edges || !marks || !buckets || !saved) abort();
    // Exactly two nested failures are possible for these four graph families.
    Pending nodes[2], *head = NULL, **tail = &head;
    Word gen = 0, used = 0, slots = 0, *root = &vertices[0].status;
    const Word spec[] = {1,1, 2,2, 4,4, 8,8, 3,12};
    Pass p = {
        .root = &root, .rootsEnd = &root+1,
        .base = frames, .top = frames, .framesEnd = frames+n+1,
        .next = live, .liveEnd = live+n+1, .edges = edges, .marks = marks,
        .capacity = 3*(n+1), .cycle = 1, .full = 1,
        .spec = spec, .options = 4, .groups = 2, .allOptions = 15
    };
    Result result = {0};
    for (;;) {
        Word ev = lasso_pass(&p);
        Frame *f = p.top;
        if (ev == EXPAND) {
            Vertex *src = (Vertex *)f->slot->status;
            Word q = src - vertices;
            Word hash = q ^ (q >> 32);
            src->hash = hash ^ (hash >> 16);
            Word dest[3], label[3] = {15, 15, 15}, count = 3;
            if (mode == 0) {
                dest[0] = q+1; dest[1] = q+7; dest[2] = q+97;
            } else {
                dest[0] = q+1 == n ? 0 : q+1;
                dest[1] = (q*12347 + 17) % n; dest[2] = (q*6271 + 1) % n;
                if (mode == 2) { label[1] = 12; label[2] = 3; }
                if (mode == 3) { label[0] = q%2 ? 10 : 5; count = 1; }
            }
            Item input[3];
            Word j = 0;
            for (Word i = 0; i < count; ++i)
                if (dest[i] < n && (label[i] & p.committed) == p.committed)
                    input[j++] = (Item){&vertices[dest[i]].status,label[i]*17,0};
            result.digest = result.digest * 1000003 + q*8 + j;
            if (j > p.capacity) abort();
            f->size = lasso_filter(input,j,p.edges,p.marks,gen);
        } else if (ev == PENDING) {
            Word len = p.next - f->slot;
            if (slots >= 2 || used+len > 2*n) abort();
            Pending *fresh = nodes+slots++;
            Word width = 1;
            while (width < len*4/3) width *= 2;
            lasso_capture(f->slot,len,buckets,width-1,saved+used,fresh);
            used += len;
            tail = lasso_offer(tail,fresh,p.committed,p.selection);
        } else {
            if (!gen) result.first = p.explored;
            if (ev == EMPTY) {
                Candidate next = lasso_next(&head);
                if (next.component) {
                    lasso_restart(&p,next.component,next.regions,++gen);
                    tail = &head;
                    continue;
                }
            } else if (ev == FOUND) {
                result.anchor = 1 + ((Vertex *)f->slot->status - vertices);
                result.members = p.next - f->slot;
                result.committed = p.committed;
                result.options = p.selection;
            } else abort();
            result.explored = p.explored;
            break;
        }
    }
    free(vertices); free(live); free(frames); free(edges);
    free(marks); free(buckets); free(saved);
    return result;
}

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    Word mode = strtoull(argv[1],NULL,10), n = strtoull(argv[2],NULL,10);
    if (!n || n > 100000000 || mode > 3) return 1;
    Word start = clock_ns();
    Result r = run(mode,n);
    Word elapsed = clock_ns()-start;
    printf("%"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n",
           elapsed,r.first,r.explored,r.digest,r.anchor,r.members,r.committed,r.options);
    return 0;
}
