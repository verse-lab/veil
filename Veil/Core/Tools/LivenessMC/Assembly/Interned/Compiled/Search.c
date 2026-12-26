/* The assembly owns DFS, pending work, rechecks, and the exploration count.
   This adapter allocates their storage and supplies one row per EXPAND. */
#ifndef VEIL_LASSO_API
#include "../Prune/Drive.h"
#include "Api.h"
#endif
#include <stdlib.h>
#include <string.h>

Word lasso_cross(Pass *);

/* Capture and restart read the first four words of each vertex. The hash is
   Lean's scrambled product hash, which determines candidate root order. */
typedef struct { Word status, generation, hash, link, id; } VeilCell;
enum { VEIL_PAGE = 256 };
_Static_assert(offsetof(VeilCell, id) == 32, "vertex layout");

typedef struct VeilBatches {
    struct VeilBatches *previous;
    Pending *headers;
    Word **saved;
    size_t size;
} VeilBatches;

typedef struct {
    Search search;
    VeilCell **pages;
    size_t numPages, vertices;
    Word **roots;
    Live *live;
    Word *open;
    Edge *edges;
    Word *marks;
    size_t edgeSlots;
    Item *row;
    size_t rowSlots;
    VeilBatches *batches;
} VeilWorkspace;

static const char veil_no_room[] = "Lasso assembly could not grow its search workspace";

/* Bound byte offsets even when the allocator would permit a larger array. */
static size_t veil_slots(size_t n, size_t stride) {
    size_t capacity = 64;
    while (capacity < n && capacity <= PTRDIFF_MAX / 2) capacity *= 2;
    return capacity < n || capacity > PTRDIFF_MAX / stride ? 0 : capacity;
}

/* Pages never move. Edges, live entries, and queued roots keep pointers to
   the same status words even if the table grows during a model call. */
static const char *veil_cell(VeilWorkspace *w, Word id, Word hash, Word **result) {
    if (id > w->vertices) return "Lasso assembly received a non-contiguous product ID";
    size_t page = id / VEIL_PAGE;
    if (id == w->vertices) {
        if (page == w->numPages) {
            size_t n = veil_slots(page + 1, sizeof(*w->pages));
            if (!n) return veil_no_room;
            VeilCell **pages = realloc(w->pages, n * sizeof(*pages));
            if (!pages) return veil_no_room;
            w->pages = pages;
            w->numPages = n;
        }
        if (id % VEIL_PAGE == 0) {
            w->pages[page] = calloc(VEIL_PAGE, sizeof(VeilCell));
            if (!w->pages[page]) return veil_no_room;
        }
        w->pages[page][id % VEIL_PAGE] = (VeilCell){.id = id, .hash = hash};
        ++w->vertices;
    }
    VeilCell *v = &w->pages[page][id % VEIL_PAGE];
    if (v->hash != hash) return "Lasso assembly received inconsistent product hashes";
    *result = &v->status;
    return NULL;
}

static Word veil_product_id(const Word *status) {
    return ((const VeilCell *)status)->id;
}

/* Between calls the checker can push at most one more vertex before
   requesting its expansion. Grow all three stacks at that boundary. */
static int veil_stacks(VeilWorkspace *w, int cross) {
    Pass *p = &w->search.pass;
    if (w->live && p->next < p->liveEnd) return 1;
    size_t n = veil_slots(p->liveSize + 1, sizeof(Frame));
    if (!n) return 0;
    Frame *base = malloc(n * sizeof(*base));
    Live *live = malloc(n * sizeof(*live));
    Word *open = cross ? malloc(n * 3 * sizeof(Word)) : NULL;
    if (!base || !live || (cross && !open)) {
        free(base); free(live); free(open);
        return 0;
    }
    size_t height = 0, roots = 0;
    if (w->live) {
        height = p->top - p->base + 1;
        memcpy(live, w->live, p->liveSize * sizeof(*live));
        memcpy(base, p->base, height * sizeof(*base));
        for (size_t i = 0; i < height; ++i) base[i].slot = live + base[i].pos;
        if (cross) {
            roots = p->spec - w->open;
            memcpy(open, w->open, roots * sizeof(Word));
        }
    }
    free(p->base); free(w->live); free(w->open);
    p->base = base;
    p->top = height ? base + height - 1 : base;
    p->framesEnd = base + n;
    w->live = live;
    p->next = live + p->liveSize;
    p->liveEnd = live + n;
    if (cross) {
        w->open = open;
        p->cycle = (Word)open;
        p->spec = open + roots;
        p->options = (Word)(open + 3*n);
    }
    return 1;
}

/* Each frame saves the free space at its row for use when it pops. */
static int veil_rows(VeilWorkspace *w, size_t degree) {
    Pass *p = &w->search.pass;
    if (w->edges && degree <= p->capacity) return 1;
    size_t used = w->edgeSlots - p->capacity;
    if (degree > PTRDIFF_MAX - used) return 0;
    size_t n = veil_slots(used + degree, sizeof(Edge));
    if (!n) return 0;
    Edge *edges = malloc(n * sizeof(Edge));
    Word *marks = malloc(n * sizeof(Word));
    if (!edges || !marks) {
        free(edges); free(marks);
        return 0;
    }
    if (w->edges) {
        memcpy(edges, w->edges, used * sizeof(Edge));
        memcpy(marks, w->marks, used * sizeof(Word));
        for (Frame *f = p->base; f <= p->top; ++f) {
            size_t offset = f->edges - w->edges;
            f->edges = edges + offset;
            f->marks = marks + offset;
            f->capacity = n - offset;
        }
        for (Live *v = w->live; v < p->next; ++v)
            if (v->edges) v->edges = edges + (v->edges - w->edges);
    }
    free(w->edges); free(w->marks);
    w->edges = edges;
    w->marks = marks;
    w->edgeSlots = n;
    p->edges = edges + used;
    p->marks = marks + used;
    p->capacity = n - used;
    return 1;
}

/* Before the next EXPAND, captures can only remove disjoint suffixes
   of the current live stack. Reserve that many records and root words.
   Older arenas stay put because queued batches may still refer to them. */
static int veil_pending(VeilWorkspace *w) {
    Search *s = &w->search;
    size_t live = s->pass.liveSize;
    if (s->maxSlice < live) {
        size_t n = veil_slots(live, 3 * sizeof(Word *));
        if (!n || n >= (1ULL << 58)) return 0;
        free(s->buckets);
        s->buckets = calloc(3*n, sizeof(*s->buckets));
        if (!s->buckets) return 0;
        s->maxSlice = n;
    }
    if (s->fresh && (size_t)(s->freshEnd - s->fresh) >= live &&
                    (size_t)(s->savedEnd - s->saved) >= live) return 1;
    size_t n = veil_slots(w->batches ? w->batches->size + 1 : live, sizeof(Pending));
    if (!n || n < live) return 0;
    VeilBatches *b = malloc(sizeof(*b));
    if (!b) return 0;
    b->previous = w->batches;
    w->batches = b;
    b->size = n;
    b->headers = malloc(n * sizeof(*b->headers));
    b->saved = malloc(n * sizeof(*b->saved));
    if (!b->headers || !b->saved) return 0;
    s->fresh = b->headers;
    s->freshEnd = b->headers + n;
    s->saved = b->saved;
    s->savedEnd = b->saved + n;
    return 1;
}

static const char *veil_supply(VeilWorkspace *w, VeilJob *job) {
    Search *s = &w->search;
    Pass *p = &s->pass;
    Word query[] = {0, veil_product_id(p->top->slot->status), p->committed};
    const Word *data;
    size_t length;
    if (!job->query(job->ctx, query, 3, &data, &length))
        return "Lasso assembly model expansion failed";
    if (length % 4 || (length && !data)) return "Lasso assembly received a malformed row";
    size_t n = length / 4;
    if (!veil_stacks(w, job->mode != 0) || !veil_rows(w, n)) return veil_no_room;
    if (!job->mode) {
        if (p->groups && !veil_pending(w)) return veil_no_room;
        if (n > w->rowSlots) {
            size_t slots = veil_slots(n, sizeof(Item));
            if (!slots) return veil_no_room;
            Item *row = realloc(w->row, slots * sizeof(Item));
            if (!row) return veil_no_room;
            w->row = row;
            w->rowSlots = slots;
        }
        s->input = w->row;
        s->rowCount = n;
    } else {
        p->top->size = n;
    }
    for (size_t i = 0; i < n; ++i, data += 4) {
        Word *target;
        const char *err = veil_cell(w, data[0], data[1], &target);
        if (err) return err;
        if (data[3] >> job->markCount) return "Lasso assembly received an out-of-range mark";
        if (!job->mode) {
            w->row[i] = (Item){target, data[2], data[3]};
        } else {
            p->edges[i] = (Edge){target, 0};
            p->marks[i] = data[3];
        }
    }
    return NULL;
}

static const char *veil_read_hit(VeilWorkspace *w, VeilJob *job) {
    Pass *p = &w->search.pass;
    /* Streett completes at the closing frame. Dijkstra detects a hit
       on a back edge, so the SCC starts at its last open root. */
    size_t first = p->top->pos;
    if (job->mode) {
        if (p->spec == w->open) return "Lasso assembly returned an empty Dijkstra root stack";
        first = p->spec[-3];
    }
    if (first >= p->liveSize) return "Lasso assembly returned an invalid component";
    job->stemLen = p->top - p->base + 1;
    job->sccLen = p->liveSize - first;
    job->stem = malloc(job->stemLen * sizeof(Word));
    job->scc = malloc(job->sccLen * sizeof(Word));
    if (!job->stem || !job->scc) return veil_no_room;
    for (size_t i = 0; i < job->stemLen; ++i)
        job->stem[i] = veil_product_id(p->base[i].slot->status);
    for (size_t i = 0; i < job->sccLen; ++i)
        job->scc[i] = veil_product_id(w->live[first+i].status);
    job->committed = p->committed;
    job->selected = p->selection;
    return NULL;
}

static const char *veil_search_body(VeilWorkspace *w, VeilJob *job) {
    Search *s = &w->search;
    Pass *p = &s->pass;
    if (job->mode > 2 || job->markCount >= 64 ||
        job->numRoots > PTRDIFF_MAX / (2 * sizeof(Word)) ||
        (job->numRoots && !job->roots) || !job->query)
        return "Lasso assembly received an invalid search descriptor";
    Word cycle = (Word)1 << job->markCount;
    p->full = cycle - 1;
    if (!job->mode) {
        if (job->cycleMask != cycle || job->optionCount > 64 ||
            job->groupCount > PTRDIFF_MAX / sizeof(Word) ||
            job->specWords != 2 * job->optionCount + job->groupCount ||
            (job->specWords && !job->spec))
            return "Lasso assembly received an invalid fairness descriptor";
        p->cycle = cycle;
        p->full |= cycle;
        p->spec = job->spec;
        p->options = job->optionCount;
        p->groups = job->groupCount;
        p->allOptions = job->allOptions;
    }
    if (!veil_stacks(w, job->mode != 0) || !veil_rows(w, 0)) return veil_no_room;
    w->roots = malloc((job->numRoots ? job->numRoots : 1) * sizeof(Word *));
    if (!w->roots) return veil_no_room;
    for (size_t i = 0; i < job->numRoots; ++i) {
        const char *err = veil_cell(w, job->roots[2*i], job->roots[2*i+1], &w->roots[i]);
        if (err) return err;
    }
    p->root = w->roots;
    p->rootsEnd = w->roots + job->numRoots;
    for (;;) {
        Word event = job->mode ? lasso_cross(p) : lasso_drive(s);
        if (event == EXPAND) {
            if (!p->explored) return "Lasso assembly exploration count overflow";
            const char *err = veil_supply(w, job);
            if (err) return err;
            continue;
        }
        if (event != EMPTY && event != FOUND)
            return "Lasso assembly exhausted its search workspace";
        job->vertices = w->vertices;
        job->count = p->explored;
        job->first = job->mode ? p->explored : s->first;
        job->found = event == FOUND;
        return job->found && job->mode != 1 ? veil_read_hit(w, job) : NULL;
    }
}

static const char *veil_run_search(VeilJob *job) {
    VeilWorkspace w = {0};
    const char *err = veil_search_body(&w, job);
    for (size_t i = 0; i * VEIL_PAGE < w.vertices; ++i) free(w.pages[i]);
    while (w.batches) {
        VeilBatches *prev = w.batches->previous;
        free(w.batches->headers); free(w.batches->saved);
        free(w.batches);
        w.batches = prev;
    }
    free(w.pages); free(w.roots); free(w.search.pass.base);
    free(w.live); free(w.open); free(w.edges); free(w.marks);
    free(w.search.buckets); free(w.row);
    return err;
}

static void veil_free_search(VeilJob *job) {
    free(job->stem);
    free(job->scc);
    free(job->loop);
}
