/* The assembly owns DFS, pending work, rechecks, and the exploration count.
   This adapter allocates their storage and supplies one row per EXPAND. */
#ifndef VEIL_LASSO_API
#include "../Prune/Drive.h"
#include "Api.h"
#endif

Word lasso_cross(Pass *);

/* Capture and restart read the first four words of each vertex. The hash is
   Lean's scrambled product hash, which determines candidate root order. */
typedef struct { Word status, generation, hash, link, id; } VeilCell;
enum { VEIL_PAGE = 256 };
_Static_assert(offsetof(VeilCell, status) == 0 && offsetof(VeilCell, generation) == 8 &&
               offsetof(VeilCell, hash) == 16 && offsetof(VeilCell, link) == 24 &&
               offsetof(VeilCell, id) == 32, "assembly vertex layout");

/* For a dense prefix of pairs, path ID = system ID. Store only the
   property alongside the cell. The first gap or second property ends
   the prefix permanently. All later pairs keep both keys and link
   into a list per system, including systems already in the prefix.
   Neither insertion nor the switch moves a live status pointer. */
typedef struct {
    VeilCell cell;
    Word property;
} VeilPairCell;

typedef struct VeilExtraPair {
    VeilPairCell pair;
    Word system;
    struct VeilExtraPair *next;
} VeilExtraPair;

_Static_assert(offsetof(VeilPairCell, cell) == 0 && offsetof(VeilPairCell, property) == 40 &&
               sizeof(VeilPairCell) == 48, "dense product layout");
_Static_assert(offsetof(VeilExtraPair, pair) == 0 && offsetof(VeilExtraPair, system) == 48 &&
               offsetof(VeilExtraPair, next) == 56 && sizeof(VeilExtraPair) == 64,
               "overflow product layout");

typedef struct {
    void **pages;
    size_t capacity;
} VeilPages;

struct VeilProducts {
    VeilPages direct, heads, extra;
    size_t prefix, count;
};

typedef struct VeilBatches {
    struct VeilBatches *previous;
    Pending *headers;
    Word **saved;
    size_t size;
} VeilBatches;

typedef struct {
    Search search;
    VeilPages cells;
    size_t vertices;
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

/* A later branch can start with high system IDs. Allocate the pages
   themselves only for the IDs reached in this branch. */
static void *veil_page(VeilPages *storage, size_t page, size_t stride) {
    if (page >= storage->capacity) {
        size_t n = veil_slots(page + 1, sizeof(void *));
        if (!n) return NULL;
        void **pages = realloc(storage->pages, n * sizeof(void *));
        if (!pages) return NULL;
        for (size_t i = storage->capacity; i < n; ++i) pages[i] = NULL;
        storage->pages = pages;
        storage->capacity = n;
    }
    if (!storage->pages[page]) storage->pages[page] = calloc(VEIL_PAGE, stride);
    return storage->pages[page];
}

static void veil_free_pages(VeilPages *storage) {
    for (size_t i = 0; i < storage->capacity; ++i) free(storage->pages[i]);
    free(storage->pages);
}

static VeilPairCell *veil_direct_pair(const VeilProducts *p, Word id) {
    VeilPairCell *page = p->direct.pages[id / VEIL_PAGE];
    return &page[id % VEIL_PAGE];
}

static VeilPairCell *veil_pair_by_id(const VeilProducts *p, Word id) {
    if (id >= p->count) return NULL;
    if (id < p->prefix) return veil_direct_pair(p, id);
    id -= p->prefix;
    VeilExtraPair *page = p->extra.pages[id / VEIL_PAGE];
    return &page[id % VEIL_PAGE].pair;
}

static Word veil_pair_system(const VeilProducts *p, const VeilPairCell *v) {
    return v->cell.id < p->prefix ? v->cell.id : ((const VeilExtraPair *)v)->system;
}

static VeilPairCell *veil_find_pair(const VeilProducts *p, Word system, Word property) {
    if (system < p->prefix) {
        VeilPairCell *v = veil_direct_pair(p, system);
        if (v->property == property) return v;
    }
    size_t i = system / VEIL_PAGE;
    if (i >= p->heads.capacity) return NULL;
    VeilExtraPair **page = p->heads.pages[i];
    VeilExtraPair *v = page ? page[system % VEIL_PAGE] : NULL;
    while (v && v->pair.property != property) v = v->next;
    return v ? &v->pair : NULL;
}

static const char *veil_pair_cell(VeilProducts *p, const Word *key, Word **result) {
    Word system = key[0], property = key[1], hash = key[2];
    VeilPairCell *v = veil_find_pair(p, system, property);
    if (!v) {
        if (p->count >= PTRDIFF_MAX / sizeof(VeilExtraPair)) return veil_no_room;
        VeilPairCell pair = {.cell = {.id = p->count, .hash = hash}, .property = property};
        if (p->count == p->prefix && system == p->prefix) {
            VeilPairCell *page = veil_page(&p->direct, system / VEIL_PAGE, sizeof(*page));
            if (!page) return veil_no_room;
            v = &page[system % VEIL_PAGE];
            *v = pair;
            ++p->prefix;
        } else {
            VeilExtraPair **heads = veil_page(&p->heads, system / VEIL_PAGE, sizeof(*heads));
            if (!heads) return veil_no_room;
            size_t i = p->count - p->prefix;
            VeilExtraPair *page = veil_page(&p->extra, i / VEIL_PAGE, sizeof(*page));
            if (!page) return veil_no_room;
            VeilExtraPair *x = &page[i % VEIL_PAGE];
            *x = (VeilExtraPair){.pair = pair, .system = system, .next = heads[system % VEIL_PAGE]};
            heads[system % VEIL_PAGE] = x;
            v = &x->pair;
        }
        ++p->count;
    }
    if (v->cell.hash != hash) return "Lasso assembly received inconsistent product hashes";
    *result = &v->cell.status;
    return NULL;
}

static const char *veil_cell(VeilWorkspace *w, VeilProducts *products, const Word *key, Word **result) {
    if (products) return veil_pair_cell(products, key, result);
    Word id = key[0], hash = key[1];
    if (id > w->vertices) return "Lasso assembly received a non-contiguous product ID";
    VeilCell *page = veil_page(&w->cells, id / VEIL_PAGE, sizeof(*page));
    if (!page) return veil_no_room;
    VeilCell *v = &page[id % VEIL_PAGE];
    if (id == w->vertices) {
        *v = (VeilCell){.id = id, .hash = hash};
        ++w->vertices;
    }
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
    Word *status = p->top->slot->status;
    Word query[4] = {0};
    size_t keys = job->products ? 2 : 1;
    if (job->products) {
        const VeilPairCell *source = (const VeilPairCell *)status;
        query[1] = veil_pair_system(job->products, source);
        query[2] = source->property;
    } else {
        query[1] = veil_product_id(status);
    }
    query[1 + keys] = p->committed;
    size_t width = keys + 3; /* key, scrambled hash, options, marks */
    const Word *data;
    size_t length;
    if (!job->query(job->ctx, query, keys + 2, &data, &length))
        return "Lasso assembly model expansion failed";
    if (length % width || (length && !data)) return "Lasso assembly received a malformed row";
    size_t n = length / width;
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
    for (size_t i = 0; i < n; ++i, data += width) {
        Word *target;
        const char *err = veil_cell(w, job->products, data, &target);
        if (err) return err;
        Word marks = data[width - 1];
        if (marks >> job->markCount) return "Lasso assembly received an out-of-range mark";
        if (!job->mode) {
            w->row[i] = (Item){target, data[width - 2], marks};
        } else {
            p->edges[i] = (Edge){target, 0};
            p->marks[i] = marks;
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
    size_t rootWidth = job->products ? 3 : 2;
    if (job->mode > 2 || (job->mode && job->products) || job->markCount >= 64 ||
        job->numRoots > PTRDIFF_MAX / (rootWidth * sizeof(Word)) ||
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
        const char *err = veil_cell(w, job->products, job->roots + rootWidth*i, &w->roots[i]);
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
        job->vertices = job->products ? job->products->count : w->vertices;
        job->count = p->explored;
        job->first = job->mode ? p->explored : s->first;
        job->found = event == FOUND;
        return job->found && job->mode != 1 ? veil_read_hit(w, job) : NULL;
    }
}

static const char *veil_run_search(VeilJob *job) {
    VeilWorkspace w = {0};
    const char *err = veil_search_body(&w, job);
    veil_free_pages(&w.cells);
    while (w.batches) {
        VeilBatches *prev = w.batches->previous;
        free(w.batches->headers); free(w.batches->saved);
        free(w.batches);
        w.batches = prev;
    }
    free(w.roots); free(w.search.pass.base);
    free(w.live); free(w.open); free(w.edges); free(w.marks);
    free(w.search.buckets); free(w.row);
    return err;
}

static void veil_free_search(VeilJob *job) {
    if (job->products) {
        veil_free_pages(&job->products->heads);
        veil_free_pages(&job->products->direct);
        veil_free_pages(&job->products->extra);
    }
    free(job->stem);
    free(job->scc);
    free(job->loop);
}
