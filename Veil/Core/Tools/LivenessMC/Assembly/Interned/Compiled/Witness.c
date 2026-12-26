/* Translate the search result and on-demand model replies into the ABI
   of the linked Lasso path routines. A slot has two words, a BFS visit
   stamp followed by a domain tag. Domain 0 spans the first search,
   domain 1 is the accepting SCC. */
#ifndef VEIL_LASSO_API
#include "../Pass.h"
#include "../Path/Path.h"
#include "Api.h"
#endif
#include <stdlib.h>

typedef struct {
    Word *slots, **roots, **stem, **cycle;
    PathSlot *queue;
    PathEdge *order, *row;
    size_t rowCap;
} VeilPath;

static const char veil_path_space[] = "Lasso assembly could not allocate witness storage";
static const char veil_path_query[] = "Lasso assembly witness callback failed";
static const char veil_path_bad_id[] = "Lasso assembly received an unknown witness vertex";

static Word veil_path_id(const VeilPath *p, const Word *v) {
    return (Word)(v - p->slots) / 2;
}

static Word veil_path_mask(Word bits) {
    return bits >= 64 ? UINT64_MAX : (((Word)1 << bits) - 1);
}

static int veil_path_reserve(VeilPath *p, size_t count) {
    if (count <= p->rowCap) return 1;
    if (count > PTRDIFF_MAX / sizeof(PathEdge)) return 0;
    PathEdge *row = realloc(p->row, count * sizeof(PathEdge));
    if (!row) return 0;
    p->row = row;
    p->rowCap = count;
    return 1;
}

/* A recheck starts inside a pending SCC. Recover its stem from the
   original roots with the same BFS, probe and path emitter as Lean's
   bfsFindPath followed by getD [anchor]. Keep duplicate roots. */
static const char *veil_path_stem(VeilJob *job, VeilPath *p, Word *anchor) {
    if (!veil_path_reserve(p, job->numRoots)) return veil_path_space;
    for (size_t i = 0; i < job->numRoots; ++i)
        p->row[i] = (PathEdge){p->roots[i], 0, 0};

    BfsCursor b = {p->queue, p->queue, p->queue, NULL};
    Word phase = lasso_bfs(p->row, job->numRoots, &b, 0, 0, 1);
    while (phase == BFS_PROBE || phase == BFS_EXPAND) {
        if (phase == BFS_PROBE) {
            Probe hit = lasso_probe(NULL, 0, 0, 0, b.probe->target, anchor);
            phase = lasso_bfs(NULL, hit.match, &b, phase, 0, 1);
        } else {
            const Word req[] = {3, veil_path_id(p, b.head->target)};
            const Word *ids;
            size_t n;
            if (!job->query(job->ctx, req, 2, &ids, &n)) return veil_path_query;
            if (n && !ids) return veil_path_query;
            if (!veil_path_reserve(p, n)) return veil_path_space;
            for (size_t i = 0; i < n; ++i) {
                if (ids[i] >= job->vertices) return veil_path_bad_id;
                p->row[i] = (PathEdge){p->slots + 2 * ids[i], 0, 0};
            }
            phase = lasso_bfs(p->row, n, &b, phase, 0, 1);
        }
    }
    if (phase != BFS_FOUND && phase != BFS_EMPTY) return "Lasso assembly stem search failed";
    PathResult path = lasso_emit(phase == BFS_FOUND ? b.probe : NULL, p->stem, anchor);
    size_t length = (size_t)(path.end - path.first);
    Word *stem = malloc(length * sizeof(Word));
    if (!stem) return veil_path_space;
    for (size_t i = 0; i < length; ++i) stem[i] = veil_path_id(p, path.first[i]);
    free(job->stem);
    job->stem = stem;
    job->stemLen = length;
    return NULL;
}

/* Initialization is the only handoff containing the component. The
   model returns its HashSet.toList order and the combined mark count.
   Check the returned order is a permutation before exposing pointers. */
static const char *veil_path_order(VeilJob *job, VeilPath *p, Word anchor, Word *marks) {
    size_t n = job->sccLen;
    Word *req = malloc((n + 4) * sizeof(Word));
    if (!req) return veil_path_space;
    req[0] = 1;
    req[1] = job->committed;
    req[2] = job->selected;
    req[3] = anchor;
    for (size_t i = 0; i < n; ++i) {
        Word id = job->scc[i];
        if (id >= job->vertices) { free(req); return veil_path_bad_id; }
        p->slots[2 * id + 1] = 1;
        req[4 + i] = id;
    }
    const Word *data;
    size_t len;
    int ok = job->query(job->ctx, req, n + 4, &data, &len);
    free(req);
    if (!ok || !data) return veil_path_query;
    if (len != n + 1 || data[0] > 128 || !p->slots[2 * anchor + 1])
        return "Lasso assembly received an invalid witness descriptor";
    *marks = data[0];
    for (size_t i = 0; i < n; ++i) {
        Word id = data[1 + i];
        if (id >= job->vertices || !p->slots[2 * id + 1])
            return "Lasso assembly received an invalid SCC root order";
        p->slots[2 * id + 1] = 0;
        p->order[i] = (PathEdge){p->slots + 2 * id, 0, 0};
    }
    return NULL;
}

static const char *veil_path_report(VeilJob *job, VeilPath *p, Report *report, Word phase) {
    while (phase == STEM_EDGE || phase == LOOP_EDGE) {
        const Word req[] = {4, veil_path_id(p, report->cursor.head[-1]),
                             veil_path_id(p, report->cursor.target), phase == LOOP_EDGE};
        const Word *data;
        size_t len;
        if (!job->query(job->ctx, req, 4, &data, &len)) return veil_path_query;
        if (!data || len != 5 || data[0] > 1 || data[1] > 1)
            return "Lasso assembly received an invalid validation reply";
        report->present = data[0];
        report->admitted = data[1];
        report->labels = (Summary){data[2], data[3], data[4]};
        phase = lasso_report(report);
    }
    return phase == ACCEPTED ? NULL : "Lasso assembly rejected the reconstructed witness";
}

static const char *veil_path_run(VeilJob *job, VeilPath *p) {
    size_t n = job->sccLen;
    int recheck = job->committed != 0;
    size_t slots = 2 * n;
    if (recheck && slots < job->vertices + job->numRoots) slots = job->vertices + job->numRoots;
    if (slots > PTRDIFF_MAX / sizeof(PathSlot)) return veil_path_space;
    p->queue = malloc(slots * sizeof(PathSlot));
    p->slots = calloc(job->vertices, 2 * sizeof(Word));
    p->roots = malloc(job->numRoots * sizeof(Word *));
    p->order = malloc(n * sizeof(PathEdge));
    p->stem = malloc((recheck ? job->vertices + 1 : job->stemLen) * sizeof(Word *));
    if (!p->queue || !p->slots || !p->roots || !p->order || !p->stem) return veil_path_space;
    for (size_t i = 0; i < job->numRoots; ++i) {
        Word id = job->roots[2 * i];
        if (id >= job->vertices) return veil_path_bad_id;
        p->roots[i] = p->slots + 2 * id;
    }
    Word anchorId = job->stem[job->stemLen - 1], marks;
    if (anchorId >= job->vertices) return veil_path_bad_id;
    Word *anchor = p->slots + 2 * anchorId;
    const char *err = veil_path_order(job, p, anchorId, &marks);
    if (err) return err;
    if (recheck) {
        err = veil_path_stem(job, p, anchor);
        if (err) return err;
    } else {
        for (size_t i = 0; i < job->stemLen; ++i) {
            if (job->stem[i] >= job->vertices) return veil_path_bad_id;
            p->stem[i] = p->slots + 2 * job->stem[i];
        }
    }

    /* The queue and output bounds are those in Path/WitnessCapacity.
       Reset visit stamps when reusing the queue after the stem BFS. */
    for (size_t i = 0; i < n; ++i) {
        p->order[i].target[0] = 0;
        p->order[i].target[1] = 1;
    }
    if (n + 1 > (PTRDIFF_MAX / sizeof(Word *)) / (marks + 2)) return veil_path_space;
    p->cycle = malloc((n + 1) * (marks + 2) * sizeof(Word *));
    if (!p->cycle) return veil_path_space;
    Builder builder = {
        .domain = 1, .queue = p->queue, .anchor = anchor, .roots = p->order, .numRoots = n,
        .control = {anchor, veil_path_mask(marks), veil_path_mask(marks > 64 ? marks - 64 : 0),
                    p->cycle, NULL, NULL, p->cycle}
    };
    Report report = {
        .roots = p->roots, .n = job->numRoots, .stem = p->stem, .stemEnd = p->stem + job->stemLen,
        .spec = job->spec, .options = job->optionCount, .groups = job->groupCount,
        .required = veil_path_mask(job->markCount), .live = job->allOptions
    };
    Word phase;
    for (;;) {
        phase = job->mode == 0 ? lasso_begin_report(&builder, &report) : lasso_reconstruct(&builder);
        if (builder.phase == CYCLE_READY) break;
        if (phase != BFS_PROBE && phase != BFS_EXPAND)
            return "Lasso assembly cycle search failed";
        const Word req[] = {2, veil_path_id(p, builder.source)};
        const Word *data;
        size_t len;
        if (!job->query(job->ctx, req, 2, &data, &len)) return veil_path_query;
        if ((len && !data) || len % 3) return "Lasso assembly received a malformed cycle row";
        if (!veil_path_reserve(p, len / 3)) return veil_path_space;
        for (size_t i = 0; i < len / 3; ++i) {
            Word id = data[3 * i];
            if (id >= job->vertices || !p->slots[2 * id + 1])
                return "Lasso assembly cycle edge left the SCC";
            p->row[i] = (PathEdge){p->slots + 2 * id, data[3 * i + 1], data[3 * i + 2]};
        }
        builder.row = p->row;
        builder.count = len / 3;
    }
    /* The interned route validates all witness edges. Dijkstra returns
       stitchCycleAt directly. Both prepend the anchor to its output. */
    if (job->mode == 0) {
        err = veil_path_report(job, p, &report, phase);
        if (err) return err;
    }
    size_t len = (size_t)(builder.control.top - p->cycle);
    if (!len || p->cycle[0] != anchor) return "Lasso assembly returned an invalid cycle";
    job->loop = malloc((len + 1) * sizeof(Word));
    if (!job->loop) return veil_path_space;
    job->loopLen = len + 1;
    job->loop[0] = anchorId;
    for (size_t i = 0; i < len; ++i) job->loop[i + 1] = veil_path_id(p, p->cycle[i]);
    return NULL;
}

static const char *veil_witness(VeilJob *job) {
    if (!job->found || !job->sccLen || !job->numRoots || !job->stemLen ||
        job->sccLen > job->vertices || job->stemLen > job->vertices ||
        job->vertices > PTRDIFF_MAX / sizeof(PathEdge) ||
        job->numRoots > PTRDIFF_MAX / sizeof(PathSlot))
        return "Lasso assembly returned invalid witness bounds";
    VeilPath path = {0};
    const char *err = veil_path_run(job, &path);
    free(path.slots);
    free(path.queue);
    free(path.roots);
    free(path.order);
    free(path.stem);
    free(path.cycle);
    free(path.row);
    return err;
}
