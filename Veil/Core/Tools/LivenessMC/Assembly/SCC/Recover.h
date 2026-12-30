#ifndef LASSO_SCC_RECOVER_H
#define LASSO_SCC_RECOVER_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#if __has_include(<stdlib.h>)
#include <stdlib.h>
#else
// The bundled leanc sysroot supplies only the freestanding C headers.
extern void *malloc(size_t);
extern void *calloc(size_t, size_t);
extern void free(void *);
#endif

// ABI of the sequential assembly engine. Keys are nonzero multiples of
// eight. Bits 27..30 on an edge indicate the acceptance marks it lacks.
typedef struct {
    uint64_t status, low, previous, parent, cursor, incoming, missing, rank;
} LassoNode;
typedef struct { uint64_t anchor, top; } LassoAnswer;
typedef uint64_t (*LassoEdge)(uint64_t vertex, uint64_t cursor);
enum { LASSO_KEY = 0x07fffff8, LASSO_MISSING = 0x78000000 };

typedef struct {
    // edges[i] is the packed edge from vertices[i] to vertices[i+1].
    // vertices[loop_start] == vertices[length-1] == the reported anchor.
    // The arrays share a single allocation. Release it with free(vertices).
    uint64_t *vertices, *edges;
    size_t length, loop_start;
} LassoWitness;

typedef struct {
    uint64_t vertex, saved_rank, parent, edge;
    size_t depth;
} LassoRoute;

static inline bool lasso_valid_key(uint64_t v, size_t capacity) {
    return v && (v & LASSO_KEY) == v && (v >> 3) < capacity;
}

// Append a path ending with an edge carrying a still-needed mark. When
// all marks have been covered, append a path back to the anchor instead.
// Only members of the reported SCC have a matching (rank, vertex) pair.
static inline bool lasso_extend(const LassoNode *base, size_t capacity,
        LassoEdge edge, LassoRoute *routes, uint64_t *queue, size_t count,
        uint64_t *needed, LassoWitness *out) {
    uint64_t start = out->vertices[out->length - 1];
    uint64_t anchor = out->vertices[out->loop_start];
    for (size_t i = 0; i < count; ++i) routes[i].parent = 0;
    LassoRoute *first = &routes[base[start >> 3].rank];
    first->parent = start;
    first->depth = 0;
    queue[0] = start;
    size_t tail = 1;
    for (size_t head = 0; head < tail; ++head) {
        uint64_t u = queue[head];
        LassoRoute *from = &routes[base[u >> 3].rank];
        for (uint64_t i = 0, e; (e = edge(u, i)); ++i) {
            uint64_t v = e & LASSO_KEY;
            if (!lasso_valid_key(v, capacity) || e != (v | (e & LASSO_MISSING))) return false;
            uint64_t id = base[v >> 3].rank;
            if (id >= count || routes[id].vertex != v) continue;
            if (*needed ? (e & *needed) != *needed : v == anchor) {
                // A simple path from start to u, followed by the chosen
                // edge. Include it even when its target was already seen.
                size_t at = out->length + from->depth;
                out->length = at + 1;
                out->vertices[at] = v;
                out->edges[at - 1] = e;
                while (u != start) {
                    --at;
                    out->vertices[at] = u;
                    out->edges[at - 1] = from->edge;
                    u = from->parent;
                    from = &routes[base[u >> 3].rank];
                }
                *needed &= e;
                return true;
            }
            if (!routes[id].parent) {
                routes[id].parent = u;
                routes[id].edge = e;
                routes[id].depth = from->depth + 1;
                queue[tail++] = v;
            }
        }
    }
    return false;
}

// Recover a nonempty accepting loop from a failed lasso_scc invocation.
// Supply the same deterministic stream with zero denoting end of row.
// capacity is in nodes, including the reserved slot at index zero.
// Requires exclusive access to base. Live ranks are temporary indices
// restored before returning. No back edges or successor rows are retained.
static inline bool lasso_recover(LassoNode *base, size_t capacity, uint64_t root,
        LassoAnswer failed, LassoEdge edge, LassoWitness *out) {
    *out = (LassoWitness){0};
    uint64_t anchor = failed.anchor;
    if (!lasso_valid_key(root, capacity) || !lasso_valid_key(anchor, capacity)) return false;

    // Parents and previous links both point to earlier discoveries.
    size_t stem = 1, count = 1;
    for (uint64_t v = anchor; v != root; ++stem) {
        uint64_t p = base[v >> 3].parent;
        if (!lasso_valid_key(p, capacity) ||
            base[p >> 3].status >= base[v >> 3].status) return false;
        v = p;
    }
    if (base[root >> 3].status < 2) return false;
    for (uint64_t v = failed.top; v != anchor; ++count) {
        if (!lasso_valid_key(v, capacity)) return false;
        uint64_t p = base[v >> 3].previous;
        if (!lasso_valid_key(p, capacity) ||
            base[p >> 3].status >= base[v >> 3].status) return false;
        v = p;
    }

    // At most four BFS passes for marks and one for closure. Each adds
    // at most count edges. The 24-bit vertex domain bounds these sizes.
    size_t room = stem + 5 * count;
    uint64_t *path = malloc(2 * room * sizeof(*path));
    LassoRoute *routes = malloc(count * sizeof(*routes));
    uint64_t *queue = malloc(count * sizeof(*queue));
    if (!path || !routes || !queue) {
        free(path);
        free(routes);
        free(queue);
        return false;
    }
    LassoWitness w = {path, path + room, stem, stem - 1};
    uint64_t v = anchor;
    for (size_t i = stem; i-- > 0;) {
        w.vertices[i] = v;
        if (i) w.edges[i - 1] = v | base[v >> 3].incoming;
        v = base[v >> 3].parent;
    }
    v = failed.top;
    for (size_t i = 0; i < count; ++i) {
        LassoNode *node = &base[v >> 3];
        routes[i].vertex = v;
        routes[i].saved_rank = node->rank;
        node->rank = i;
        v = node->previous;
    }
    bool ok = true;
    uint64_t needed = LASSO_MISSING;
    while (ok && (needed || w.vertices[w.length - 1] != anchor))
        ok = lasso_extend(base, capacity, edge, routes, queue, count, &needed, &w);
    for (size_t i = 0; i < count; ++i)
        base[routes[i].vertex >> 3].rank = routes[i].saved_rank;
    free(routes);
    free(queue);
    if (ok) *out = w;
    else free(path);
    return ok;
}

#endif
