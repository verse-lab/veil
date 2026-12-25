#ifndef GENERIC_LACE_ENGINE_H
#define GENERIC_LACE_ENGINE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { LACE_CAPACITY = 256 };

typedef struct {
    uint32_t count, assumptions;
    uint32_t states[LACE_CAPACITY];
} Initial;

typedef struct {
    uint32_t label, state, copies;
} Edge;

typedef struct {
    uint32_t count, failed;
    bool terminating, assertion;
    int64_t error;
    Edge edges[LACE_CAPACITY];
} Row;

// Callbacks enumerate states after applying state constraints. The engine
// clears scalar fields before each call. Every state ID must fit key_bits.
// A run encodes consecutive identical (label, state) successes only.
typedef struct {
    const char *name;
    uint32_t key_bits;
    void (*init)(Initial *);
    void (*expand)(uint32_t, Row *);
} Model;

// The extra count value reports overflow without writing out of bounds.
static inline void lace_initial(Initial *init, uint32_t state) {
    if (init->count < LACE_CAPACITY) init->states[init->count++] = state;
    else init->count = LACE_CAPACITY + 1;
}

static inline void lace_emit(Row *row, uint32_t label, uint32_t state, uint32_t copies) {
    if (row->count < LACE_CAPACITY) row->edges[row->count++] = (Edge){label, state, copies};
    else row->count = LACE_CAPACITY + 1;
}

extern const Model models[];
extern const size_t model_count;

typedef struct {
    uint32_t state, label;
    // Position in the original initial list for the root, otherwise the
    // position among the parent's successes with runs expanded.
    uint64_t index;
} LaceStep;

typedef struct {
    uint32_t verdict, failed;
    int64_t error;
    uint64_t visited, steps, edges, duplicates, self_loops;
    size_t trace_len;
    LaceStep *trace;
} LaceResult;

// Returns NULL on success, otherwise an error string. The caller owns trace.
// Callbacks must be deterministic for replay. With multiple workers,
// expand must also be thread safe and free of observable side effects.
// Workers include the coordinator. Only it mutates the bitmap and FIFO.
const char *lace_search(const Model *model, uint64_t fuel, unsigned workers, LaceResult *result);

#endif
