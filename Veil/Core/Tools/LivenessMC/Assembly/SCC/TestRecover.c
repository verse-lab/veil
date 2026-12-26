#include "Recover.h"
#include <assert.h>
#include <string.h>

// The accepting SCC is {16, 24, 32}. A competing edge to the closed SCC
// at 40 carries all marks. Parallel edges differ in their acceptance sets.
static uint64_t step(uint64_t v, uint64_t cursor) {
    static const uint64_t rows[6][4] = {
        [1] = {16 | LASSO_MISSING},
        [2] = {40, 24 | LASSO_MISSING, 24 | (LASSO_MISSING ^ (1u << 27))},
        [3] = {16 | (LASSO_MISSING ^ (1u << 28)), 32 | LASSO_MISSING},
        [4] = {32 | (LASSO_MISSING ^ (1u << 29)), 32 | (LASSO_MISSING ^ (1u << 30)),
               24 | LASSO_MISSING}
    };
    assert(v >> 3 < 6 && cursor < 4);
    return rows[v >> 3][cursor];
}

static uint64_t missing_mark(uint64_t v, uint64_t i) {
    return v == 32 && i == 1 ? 32 | LASSO_MISSING : step(v, i);
}

static uint64_t invalid_key(uint64_t v, uint64_t i) {
    return v == 24 ? 48 : step(v, i);
}

int main(void) {
    LassoNode nodes[6] = {
        [1] = {.status = 2},
        [2] = {.status = 3, .previous = 8, .parent = 8, .incoming = LASSO_MISSING, .rank = 83},
        [3] = {.status = 6, .previous = 16, .parent = 16, .incoming = LASSO_MISSING},
        [4] = {.status = 7, .previous = 24, .parent = 24, .incoming = LASSO_MISSING},
        [5] = {.status = 1, .rank = 1}
    };
    LassoNode original[6];
    memcpy(original, nodes, sizeof(nodes));
    LassoAnswer failed = {16, 32};
    LassoWitness w;
    assert(lasso_recover(nodes, 6, 8, failed, step, &w));
    assert(!memcmp(original, nodes, sizeof(nodes)));
    assert(w.vertices[0] == 8 && w.loop_start == 1 && w.length > 2);
    assert(w.vertices[1] == 16 && w.vertices[w.length - 1] == 16);
    uint64_t missing = LASSO_MISSING;
    for (size_t j = 0; j + 1 < w.length; ++j) {
        uint64_t e = w.edges[j];
        assert((e & LASSO_KEY) == w.vertices[j + 1]);
        assert(w.vertices[j + 1] != 40);
        uint64_t i = 0;
        while (step(w.vertices[j], i) != e) {
            assert(step(w.vertices[j], i));
            ++i;
        }
        if (j >= w.loop_start) missing &= e;
    }
    assert(!missing);
    free(w.vertices);

    // Rejection paths must restore the temporary rank indices too.
    assert(!lasso_recover(nodes, 6, 8, failed, missing_mark, &w));
    assert(!w.vertices && !memcmp(original, nodes, sizeof(nodes)));
    assert(!lasso_recover(nodes, 6, 8, failed, invalid_key, &w));
    assert(!w.vertices && !memcmp(original, nodes, sizeof(nodes)));
    nodes[3].previous = 32; // cyclic live stack
    assert(!lasso_recover(nodes, 6, 8, failed, step, &w));
}
