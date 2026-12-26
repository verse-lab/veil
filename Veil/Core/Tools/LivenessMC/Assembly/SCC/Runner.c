// The same plug-ins used by the packed checker have 12-bit vertex IDs.
#include "Recover.h"
#include <inttypes.h>
#include <stdio.h>

enum { CAPACITY = 4096 };
extern LassoAnswer lasso_scc(LassoNode *, uint64_t, uint64_t);
extern uint64_t lasso_probe(uint64_t, uint64_t);

int main(int argc, char **argv) {
    LassoNode *nodes = calloc(CAPACITY, sizeof(*nodes));
    if (!nodes) return 1;
    LassoAnswer ans = {0, 1};
    uint64_t root = 0;
    for (int i = 1; i < argc; ++i) {
        char *end;
        root = strtoull(argv[i], &end, 10);
        if (*end || !lasso_valid_key(root, CAPACITY)) return 1;
        ans = lasso_scc(nodes, root, ans.top);
        if (ans.anchor) break;
    }
    printf("[%" PRIu64 ",[", ans.anchor);
    if (!ans.anchor) {
        bool first = true;
        for (size_t i = 1; i < CAPACITY; ++i) {
            if (!nodes[i].status) continue;
            if (nodes[i].status != 1 || !nodes[i].rank) return 1;
            printf("%s[%zu,%" PRIu64 ",%" PRIu64 "]", first ? "" : ",", i,
                   nodes[i].rank, nodes[i].missing >> 27);
            first = false;
        }
    }
    printf("],[");
    if (ans.anchor) {
        LassoWitness walk;
        if (!lasso_recover(nodes, CAPACITY, root, ans, lasso_probe, &walk)) return 1;
        uint64_t missing = LASSO_MISSING;
        for (size_t i = 0; i < walk.length; ++i) {
            uint64_t k = walk.vertices[i];
            if (i > walk.loop_start) {
                missing &= walk.edges[i-1];
                k |= (ans.anchor << 12) | missing;
            }
            printf("%s%" PRIu64, i ? "," : "", k);
            if (!missing && walk.vertices[i] == ans.anchor) break;
        }
        free(walk.vertices);
    }
    puts("]]");
    free(nodes);
    return 0;
}
