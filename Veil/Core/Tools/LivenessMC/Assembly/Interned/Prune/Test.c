#include "Prune.h"
#include <assert.h>
#include <stdio.h>

static void check(Word c, Word mask) {
    Pending records[3];
    Pending *head = NULL;
    Pending **tail = lasso_offer(&head, &records[0], c, mask);
    Pending **again = lasso_offer(tail, &records[1], UINT64_MAX, mask);
    assert(tail == again);
    // In a nested pass prepend the new work in discovery order.
    tail = lasso_offer(&head, &records[1], 0, (1ULL << 63) | 2);
    lasso_offer(tail, &records[2], 17, 7);
    Candidate sub = lasso_next(&head);
    assert(sub.component == &records[1] && sub.regions == 2);
    sub = lasso_next(&head);
    assert(sub.component == &records[1] && sub.regions == 1ULL << 63);
    sub = lasso_next(&head);
    assert(sub.component == &records[2] && sub.regions == 19);
    sub = lasso_next(&head);
    assert(sub.component == &records[2] && sub.regions == 21);
    for (unsigned i = 0; i < 64; ++i) {
        Word bit = 1ULL << i;
        if ((mask & bit) && !(c & bit)) {
            Candidate next = lasso_next(&head);
            assert(next.component == &records[0] && next.regions == (c | bit));
        }
    }
    Candidate end = lasso_next(&head);
    assert(!head && !end.component && !end.regions);
}

static void filter(void) {
    Word cells[8][2], marks[10];
    Edge edges[10];
    Item src[10];
    const Word gen = 1ULL << 63;
    for (Word set = 0; set < 256; ++set) {
        for (Word i = 0; i < 8; ++i) cells[i][1] = (set >> i & 1) ? gen : i;
        for (Word i = 0; i < 10; ++i) src[i] = (Item){cells[(i*5)%8], ~i, 1ULL << i};
        for (Word n = 0; n <= 10; ++n) {
            Word k = lasso_filter(src, n, edges, marks, gen), j = 0;
            for (Word i = 0; i < n; ++i) if (src[i].target[1] == gen) {
                assert(j < k && edges[j].status == src[i].target && edges[j].bits == src[i].bits);
                assert(marks[j++] == src[i].marks);
            }
            assert(j == k);
        }
    }
    puts("2,816 candidate filter tests passed");
}

int recheck(int, char **);

int main(int argc, char **argv) {
    if (argc > 1) return recheck(argc, argv);
    filter();
    for (Word i = 0; i < 256; ++i)
        for (Word j = 0; j < 256; ++j) check(i, j);
    check(0, UINT64_MAX);
    check(UINT64_MAX, UINT64_MAX);
    puts("65,538 nested candidate queue tests passed");
}
