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

int main(void) {
    for (Word i = 0; i < 256; ++i)
        for (Word j = 0; j < 256; ++j) check(i, j);
    check(0, UINT64_MAX);
    check(UINT64_MAX, UINT64_MAX);
    puts("65,538 nested candidate queue tests passed");
}
