#ifndef VEIL_LASSO_PRUNE_H
#define VEIL_LASSO_PRUNE_H
#include "../Pass.h"

typedef struct Pending Pending;
struct Pending {
    Pending *next;
    Word committed, todo;
    Word **roots, **end;
};
typedef struct { Pending *component; Word regions; } Candidate;
_Static_assert(offsetof(Pending, todo) == 16 && offsetof(Pending, roots) == 24, "pending layout");
Pending **lasso_offer(Pending **tail, Pending *fresh, Word committed, Word selected);
Candidate lasso_next(Pending **head);
void lasso_restart(Pass *pass, Pending *batch, Word regions, Word generation);
void lasso_capture(const Live *start, Word n, Word **buckets, Word mask, Word **roots, Pending *batch);
typedef struct { Word *target; Word bits, marks; } Item;
Word lasso_filter(const Item *src, Word n, Edge *edges, Word *marks, Word generation);
#endif
