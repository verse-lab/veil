#ifndef VEIL_LASSO_DRIVE_H
#define VEIL_LASSO_DRIVE_H
#include "Prune.h"

/* Start with an initialized pass and zero head and generation. Provide
   maxSlice*3 zero bucket pointers, and storage for the batch and saved
   root intervals. All byte counts must be below 2^63, maxSlice < 2^58.
   Each vertex has four words: status, generation, scrambled hash, link.
   The link starts at zero. The initial generation is zero. */
typedef struct {
    Pass pass;
    Pending *head, **tail;
    Word generation;
    Pending *fresh, *freshEnd;
    Word **saved, **savedEnd, **buckets;
    Word maxSlice;
    const Item *input;
    Word rowCount, first;
} Search;
_Static_assert(offsetof(Search,head) == 168 && offsetof(Search,fresh) == 192 &&
               offsetof(Search,saved) == 208 && offsetof(Search,buckets) == 224 &&
               offsetof(Search,input) == 240 && offsetof(Search,first) == 256, "search layout");

/* EXPAND requests the row for pass.top->slot and pass.committed.
   Supply input and rowCount before resuming. EMPTY, FOUND, FULL terminate. */
Word lasso_drive(Search *);
#endif
