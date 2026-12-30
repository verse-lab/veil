#ifndef VEIL_INTERNED_PASS_H
#define VEIL_INTERNED_PASS_H

#include <stdint.h>
#include <stddef.h>

typedef uint64_t Word;
typedef struct { Word first, second; } Pair;
typedef struct { Word *status; Word bits; } Edge;
typedef struct { Word *status; Edge *edges; Word size; } Live;
typedef struct {
    Word low, mask, cursor, size;
    Edge *edges;
    Word *marks;
    Live *slot;
    Word incoming, pos, capacity;
} Frame;

enum Event { EMPTY, EXPAND, PENDING, FOUND, FULL };
typedef struct {
    Word phase;
    Word **root, **rootsEnd;
    Frame *base, *top, *framesEnd;
    Live *next, *liveEnd;
    Word liveSize;
    Edge *edges;
    Word *marks;
    Word capacity;
    Word cycle, full;
    const Word *spec;
    Word options, groups, committed, allOptions;
    Word explored, selection;
} Pass;

_Static_assert(sizeof(Frame) == 80 && offsetof(Frame, pos) == 64, "frame layout");
_Static_assert(sizeof(Edge) == 16 && sizeof(Live) == 24, "retained row layout");
_Static_assert(offsetof(Pass, selection) == 160, "pass layout");

Pair lasso_intern(Word *, Word *, Word, Word);
Pair lasso_dispatch(Word *, const Edge *, Word, Word, Word, Word);
Word lasso_push(Live *, Frame *, Word *, Word);
Pair lasso_merge(Word, Word, Word, Word, Word, Word);
Pair lasso_scan(const Edge *, Word, Word, Word);
Pair lasso_select(const Word *, Word, Word, Word, Word, Word);
void lasso_flush(Live *, Live *);

/* On EXPAND set top->size. Write edges and marks only if that count fits
   in capacity. Otherwise resume with just the count for a FULL return.
   Both sizes must be below 2^63. On PENDING consume the candidate slice
   [top->slot, next) before resuming. FOUND retains the frame path and rows. */
Word lasso_pass(Pass *);
#endif
