#ifndef VEIL_LASSO_PATH_H
#define VEIL_LASSO_PATH_H

#include <stdint.h>
typedef uint64_t Word;
typedef struct { Word *target; Word low, high; } PathEdge;
Word lasso_pick(const PathEdge *row, Word n, Word low, Word high);

typedef struct PathSlot { Word *target; struct PathSlot *parent; } PathSlot;
PathSlot *lasso_enqueue(const PathEdge *row, Word n, PathSlot *tail, PathSlot *parent, Word domain, Word visited);

Word **lasso_restore(const PathSlot *tip, Word **end);
#endif
