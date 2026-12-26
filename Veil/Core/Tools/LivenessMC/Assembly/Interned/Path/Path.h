#ifndef VEIL_LASSO_PATH_H
#define VEIL_LASSO_PATH_H

#include <stdint.h>
typedef uint64_t Word;
typedef struct { Word *target; Word low, high; } PathEdge;
Word lasso_pick(const PathEdge *row, Word n, Word low, Word high);

#endif
