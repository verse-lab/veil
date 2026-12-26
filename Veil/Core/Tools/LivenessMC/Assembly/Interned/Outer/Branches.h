#pragma once
#include <stdint.h>

// Start with (empty, 0, 0, 3, 3+branch_count). A code >= 4 requests
// exactly the branch with zero-based index code-4. Resume with its
// verdict and count, the returned total, code as cursor, and same stop.
enum LassoBranchCode {
    LASSO_EMPTY = 0, LASSO_FOUND = 1, LASSO_FALLBACK = 2,
    LASSO_COUNT_OVERFLOW = 3, LASSO_FIRST_BRANCH = 4,
};
typedef struct { uint64_t code, total; } LassoBranch;
LassoBranch lasso_branches(uint64_t verdict, uint64_t total, uint64_t delta,
                           uint64_t cursor, uint64_t stop);
