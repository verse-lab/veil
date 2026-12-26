#ifndef VEIL_LACE_DISPATCH_H
#define VEIL_LACE_DISPATCH_H
#include "Intern.h"

// Install the address of this private context at markers[0]. Lace uses
// the remaining aligned byte offsets exclusively for visited states.
typedef struct {
  uint64_t saved[9];
  LaceTable *table;
  LaceSnapshot *candidate;
  uint64_t remaining;  // Bytes available from candidate, including its header.
  void *model;
  uint64_t overflow;
  const LaceSnapshot *parent;
} LaceRuntime;

typedef struct {
  uint64_t code;
  uint64_t bad;
} LaceResult;

extern LaceResult lace(uint64_t fuel, uint64_t *queue, uint64_t *markers,
                       const uint64_t *roots, uint64_t root_count);
#endif
