#ifndef VEIL_LACE_INTERN_H
#define VEIL_LACE_INTERN_H
#include <stdint.h>

// The data is canonical model state. It contains no absolute addresses.
// bytes excludes the header, and is a multiple of eight.
typedef struct LaceSnapshot {
  uint64_t bytes;
  struct LaceSnapshot *link;
  uint64_t key;
  uint64_t data[];
} LaceSnapshot;

// Zero the heads, allocate capacity+1 pointers in by_key, start next_key
// at 8 and set end_key to 8*(capacity+1). For a power-of-two bucket count
// B, mask is 8*(B-1). The slot by_key[0] is reserved.
typedef struct {
  LaceSnapshot **heads;
  uint64_t mask;
  LaceSnapshot **by_key;
  uint64_t next_key;
  uint64_t end_key;
} LaceTable;

// Return the byte offset of the unique snapshot in by_key, or zero if
// full and absent. On a new key, the table adopts candidate in place.
// The caller may reuse candidate if it was not adopted. Adopted records
// and their data must stay immutable and live for the table's lifetime.
extern uint64_t lace_intern(LaceTable *table, LaceSnapshot *candidate);

#endif
