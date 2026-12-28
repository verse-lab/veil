// Linux benchmark for □ TypeOK, using the same kernels as the Lean adapter.
// Configuration, memory management and the product rows below are trusted C.
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "Intern.h"
#include "Outer/Branches.h"
#include "Compiled/Search.c"

static _Noreturn void paxos_panic(const char *msg) {
  fprintf(stderr, "%s\n", msg);
  exit(2);
}

#define PAXOS_STANDALONE
#include "Lasso.c"

static Word number(const char *s) {
  char *end;
  errno = 0;
  Word n = strtoull(s, &end, 10);
  if (*s < '0' || *s > '9' || *end || errno) paxos_panic("Invalid numeric argument");
  return n;
}

static void *allocate(Word count, Word stride) {
  if (count > PTRDIFF_MAX / stride) paxos_panic("Allocation too large");
  void *p = calloc(count, stride);
  if (!p) paxos_panic("Allocation failed");
  return p;
}

typedef struct {
  Paxos paxos;
  Domain domain;
  LaceTable table;
  uint8_t *arena;
  Word bytes, used;
  Word capacity, transitions;
  Msg *changes;
  Word *row;
} Callback;

static LaceSnapshot *candidate(Callback *c, Word size) {
  if (sizeof(LaceSnapshot) + size > c->bytes - c->used)
    paxos_panic("Snapshot arena exhausted");
  return (LaceSnapshot *)(c->arena + c->used);
}

// Lace keys are byte offsets starting at 8. Lasso expects dense IDs from 0.
// Only a fresh key adopts the space reserved for this candidate.
static Word intern(Callback *c, LaceSnapshot *snapshot) {
  Word next = c->table.next_key;
  Word key = lace_intern(&c->table, snapshot);
  if (!key) paxos_panic("State capacity exhausted");
  if (key == next) c->used += sizeof(LaceSnapshot) + snapshot->bytes;
  return key / sizeof(Word) - 1;
}

// Same scrambled Hashable (Nat × Nat) as Rows.pushEdge and Rows.config.
static Word product_hash(Word system, Word property) {
  const Word m = UINT64_C(0xc6a4a7935bd1e995);
  Word k = property*m;
  k ^= k >> 47;
  Word h = (system ^ k ^ m)*m;
  h ^= h >> 32;
  return h ^ (h >> 16);
}

// The automaton for the negated property eventually sees a bad source.
// State 0 waits for it, then state 1 marks every outgoing edge forever.
// A deadlock has a single stuttering successor, as in Lasso's product.
static int query(void *context, const Word *request, size_t width,
                 const Word **data, size_t *words) {
  Callback *c = context;
  if (width != 4 || request[0] || request[1] >= c->table.next_key/8 - 1 ||
      request[2] > 1 || request[3]) return 0;
  Word source = request[1], property = request[2];
  const LaceSnapshot *parent = c->table.by_key[source+1];
  Word count = parent->data[0], type_ok;
  Word capacity = row_capacity(c->domain, c->paxos.model.acceptors, count);
  if (capacity > c->capacity) {
    free(c->changes);
    free(c->row);
    c->changes = allocate(capacity, sizeof(Msg));
    c->row = allocate(capacity, 5*sizeof(Word));
    c->capacity = capacity;
  }
  Word n = expand_row(&c->paxos, (const uint8_t *)parent->data, parent->bytes,
                      count, c->changes, &type_ok);
  c->transitions += n;
  Word target = property || !type_ok;
  Word degree = n ? n : 1;
  for (Word i = 0; i < degree; ++i) {
    Word id = source;
    if (n) {
      LaceSnapshot *child = candidate(c, parent->bytes + sizeof(Msg));
      child->bytes = write_child(&c->paxos, c->changes+i, (uint8_t *)child->data);
      id = intern(c, child);
    }
    Word *edge = c->row + 5*i;
    edge[0] = id;
    edge[1] = target;
    edge[2] = product_hash(id, target);
    edge[3] = 0; // No fairness options.
    edge[4] = property;
  }
  *data = c->row;
  *words = 5*degree;
  return 1;
}

static Word nanos(void) {
  struct timespec t;
  if (clock_gettime(CLOCK_MONOTONIC, &t)) paxos_panic("clock_gettime failed");
  return (Word)t.tv_sec*1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
  if (argc != 6) paxos_panic("Usage: lasso acceptors values maxBallot capacity arenaMiB");
  Word a = number(argv[1]), v = number(argv[2]), max = number(argv[3]);
  Word capacity = number(argv[4]), mib = number(argv[5]);
  if (!capacity || capacity >= (1ULL << 37) || !mib || mib > (PTRDIFF_MAX >> 20))
    paxos_panic("Storage outside ABI range");
  Word start = nanos();
  Domain d = domain(a, v, max);
  Word buckets = 1;
  while (buckets < capacity) buckets *= 2;
  Callback c = {
    .domain = d, .bytes = mib << 20, .arena = allocate(mib << 20, 1),
    .table = {.heads = allocate(buckets, sizeof(LaceSnapshot *)), .mask = 8*(buckets-1),
              .by_key = allocate(capacity+1, sizeof(LaceSnapshot *)),
              .next_key = 8, .end_key = 8*(capacity+1)}
  };
  void *memory = allocate(domain_bytes(a, v, d), 1);
  setup(&c.paxos, a, v, d, memory);
  LaceSnapshot *init = candidate(&c, header_bytes(a));
  init->bytes = header_bytes(a);
  initialize_maps(a, (uint8_t *)init->data);
#ifdef PAXOS_TEST_BAD_ROOT
  // Match LassoTest.lean's invalid maxVBal[0] = 1, with maxBal[0] = 0.
  init->data[3] = 1;
#endif
  if (intern(&c, init) != 0) paxos_panic("Invalid initial ID");

  // Exactly one Streett branch, one acceptance mark, no fairness groups.
  Word roots[] = {0, 0, product_hash(0, 0)};
  VeilProducts products = {0};
  VeilJob job = {.products = &products, .markCount = 1, .cycleMask = 2,
                 .roots = roots, .numRoots = 1, .query = query, .ctx = &c};
  LassoBranch first = lasso_branches(LASSO_EMPTY, 0, 0, 3, 4);
  if (first.code != LASSO_FIRST_BRANCH) paxos_panic("Unexpected branch dispatch");
  const char *error = veil_run_search(&job);
  if (error) paxos_panic(error);
  LassoBranch last = lasso_branches(job.found, first.total, job.found ? 0 : job.count,
                                    first.code, 4);
  Word elapsed = nanos() - start;
  if (last.code == LASSO_FOUND) paxos_panic("Paxos TypeOK violated");
  if (last.code != LASSO_EMPTY || last.total != c.table.next_key/8 - 1 ||
      last.total != job.vertices || !veil_pair_by_id(&products, 0))
    paxos_panic("Lasso and snapshot counts disagree");
  printf("{\"result\":\"no_violation_found\",\"explored_states\":%" PRIu64
         ",\"transitions\":%" PRIu64 ",\"snapshot_bytes\":%" PRIu64
         ",\"timing\":{\"search_ns\":%" PRIu64 "}}\n",
         last.total, c.transitions, c.used, elapsed);
  veil_free_search(&job);
  free(memory);
  free(c.arena);
  free(c.table.heads);
  free(c.table.by_key);
  free(c.row);
  free(c.changes);
  return 0;
}
