#include "Expand.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern Msg *paxos_insert(const Msg *, Word, const Msg *, Msg *);

static int compare(const void *pa, const void *pb) {
  const Msg *a = pa, *b = pb;
  const int constructor[] = {0, 1, 3, 2, 4};
  if (a->tag != b->tag) return constructor[a->tag] - constructor[b->tag];
  if (a->acc != b->acc) return a->acc < b->acc ? -1 : 1;
  if (a->ballot != b->ballot) return a->ballot < b->ballot ? -1 : 1;
  if (a->prior != b->prior) return a->prior < b->prior ? -1 : 1;
  return (a->value > b->value) - (a->value < b->value);
}

static Msg generate(void) {
  Msg r = {1+rand()%4, rand()%9, rand()%4, rand()%7, rand()%6};
  if (r.tag <= 2) r.acc = 0;
  if (r.tag != 3) r.prior = 0;
  if (r.tag == 1) r.value = 0;
  return r;
}

int main(void) {
  Msg in[256], out[258], expected[258];
  unsigned duplicates = 0;
  for (unsigned test = 0; test < 4096; ++test) {
    unsigned n = test % 257;
    for (unsigned i = 0; i < n; ++i) in[i] = generate();
    qsort(in, n, sizeof(Msg), compare);
    Msg op = generate();
    if (n && test % 4 == 0) op = in[rand()%n];
    if (test % 16 == 1) op = (Msg){4,INT64_MAX,INT64_MAX,0,INT64_MAX};
    memset(out, 0x55, sizeof(out));
    memset(expected, 0x55, sizeof(expected));
    unsigned i = 0, j = 0;
    while (i < n && compare(&in[i], &op) < 0) expected[j++] = in[i++];
    if (i == n || compare(&in[i], &op) > 0) expected[j++] = op;
    else ++duplicates;
    while (i < n) expected[j++] = in[i++];
    assert(paxos_insert(in, n, &op, out) == out+j);
    assert(!memcmp(expected, out, sizeof(out)));
  }
  printf("4096 ordered inserts passed including %u duplicates\n", duplicates);
}
