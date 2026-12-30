#include "Intern.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void check(unsigned buckets, unsigned limit) {
  LaceSnapshot **heads = calloc(buckets, sizeof(*heads));
  LaceSnapshot **keys = calloc(limit+1, sizeof(*keys));
  LaceTable table = {heads,8*(buckets-1),keys,8,8*(limit+1)};
  const unsigned max = 128;
  unsigned distinct = 0, repeated = 0, full = 0;
  for (unsigned i=0; i<4096; ++i) {
    LaceSnapshot *x = calloc(1,sizeof(*x)+8*max);
    if (distinct && i%4==1) {
      LaceSnapshot *old = keys[1+rand()%distinct];
      x->bytes = old->bytes;
      memcpy(x->data,old->data,x->bytes);
    } else {
      x->bytes = 8*(rand()%(max+1));
      for (unsigned j=0; j<x->bytes/8; ++j)
        x->data[j] = ((uint64_t)rand()<<39)^rand();
    }
    uint64_t expected=0;
    for (unsigned j=1; j<=distinct; ++j)
      if (keys[j]->bytes==x->bytes && !memcmp(keys[j]->data,x->data,x->bytes))
        expected=8*j;
    if (expected) ++repeated;
    else if (distinct==limit) ++full;
    else expected=8*++distinct;
    uint64_t key=lace_intern(&table,x);
    assert(key==expected);
    assert(table.next_key==8*(distinct+1));
    if (key) {
      assert(keys[key/8]->key==key && keys[key/8]->bytes==x->bytes);
      assert(!memcmp(keys[key/8]->data,x->data,x->bytes));
    }
    if (!key || keys[key/8]!=x) free(x);
  }
  printf("%u buckets, %u new, %u repeated, %u out of space\n", buckets,distinct,repeated,full);
  for (unsigned j=1; j<=distinct; ++j) free(keys[j]);
  free(heads);
  free(keys);
}

int main(void) {
  check(1,0);
  check(1,257);
  check(128,97);
  check(4096,4096);
}
