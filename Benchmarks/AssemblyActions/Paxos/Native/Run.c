#include "Expand.h"
#include "Dispatch.h"
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern Word paxos_maps(const Slot *, Word, const Msg *, Slot *);

// All assembly callbacks share this buffer. Only the current parent row
// is cached. The next parent overwrites it.
typedef struct {
  Model model;
  Slot *stable;
  Msg *first, *end;
  const LaceSnapshot *cached;
  Word slot_bytes;
  const Msg *copy;
  const Msg *op;
} Context;

static void fail(const char *msg) {
  fprintf(stderr,"%s\n",msg);
  exit(2);
}

static Word number(const char *text) {
  char *end;
  errno=0;
  unsigned long long value=strtoull(text,&end,10);
  if (!text[0] || text[0]=='-' || *end || errno) fail("invalid numeric argument");
  return value;
}

static void *alloc(Word n, Word size) {
  if (size && n>INT64_MAX/size) fail("allocation too large");
  void *p=calloc(n,size);
  if (!p) fail("allocation failed");
  return p;
}

static Word product(Word n, Word m) {
  if (m && n>INT64_MAX/m) fail("domain too large");
  return n*m;
}

int main(int argc, char **argv) {
  if (argc!=6) fail("usage: paxos acceptors values maxBallot capacity arenaMiB");
  Word a=number(argv[1]), v=number(argv[2]), max=number(argv[3]);
  Word limit=number(argv[4]), storage=product(number(argv[5]),1<<20);
  if (!a || a>=63 || !v || v>=INT64_MAX || max>=INT64_MAX-2 ||
      !limit || limit>=(1ULL<<37) || !storage) fail("domain or storage outside ABI range");
  Word b=max+2, sets=1ULL<<a;
  if (b>=(1<<24) || v>=(1<<24) || sets>=(1<<24)) fail("row domain exceeds 24-bit limit");
  // Upper bound from every well-typed message and every nondeterministic
  // choice, independent of enabledness. Lace stores a 24-bit row index.
  Word messages=product(b,1+v+product(a,v)+product(product(a,b),v+1));
  Word responses=product(2*a,messages);
  Word candidates=product(product(b,v),sets);
  if (responses>=(1<<24) || candidates>=(1<<24)) fail("row capacity exceeds 24-bit limit");
  MemberBit *bits=alloc(product(sets,a),sizeof(MemberBit));
  Membership *selections=alloc(sets,sizeof(Membership));
  Membership *quorums=alloc(sets,sizeof(Membership));
  Word nq=0;
  for (Word i=0; i<sets; ++i) {
    for (Word j=0; j<a; ++j) bits[i*a+j]=(MemberBit){j,(i>>j)&1};
    selections[i]=(Membership){i+1<sets ? &selections[i+1] : NULL,bits+i*a};
    if ((Word)__builtin_popcountll(i)==a/2+1) {
      quorums[nq]=(Membership){&quorums[nq+1],bits+i*a};
      ++nq;
    }
  }
  quorums[nq-1].next=NULL;
  Word cap=b+responses+product(candidates,nq);
  if (cap>=(1<<24)) fail("row capacity exceeds 24-bit limit");
  Choice *values=alloc(v,sizeof(Choice));
  for (Word i=0; i<v; ++i) values[i]=(Choice){i+1<v ? &values[i+1] : NULL,i+1};
  Slot *stable=alloc(a,sizeof(Slot)), *keys=alloc(a,sizeof(Slot));
  for (Word i=0; i<a; ++i) keys[i].acc=i;
  Word nl=2*(a+b);
  Label *labels=alloc(nl,sizeof(Label));
  for (Word i=0; i<nl; ++i) {
    Label *l=&labels[i];
    l->next=i+1<nl ? l+1 : NULL;
    if (i<b) l->kind=1, l->ballot=i;
    else if (i<b+a) l->kind=3, l->acceptor=stable+(i-b);
    else if (i<2*b+a) l->kind=2, l->ballot=i-b-a;
    else l->kind=4, l->acceptor=stable+(i-2*b-a);
  }
  Msg copy={.tag=1};
  Context ctx={.model={.acceptors=a,.labels=labels,.values=values,
                       .quorums=quorums,.selections=selections},
               .stable=stable,.first=alloc(cap,sizeof(Msg)),
               .slot_bytes=a*sizeof(Slot),.copy=&copy};
  Word buckets=1;
  while (buckets<limit) buckets*=2;
  LaceTable table={.heads=alloc(buckets,sizeof(LaceSnapshot *)),.mask=8*(buckets-1),
                   .by_key=alloc(limit+1,sizeof(LaceSnapshot *)),
                   .next_key=8,.end_key=8*(limit+1)};
  uint8_t *arena=alloc(storage,1);
  Word *markers=alloc(limit+1,8), *queue=alloc(limit+1,8);
  LaceSnapshot *root=(LaceSnapshot *)arena;
  Word initial=32+ctx.slot_bytes;
  if (storage<initial) fail("insufficient initial storage");
  root->bytes=8+ctx.slot_bytes;
  root->data[0]=0;
  Msg reset={0};
  if (!paxos_maps(keys,a,&reset,(Slot *)(root->data+1))) fail("invalid initial map");
  Word root_key=lace_intern(&table,root);
  if (root_key!=8) fail("invalid initial insertion");
  LaceRuntime runtime={.table=&table,.candidate=(LaceSnapshot *)(arena+initial),
                       .remaining=storage-initial,.model=&ctx};
  markers[0]=(uintptr_t)&runtime;
  struct timespec begin,end;
  clock_gettime(CLOCK_MONOTONIC,&begin);
  LaceResult result=lace(UINT64_MAX,queue+1,markers,&root_key,1);
  clock_gettime(CLOCK_MONOTONIC,&end);
  double elapsed=(end.tv_sec-begin.tv_sec)+(end.tv_nsec-begin.tv_nsec)*1e-9;
  Word count=table.next_key/8-1;
  if (runtime.overflow || !result.code) fail("state capacity or arena exhausted");
  if (result.code==1 || result.bad) fail("Paxos invariant violation");
  if (result.code!=count+2) fail("Lace and snapshot counts disagree");
  printf("Paxos %llu acceptors, %llu values, maxBallot %llu: %llu states, %llu bytes, %.6f s\n",
    (unsigned long long)a,(unsigned long long)v,(unsigned long long)max,
    (unsigned long long)count,(unsigned long long)(storage-runtime.remaining),elapsed);
  free(queue); free(markers); free(arena); free(table.heads); free(table.by_key);
  free(ctx.first); free(stable); free(keys); free(labels); free(values);
  free(bits); free(selections); free(quorums);
}
