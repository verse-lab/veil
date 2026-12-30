#include "Expand.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

extern Word paxos_consistent(const Model *);

// Directly quantify over the finite values, ballots, quorums and acceptors.
static int consistent(const Model *d, Word values, Word ballots) {
  Word chosen = 0;
  for (Word v=1; v<=values; ++v) {
    for (Word b=0; b<ballots; ++b) {
      for (const Membership *q=d->quorums; q; q=q->next) {
        int ok = 1;
        for (Word a=0; a<d->acceptors; ++a) {
          if (!q->bits[a].member) continue;
          int supported = 0;
          for (const Msg *m=d->messages; m<d->end; ++m)
            if (m->tag==4 && m->acc==q->bits[a].key && m->ballot==b && m->value==v)
              supported = 1;
          if (!supported) ok = 0;
        }
        if (ok) {
          if (chosen && chosen!=v) return 0;
          chosen = v;
        }
      }
    }
  }
  return 1;
}

int main(void) {
  Msg messages[160];
  Membership qs[8];
  MemberBit members[8][8];
  unsigned bad=0;
  for (unsigned test=0; test<4096; ++test) {
    unsigned n=1+rand()%8, count=rand()%161, ballots=1+rand()%6;
    unsigned values=1+rand()%5, quorumCount=1+rand()%8;
    for (unsigned i=0; i<count; ++i)
      messages[i]=(Msg){rand()%3 ? 4 : 1+rand()%3, rand()%ballots, 23*(rand()%n), 0, 1+rand()%values};
    for (unsigned i=0; i<quorumCount; ++i) {
      // Each quorum includes the key 0. The order of its entries is arbitrary.
      for (unsigned j=0; j<n; ++j) {
        unsigned a=(i+j)%n;
        members[i][j]=(MemberBit){23*a,!a || rand()%2};
      }
      qs[i]=(Membership){i?qs+i-1:NULL,members[i]};
    }
    Model model={.messages=messages,.end=messages+count,.count=count,
                 .acceptors=n,.quorums=qs+quorumCount-1};
    int expected=consistent(&model,values,ballots);
    assert(paxos_consistent(&model)==(Word)expected);
    bad+=!expected;
  }
  assert(bad>0 && bad<4096);
  printf("4096 consistency checks passed including %u conflicting states\n",bad);
}
