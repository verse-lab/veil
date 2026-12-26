#include "Expand.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

extern Word paxos_maps(const Slot *, Word, const Msg *, Slot *);

int main(void) {
  Slot in[1025], out[1026], expected[1026];
  unsigned tests=0;
  for (unsigned n=0; n<=1025; n+=n < 10 ? 1 : 7) {
    for (unsigned i=0; i<n; ++i) in[i]=(Slot){31*i,i+1,i,i+4};
    for (unsigned t=0; t<=4; ++t) for (unsigned j=0; j<5; ++j) {
      Msg d={t,j,31*j,0,UINT64_MAX};
      memset(out,0xa5,sizeof(out));
      memset(expected,0xa5,sizeof(expected));
      int valid=1;
      for (unsigned i=0; i<n; ++i) {
        Slot y=in[i];
        if (!d.tag) y=(Slot){y.acc,0,0,d.value};
        if (d.acc == y.acc && (d.tag == 3 || d.tag == 4)) y.maximum=d.ballot;
        if (d.acc == y.acc && d.tag == 4) y.prior=d.ballot, y.value=d.value;
        if (y.prior > y.maximum) valid=0;
        expected[i]=y;
      }
      assert(paxos_maps(in,n,&d,out) == (Word)valid);
      assert(!memcmp(expected,out,sizeof(out)));
      ++tests;
    }
  }
  in[0]=(Slot){9,0,INT64_MAX,0};
  Msg d={1,0,0,0,0};
  assert(!paxos_maps(in,1,&d,out));
  printf("%u map initializations, copies and updates passed\n", tests+1);
}
