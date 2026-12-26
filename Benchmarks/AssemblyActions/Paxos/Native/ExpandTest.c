#include "Expand.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

// The reference checks the original existential ballot condition by
// choosing each promise as a potential witness, without calculating maxima.
static int eligible(const Model *m, Word b, Word v,
                    const MemberBit *q, const MemberBit *c) {
  Word all_zero = 1;
  for (Word i = 0; i < m->acceptors; ++i) {
    int covered = 0;
    for (const Msg *r = m->messages; r != m->end; ++r)
      if (c[i].member && r->tag == 3 && r->ballot == b && r->acc == c[i].key) {
        covered = 1;
        if (r->prior) all_zero = 0;
      }
    if (q[i].member && !covered) return 0;
  }
  if (all_zero) return 1;
  for (const Msg *r = m->messages; r != m->end; ++r) {
    if (r->tag != 3 || r->ballot != b || !r->prior || r->prior >= b || r->value != v) continue;
    int selected = 0, later = 0;
    for (Word i = 0; i < m->acceptors; ++i) if (c[i].member) {
      selected |= r->acc == c[i].key;
      for (const Msg *x = m->messages; x != m->end; ++x)
        later |= x->tag == 3 && x->acc == c[i].key && x->ballot == b && r->prior < x->prior;
    }
    if (selected && !later) return 1;
  }
  return 0;
}

static Msg *reference(const Model *m, Msg *out) {
  for (const Label *l = m->labels; l; l = l->next) {
    if (l->kind > 2) {
      const Slot *s = l->acceptor;
      for (const Msg *r = m->messages; r != m->end; ++r) {
        if (l->kind == 3 && r->tag == 1 && r->ballot > s->maximum)
          *out++ = (Msg){3,r->ballot,s->acc,s->prior,s->value};
        if (l->kind == 4 && r->tag == 2 && r->ballot >= s->maximum)
          *out++ = (Msg){4,r->ballot,s->acc,0,r->value};
      }
      continue;
    }
    int enabled = l->ballot != 0;
    for (const Msg *r = m->messages; r != m->end; ++r)
      if (r->tag == l->kind && l->ballot == r->ballot) enabled = 0;
    if (!enabled) continue;
    if (l->kind == 1) {
      *out++ = (Msg){1,l->ballot,0,0,0};
      continue;
    }
    for (const Choice *v = m->values; v; v = v->next)
      for (const Membership *q = m->quorums; q; q = q->next)
        for (const Membership *c = m->selections; c; c = c->next)
          if (eligible(m, l->ballot, v->item, q->bits, c->bits))
            *out++ = (Msg){2,l->ballot,0,0,v->item};
  }
  return out;
}

static Word state = 17;
static Word draw(Word n) {
  state = state * 6364136223846793005ULL + 1;
  return (state >> 32) % n;
}

int main(void) {
  Word rows = 0;
  for (Word seed = 0; seed < 8192; ++seed) {
    unsigned na = draw(12)+1, nr = draw(32), nl = draw(15);
    unsigned nv = draw(6), nq = draw(5), nc = draw(10);
    Msg in[32], out[2600], expected[2600];
    Slot slots[12];
    MemberBit required[4][12], selected[9][12];
    Choice vals[5];
    Membership qs[4], cs[9];
    Label labels[14];
    for (unsigned i = 0; i < na; ++i)
      slots[i] = (Slot){7*i,draw(7),draw(7),draw(4)};
    for (unsigned i = 0; i < nr; ++i)
      in[i] = (Msg){1+draw(4),draw(7),slots[draw(na)].acc,draw(7),draw(4)};
    for (unsigned i = 0; i < nv; ++i)
      vals[i] = (Choice){i+1 < nv ? vals+i+1 : NULL,draw(4)};
    for (unsigned i = 0; i < nq; ++i) {
      for (unsigned j = 0; j < na; ++j)
        required[i][j]=(MemberBit){slots[j].acc,draw(3)==0};
      qs[i] = (Membership){i+1 < nq ? qs+i+1 : NULL,required[i]};
    }
    for (unsigned i = 0; i < nc; ++i) {
      for (unsigned j = 0; j < na; ++j)
        selected[i][j]=(MemberBit){slots[j].acc,draw(2)};
      cs[i] = (Membership){i+1 < nc ? cs+i+1 : NULL,selected[i]};
    }
    for (unsigned i = 0; i < nl; ++i) {
      labels[i].next = i+1 < nl ? labels+i+1 : NULL;
      labels[i].kind = 1+draw(4);
      if (labels[i].kind > 2) labels[i].acceptor = slots+draw(na);
      else labels[i].ballot = draw(7);
    }
    Model m = {in,in+nr,nr,na,nl ? labels : NULL,nv ? vals : NULL,
               nq ? qs : NULL,nc ? cs : NULL};
    memset(out, 0x7d, sizeof(out));
    memset(expected, 0x7d, sizeof(expected));
    Word n = reference(&m, expected) - expected;
    assert(paxos_expand(&m, out) == out+n);
    assert(!memcmp(out, expected, sizeof(expected)));
    rows += n;
  }
  printf("8192 Paxos expansions matched, %llu emitted rows\n", (unsigned long long)rows);
}
