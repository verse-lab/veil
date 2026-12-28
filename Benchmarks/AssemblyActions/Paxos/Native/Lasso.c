// Shared by the Lean FFI and the standalone TypeOK benchmark.
// The bytes are Snapshot.pack in Payload.lean.
#include "Expand.h"
#ifndef PAXOS_STANDALONE
#include <lean/lean.h>
#define paxos_panic lean_internal_panic
#endif

#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "Paxos snapshots use little-endian words"
#endif
_Static_assert(sizeof(void *) == 8 && sizeof(Slot) == 32 && sizeof(Msg) == 40,
               "Paxos expects the 64-bit model ABI");

extern Word paxos_maps(const Slot *, Word, const Msg *, Slot *);
extern Msg *paxos_insert(const Msg *, Word, const Msg *, Msg *);

// Keep the same 24-bit row budget as Run.c. Batch.lean bounds each row
// by one prepare per ballot, all Phase 2a choices, and two responses
// per (acceptor, input message) pair. Use the actual parent length here.
enum { limit = 1 << 24 };
typedef struct { Word ballots, sets, quorums, requests; } Domain;

static Domain domain(Word a, Word v, Word max) {
  if (!a || a >= 24 || !v || v >= limit || max >= limit-2)
    paxos_panic("Paxos: invalid domain");
  Word b = max+2, sets = 1ULL << a;
  if (b*v > (limit-1)/sets) paxos_panic("Paxos: too many Phase 2a choices");
  Word nq = 1;
  for (Word i = 0; i <= a/2; ++i) nq = nq*(a-i)/(i+1);
  Word requests = b + b*v*sets*nq;
  if (requests >= limit) paxos_panic("Paxos: too many requests");
  return (Domain){b, sets, nq, requests};
}

static Word row_capacity(Domain d, Word a, Word count) {
  if (count >= limit || d.requests + 2*a*count >= limit)
    paxos_panic("Paxos: row exceeds 24-bit capacity");
  return d.requests + 2*a*count;
}

static Word header_bytes(Word a) { return sizeof(Word) + a*sizeof(Slot); }

static void initialize_maps(Word a, uint8_t *data) {
  Slot keys[24] = {0};
  for (Word i = 0; i < a; ++i) keys[i].acc = i;
  __builtin_memset(data, 0, sizeof(Word));
  Msg reset = {0};
  if (!paxos_maps(keys, a, &reset, (Slot *)(data + sizeof(Word))))
    paxos_panic("Paxos: invalid initial map");
}

// OrdList orders constructors as 1a, 1b, 2a, 2b, then their fields.
static bool before(Msg x, Msg y) {
  if (x.tag != y.tag) return x.tag + 2*((x.tag-1)&1) < y.tag + 2*((y.tag-1)&1);
  if (x.acc != y.acc) return x.acc < y.acc;
  if (x.ballot != y.ballot) return x.ballot < y.ballot;
  if (x.prior != y.prior) return x.prior < y.prior;
  return x.value < y.value;
}

// Check the codec domain before invoking the signed comparisons in assembly.
// A prior ballot greater than the maximum is a property failure, so allow it.
static void check_fields(const Slot *slots, const Msg *msgs, Word count,
                         Word a, Word v, Word b) {
  for (Word i = 0; i < a; ++i) {
    Slot s;
    __builtin_memcpy(&s, slots+i, sizeof s);
    if (s.acc != i || s.maximum >= b || s.prior >= b || s.value > v)
      paxos_panic("Paxos: invalid acceptor slot");
  }
  Msg prev = {0};
  for (Word i = 0; i < count; ++i) {
    Msg m;
    __builtin_memcpy(&m, msgs+i, sizeof m);
    if (m.tag < 1 || m.tag > 4 || m.ballot >= b || m.acc >= a || m.prior >= b ||
        m.value > v || (m.tag <= 2 && m.acc) || (m.tag != 3 && m.prior) ||
        (m.tag == 1 && m.value) || ((m.tag == 2 || m.tag == 4) && !m.value) ||
        (i && !before(prev, m)))
      paxos_panic("Paxos: invalid ordered message list");
    prev = m;
  }
}

// By default every Phase 2a ballot is passed to the verified routine.
// --filtered retains the earlier trusted C optimization for comparison.
#ifndef PAXOS_FILTER
#define PAXOS_FILTER 0
#endif
typedef struct {
  Model model;
  Slot stable[24];
  const Slot *slots;
  Word values, ballots;
  Word *replies, *masks, nq;
  Label *proposals;
} Paxos;

static Word domain_bytes(Word a, Word v, Domain d) {
  return a*d.sets*sizeof(MemberBit) + (d.sets+d.quorums)*sizeof(Membership)
         + v*sizeof(Choice) + 2*(a+d.ballots)*sizeof(Label)
         + (PAXOS_FILTER ? (d.ballots+d.quorums)*sizeof(Word) : 0);
}

static void setup(Paxos *p, Word a, Word v, Domain d, void *memory) {
  Word b = d.ballots, nl = 2*(a+b);
  MemberBit *bits = memory;
  Membership *sets = (Membership *)(bits+a*d.sets);
  Membership *quorums = sets+d.sets;
  Choice *values = (Choice *)(quorums+d.quorums);
  Label *labels = (Label *)(values+v);
  if (PAXOS_FILTER) {
    p->proposals = labels + b + a;
    p->replies = (Word *)(labels + nl);
    p->masks = p->replies + b;
    p->nq = d.quorums;
  }
  Word nq = 0;
  for (Word i = 0; i < d.sets; ++i) {
    for (Word j = 0; j < a; ++j) bits[i*a+j] = (MemberBit){j, (i >> j)&1};
    sets[i] = (Membership){i+1 < d.sets ? sets+i+1 : NULL, bits+i*a};
    if ((Word)__builtin_popcountll(i) == a/2+1) {
      if (PAXOS_FILTER) p->masks[nq] = i;
      quorums[nq] = (Membership){nq+1 < d.quorums ? quorums+nq+1 : NULL, bits+i*a};
      ++nq;
    }
  }
  for (Word i = 0; i < v; ++i) values[i] = (Choice){i+1 < v ? values+i+1 : NULL, i+1};
  for (Word i = 0; i < nl; ++i) {
    Label *l = labels+i;
    l->next = i+1 < nl ? l+1 : NULL;
    if (i < b) l->kind = 1, l->ballot = i;
    else if (i < b+a) l->kind = 3, l->acceptor = p->stable+(i-b);
    else if (i < 2*b+a) l->kind = 2, l->ballot = i-b-a;
    else l->kind = 4, l->acceptor = p->stable+(i-2*b-a);
  }
  p->values = v;
  p->ballots = b;
  p->model = (Model){.acceptors=a, .labels=labels, .values=values,
                     .quorums=quorums, .selections=sets};
}

// Build filteredLabels from this parent alone. Keep the original label
// order by threading the selected proposals backwards into Phase 2b.
static void filter_proposals(Paxos *p, const Msg *msgs, Word count) {
  const Word blocked = 1ULL << 63;
  __builtin_memset(p->replies, 0, p->ballots*sizeof(Word));
  for (Word i = 0; i < count; ++i) {
    Msg m;
    __builtin_memcpy(&m, msgs+i, sizeof m);
    if (m.tag == 2) p->replies[m.ballot] |= blocked;
    if (m.tag == 3) p->replies[m.ballot] |= 1ULL << m.acc;
  }
  Label *next = p->proposals + p->ballots;
  for (Word b = p->ballots - 1; b > 0; --b) {
    Word replies = p->replies[b];
    if (replies & blocked) continue;
    for (Word j = 0; j < p->nq; ++j) {
      if ((replies & p->masks[j]) != p->masks[j]) continue;
      p->proposals[b].next = next;
      next = p->proposals + b;
      break;
    }
  }
  p->proposals[-1].next = next;
}

// The caller provides row_capacity(d, a, count) slots and keeps the
// source snapshot live until every child in the row has been written.
static Word expand_row(Paxos *p, const uint8_t *data, Word size, Word count,
                       Msg *changes, Word *type_ok) {
  Word a = p->model.acceptors, header = header_bytes(a);
  if (size != header + count*sizeof(Msg)) paxos_panic("Paxos: invalid snapshot length");
  const Slot *slots = (const Slot *)(data + sizeof count);
  const Msg *msgs = (const Msg *)(data + header);
  check_fields(slots, msgs, count, a, p->values, p->ballots);
  if (PAXOS_FILTER) filter_proposals(p, msgs, count);
  Msg copy = {.tag = 1};
  *type_ok = paxos_maps(slots, a, &copy, p->stable);
  p->slots = slots;
  p->model.messages = msgs;
  p->model.end = msgs+count;
  p->model.count = count;
  return paxos_expand(&p->model, changes) - changes;
}

static Word write_child(const Paxos *p, const Msg *change, uint8_t *dst) {
  Word a = p->model.acceptors, header = header_bytes(a);
  paxos_maps(p->slots, a, change, (Slot *)(dst + sizeof(Word)));
  Msg *out = (Msg *)(dst + header);
  Word len = paxos_insert(p->model.messages, p->model.count, change, out) - out;
  __builtin_memcpy(dst, &len, sizeof len);
  return header + len*sizeof(Msg);
}

#ifndef PAXOS_STANDALONE
LEAN_EXPORT lean_obj_res veil_paxos_initial(Word a, Word v, Word max) {
  domain(a, v, max);
  Word size = header_bytes(a);
  lean_object *root = lean_alloc_sarray(1, size, size);
  initialize_maps(a, lean_sarray_cptr(root));
  return root;
}

LEAN_EXPORT lean_obj_res veil_paxos_step(Word a, Word v, Word max, b_lean_obj_arg snapshot) {
  Word size = lean_sarray_size(snapshot), count;
  const uint8_t *data = lean_sarray_cptr(snapshot);
  if (size < sizeof count) paxos_panic("Paxos: missing message count");
  __builtin_memcpy(&count, data, sizeof count);
  Domain d = domain(a, v, max);
  Word bytes = domain_bytes(a, v, d);
  Word capacity = row_capacity(d, a, count);
  lean_object *scratch = lean_alloc_sarray(1, 0, bytes + capacity*sizeof(Msg));
  Paxos p;
  setup(&p, a, v, d, lean_sarray_cptr(scratch));
  Msg *changes = (Msg *)(lean_sarray_cptr(scratch) + bytes);
  Word type_ok;
  Word n = expand_row(&p, data, size, count, changes, &type_ok);
  lean_object *children = lean_alloc_array(n, n);
  // Retain every transition in enumeration order, including repeated
  // choices and self-loops. Every operation uses the same unchanged parent.
  for (Word i = 0; i < n; ++i) {
    lean_object *child = lean_alloc_sarray(1, 0, size+sizeof(Msg));
    lean_sarray_set_size(child, write_child(&p, changes+i, lean_sarray_cptr(child)));
    lean_array_set_core(children, i, child);
  }
  lean_dec(scratch);
  lean_object *result = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(result, 0, lean_box(type_ok));
  lean_ctor_set(result, 1, children);
  return result;
}
#endif
