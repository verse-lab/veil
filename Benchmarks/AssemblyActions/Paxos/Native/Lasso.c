// A pure Lean FFI adapter for the state-only temporal TypeOK benchmark.
// The bytes are Snapshot.pack in Payload.lean. All scratch is local to one call.
#include "Expand.h"
#include <lean/lean.h>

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
typedef struct { Word ballots, sets, quorums, capacity; } Domain;

static Domain domain(Word a, Word v, Word max, Word count) {
  if (!a || a >= 24 || !v || v >= limit || max >= limit-2 || count >= limit)
    lean_internal_panic("Paxos: invalid domain or message count");
  Word b = max+2, sets = 1ULL << a;
  Word candidates = lean_usize_mul_checked(b*v, sets);
  if (candidates >= limit) lean_internal_panic("Paxos: too many Phase 2a choices");
  Word nq = 1;
  for (Word i = 0; i <= a/2; ++i) nq = nq*(a-i)/(i+1);
  Word cap = b + candidates*nq + 2*a*count;
  if (cap >= limit) lean_internal_panic("Paxos: row exceeds 24-bit capacity");
  return (Domain){b, sets, nq, cap};
}

LEAN_EXPORT lean_obj_res veil_paxos_initial(Word a, Word v, Word max) {
  domain(a, v, max, 0);
  Slot keys[24] = {0};
  for (Word i = 0; i < a; ++i) keys[i].acc = i;
  Word size = sizeof(Word) + a*sizeof(Slot);
  lean_object *root = lean_alloc_sarray(1, size, size);
  uint8_t *data = lean_sarray_cptr(root);
  __builtin_memset(data, 0, sizeof(Word));
  Msg reset = {0};
  if (!paxos_maps(keys, a, &reset, (Slot *)(data + sizeof(Word))))
    lean_internal_panic("Paxos: invalid initial map");
  return root;
}

// OrdList orders constructors as 1a, 1b, 2a, 2b, then their fields.
static bool before(Msg x, Msg y) {
  if (x.tag != y.tag) return x.tag + 2*((x.tag-1)&1) < y.tag + 2*((y.tag-1)&1);
  if (x.acc != y.acc) return x.acc < y.acc;
  if (x.ballot != y.ballot) return x.ballot < y.ballot;
  if (x.prior != y.prior) return x.prior < y.prior;
  return x.value < y.value;
}

// Acceptor indices occupy the low bits. The top bit records that the
// ballot is zero or already has a proposal, so Phase 2a cannot fire.
static const Word blocked = 1ULL << 63;

static bool can_propose(Word replies, const Word *masks, Word nq) {
  if (replies & blocked) return false;
  for (Word i = 0; i < nq; ++i)
    if ((replies & masks[i]) == masks[i]) return true;
  return false;
}

// Check the codec domain before invoking the signed comparisons in assembly.
// A prior ballot greater than the maximum is a property failure, so allow it.
static void check_fields(const Slot *slots, const Msg *msgs, Word count,
                         Word a, Word v, Word b, Word *replies) {
  for (Word i = 0; i < a; ++i) {
    Slot s;
    __builtin_memcpy(&s, slots+i, sizeof s);
    if (s.acc != i || s.maximum >= b || s.prior >= b || s.value > v)
      lean_internal_panic("Paxos: invalid acceptor slot");
  }
  __builtin_memset(replies, 0, b*sizeof(Word));
  replies[0] = blocked;
  Msg prev = {0};
  for (Word i = 0; i < count; ++i) {
    Msg m;
    __builtin_memcpy(&m, msgs+i, sizeof m);
    if (m.tag < 1 || m.tag > 4 || m.ballot >= b || m.acc >= a || m.prior >= b ||
        m.value > v || (m.tag <= 2 && m.acc) || (m.tag != 3 && m.prior) ||
        (m.tag == 1 && m.value) || ((m.tag == 2 || m.tag == 4) && !m.value) ||
        (i && !before(prev, m)))
      lean_internal_panic("Paxos: invalid ordered message list");
    if (m.tag == 2) replies[m.ballot] |= blocked;
    if (m.tag == 3) replies[m.ballot] |= 1ULL << m.acc;
    prev = m;
  }
}

LEAN_EXPORT lean_obj_res veil_paxos_step(Word a, Word v, Word max, b_lean_obj_arg snapshot) {
  Word size = lean_sarray_size(snapshot), count;
  const uint8_t *data = lean_sarray_cptr(snapshot);
  if (size < sizeof count) lean_internal_panic("Paxos: missing message count");
  __builtin_memcpy(&count, data, sizeof count);
  Domain d = domain(a, v, max, count);
  Word header = sizeof count + a*sizeof(Slot);
  if (size != header + count*sizeof(Msg)) lean_internal_panic("Paxos: invalid snapshot length");
  const Slot *slots = (const Slot *)(data + sizeof count);
  const Msg *msgs = (const Msg *)(data + header);

  // One allocation for the individual enumeration domains and the output
  // buffer. Each component is word aligned and bounded by domain() above.
  Word b = d.ballots, nl = 2*(a+b);
  Word bytes = (b+d.quorums)*sizeof(Word) + a*d.sets*sizeof(MemberBit)
               + (d.sets+d.quorums)*sizeof(Membership)
               + v*sizeof(Choice) + nl*sizeof(Label) + d.capacity*sizeof(Msg);
  lean_object *scratch = lean_alloc_sarray(1, 0, bytes);
  Word *replies = (Word *)lean_sarray_cptr(scratch);
  Word *masks = replies+b;
  MemberBit *bits = (MemberBit *)(masks+d.quorums);
  Membership *sets = (Membership *)(bits+a*d.sets);
  Membership *quorums = sets+d.sets;
  Choice *values = (Choice *)(quorums+d.quorums);
  Label *labels = (Label *)(values+v);
  Msg *changes = (Msg *)(labels+nl);
  check_fields(slots, msgs, count, a, v, b, replies);
  Slot stable[24];
  Msg copy = {.tag = 1};
  Word type_ok = paxos_maps(slots, a, &copy, stable);

  Word nq = 0;
  for (Word i = 0; i < d.sets; ++i) {
    for (Word j = 0; j < a; ++j) bits[i*a+j] = (MemberBit){j, (i >> j)&1};
    sets[i] = (Membership){i+1 < d.sets ? sets+i+1 : NULL, bits+i*a};
    if ((Word)__builtin_popcountll(i) == a/2+1) {
      masks[nq] = i;
      quorums[nq] = (Membership){nq+1 < d.quorums ? quorums+nq+1 : NULL, bits+i*a};
      ++nq;
    }
  }
  for (Word i = 0; i < v; ++i) values[i] = (Choice){i+1 < v ? values+i+1 : NULL, i+1};
  Word used = 0;
  for (Word i = 0; i < nl; ++i) {
    if (i >= b+a && i < 2*b+a && !can_propose(replies[i-b-a], masks, nq)) continue;
    Label *l = labels+used++;
    l->next = l+1;
    if (i < b) l->kind = 1, l->ballot = i;
    else if (i < b+a) l->kind = 3, l->acceptor = stable+(i-b);
    else if (i < 2*b+a) l->kind = 2, l->ballot = i-b-a;
    else l->kind = 4, l->acceptor = stable+(i-2*b-a);
  }
  labels[used-1].next = NULL;

  Model model = {msgs, msgs+count, count, a, labels, values, quorums, sets};
  Msg *end = paxos_expand(&model, changes);
  Word n = end-changes;
  lean_object *children = lean_alloc_array(n, n);
  // Retain every transition in enumeration order, including repeated
  // choices and self-loops. Every operation uses the same unchanged parent.
  for (Word i = 0; i < n; ++i) {
    lean_object *child = lean_alloc_sarray(1, 0, size+sizeof(Msg));
    uint8_t *dst = lean_sarray_cptr(child);
    paxos_maps(slots, a, changes+i, (Slot *)(dst + sizeof count));
    Msg *out = (Msg *)(dst + header);
    Word len = paxos_insert(msgs, count, changes+i, out) - out;
    __builtin_memcpy(dst, &len, sizeof len);
    lean_sarray_set_size(child, header + len*sizeof(Msg));
    lean_array_set_core(children, i, child);
  }
  lean_dec(scratch);
  lean_object *result = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(result, 0, lean_box(type_ok));
  lean_ctor_set(result, 1, children);
  return result;
}
